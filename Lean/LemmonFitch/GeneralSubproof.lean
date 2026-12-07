/-
Port of LF_General_Subproof.thy: universal introduction by a general subproof.
Theorem 22 has an analogue.
-/
import LemmonFitch.PositionalComplete

namespace LF

/-! ## Fitch proofs with general subproofs

In Fitch's own formulation, universal introduction cites a subproof that is
general with respect to a name and has no assumption. No formula containing the
name may be brought into that subproof: a line inside it may not cite a line
outside it whose formula contains the name. The other rules cite as in `FItem`. -/

inductive GenItem where
  | line : Nat → Fm → FRule → GenItem
  | asm : Nat → Fm → List GenItem → GenItem
  | gen : Nm → List GenItem → GenItem
  deriving Repr, Inhabited

abbrev GenProof := List GenItem

abbrev GenLine := Nat × Fm × FRule

mutual
def gLines : GenItem → List GenLine
  | .line n f r => [(n, f, r)]
  | .asm n f body => (n, f, .assume) :: gLinesL body
  | .gen _ body => gLinesL body
def gLinesL : List GenItem → List GenLine
  | [] => []
  | it :: its => gLines it ++ gLinesL its
end

inductive BlockKind where
  | asmBlock
  | genBlock : Nm → BlockKind
  deriving DecidableEq, Repr

abbrev Block := BlockKind × Nat × Nat

mutual
/-- The subproofs of a proof, as intervals of positions in its list of lines:
the subproof `(k, i, j)` holds the lines at positions `i` to `j - 1`. -/
def gBlocks (off : Nat) : GenItem → List Block
  | .line _ _ _ => []
  | .asm _ _ body => (.asmBlock, off, off + 1 + (gLinesL body).length) :: gBlocksL (off + 1) body
  | .gen a body => (.genBlock a, off, off + (gLinesL body).length) :: gBlocksL off body
def gBlocksL (off : Nat) : List GenItem → List Block
  | [] => []
  | it :: its => gBlocks off it ++ gBlocksL (off + (gLines it).length) its
end

def inBlock (b : Block) (p : Nat) : Bool := decide (b.2.1 ≤ p) && decide (p < b.2.2)

/-- Universal introduction cites a general subproof, not a line. -/
def gCitedLines : FRule → List Nat
  | .forallIntro _ => []
  | r => r.citedLines

/-- The position of the line with a given number. -/
def gPos : List GenLine → Nat → Nat
  | [], _ => 0
  | l :: ls, m => if l.1 = m then 0 else gPos ls m + 1

def gAt (L : List GenLine) (q : Nat) : GenLine := L.getD q (0, .bot, .premise)

/-- The line at position `p` may cite the line at position `q` if `q` comes first
and every subproof around `q` is around `p`. -/
def gScopeOK (B : List Block) (p q : Nat) : Bool :=
  decide (q < p) && B.all (fun b => !inBlock b q || inBlock b p)

/-- Fitch's restriction: a general subproof around `p` but not `q` must have a
name that does not occur in the cited formula. -/
def gRestrictOK (L : List GenLine) (B : List Block) (p q : Nat) : Bool :=
  B.all (fun b => !(inBlock b p && !inBlock b q) ||
    match b.1 with
    | .genBlock a => !(gAt L q).2.1.names.contains a
    | .asmBlock => true)

/-- A subproof cited at position `p` has closed before `p`, at the level of `p`:
every other subproof is around its last line exactly when it is around `p`. -/
def gLevel (B : List Block) (b : Block) (p : Nat) : Bool :=
  decide (b.2.1 < b.2.2) && decide (b.2.2 ≤ p) &&
    B.all (fun b' => b' == b || inBlock b' (b.2.2 - 1) == inBlock b' p)

def gAllIOK : BlockKind → Fm → Fm → Bool
  | .genBlock a, .uni x q, psi => decide (Fm.inst x a q = psi) && !q.names.contains a
  | _, _, _ => false

def gLineOK (L : List GenLine) (B : List Block) (p : Nat) : Bool :=
  (gCitedLines (gAt L p).2.2).all
      (fun m => gScopeOK B p (gPos L m) && gRestrictOK L B p (gPos L m)) &&
    (gAt L p).2.2.citedSubs.all (fun s => B.any (fun b =>
      b.1 == .asmBlock && gLevel B b p && (gAt L b.2.1).1 == s.1 &&
        (gAt L (b.2.2 - 1)).1 == s.2)) &&
    match (gAt L p).2.2 with
    | .forallIntro m => B.any (fun b => gLevel B b p && (gAt L (b.2.2 - 1)).1 == m &&
        gAllIOK b.1 (gAt L p).2.1 (gAt L (b.2.2 - 1)).2.1)
    | .premise => B.all (fun b => !inBlock b p)
    | _ => true

def genWF (G : GenProof) : Bool :=
  decide (((gLinesL G).map (·.1)).Pairwise (· < ·)) &&
    (List.range (gLinesL G).length).all (gLineOK (gLinesL G) (gBlocksL 0 G))

/-- Some textbooks require instead that the name occur nowhere outside the
general subproof. -/
def genStrict (G : GenProof) : Bool :=
  genWF G && (gBlocksL 0 G).all (fun b => (List.range (gLinesL G).length).all (fun p =>
    inBlock b p ||
      match b.1 with
      | .genBlock a => !(gAt (gLinesL G) p).2.1.names.contains a
      | .asmBlock => true))

def genPositional (G : GenProof) (P : LemmonProof) : Prop :=
  listAll2 (fun (l : GenLine) pl => lineMatches ⟨l.1, l.2.1, l.2.2, []⟩ pl) (gLinesL G) P

instance (G : GenProof) (P : LemmonProof) : Decidable (genPositional G P) := by
  unfold genPositional; exact inferInstance

/-! ## An instance used inside and outside a generalisation

Line 2 is cited by the line that universal introduction generalises and by a line
after it. The Lemmon side condition holds, since line 3 rests only on line 1. -/

def allyGG : Fm := .uni "y" (.conj (Gf (.vr "y")) (Gf (.vr "y")))

def sharedInstance : LemmonProof :=
  [ ⟨1, allxG, .assumption, ⦃1⦄⟩
  , ⟨2, Gf (.nm "a"), .forallElim 1, ⦃1⦄⟩
  , ⟨3, .conj (Gf (.nm "a")) (Gf (.nm "a")), .andIntro 2 2, ⦃1⦄⟩
  , ⟨4, allyGG, .forallIntro 3, ⦃1⦄⟩
  , ⟨5, .conj (Gf (.nm "a")) allyGG, .andIntro 2 4, ⦃1⦄⟩ ]

def sharedInstanceFitch : FitchProof :=
  [ .line 1 allxG .premise
  , .line 2 (Gf (.nm "a")) (.forallElim 1)
  , .line 3 (.conj (Gf (.nm "a")) (Gf (.nm "a"))) (.andIntro 2 2)
  , .line 4 allyGG (.forallIntro 3)
  , .line 5 (.conj (Gf (.nm "a")) allyGG) (.andIntro 2 4) ]

theorem sharedInstance_direct :
    lemmonCorrect sharedInstance ∧
      lemmonToFitchDirect sharedInstance = .inr sharedInstanceFitch ∧
      fitchCorrect sharedInstanceFitch := by
  decide +kernel

theorem sharedInstance_no_general_image :
    ¬ ∃ G, genWF G = true ∧ genPositional G sharedInstance := by
  rintro ⟨G, wf, pos⟩
  simp only [genWF, Bool.and_eq_true, List.all_eq_true, List.mem_range] at wf
  obtain ⟨-, ok⟩ := wf
  unfold genPositional at pos
  generalize gBlocksL 0 G = B at ok
  generalize gLinesL G = L at pos ok
  rcases L with _ | ⟨⟨n1, f1, r1⟩, _ | ⟨⟨n2, f2, r2⟩, _ | ⟨⟨n3, f3, r3⟩, _ |
    ⟨⟨n4, f4, r4⟩, _ | ⟨⟨n5, f5, r5⟩, _ | ⟨l6, L⟩⟩⟩⟩⟩⟩ <;>
    simp [listAll2, sharedInstance, lineMatches, ruleMatches, Just.toFitch] at pos
  obtain ⟨⟨rfl, rfl, -⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩ := pos
  -- Universal introduction at line 4 cites a subproof general in `a`, ending at line 3.
  have h3 := ok 3 (by simp)
  simp [gLineOK, gAt, gCitedLines, FRule.citedSubs] at h3
  obtain ⟨k, i, j, hb, ⟨lev, last⟩, gen⟩ := h3
  simp [gLevel] at lev
  obtain ⟨⟨hij, hj3⟩, -⟩ := lev
  have j3 : j = 3 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp at last
    rfl
  subst j3
  have ka : k = .genBlock "a" := by
    cases k with
    | asmBlock => simp [gAllIOK] at gen
    | genBlock a =>
        simp [gAllIOK, allyGG, Gf, Fm.inst, Trm.inst] at gen
        rw [gen.1]
  subst ka
  by_cases hi : i ≤ 1
  · -- Line 2 is inside the subproof, and line 5, after it, cites line 2.
    have h4 := ok 4 (by simp)
    simp [gLineOK, gAt, gCitedLines, FRule.citedLines, gScopeOK, gPos] at h4
    have := h4.1.1.1 _ _ _ hb
    simp [inBlock] at this
    omega
  · -- Line 2 is outside the subproof, and line 3, inside it, cites line 2.
    have i2 : i = 2 := by omega
    subst i2
    have h2 := ok 2 (by simp)
    simp [gLineOK, gAt, gCitedLines, FRule.citedLines, gRestrictOK, gPos] at h2
    have := h2.1.2 _ _ _ hb
    simp [inBlock, Gf, Fm.names, Trm.names] at this

/-! ## The proof of Theorem 22 under general subproofs

Under Fitch's restriction the proof of Theorem 22 has a positional image, since
line 3 cites only line 1, in which `a` does not occur. -/

def thm22General : GenProof :=
  [ .line 1 allxG .premise
  , .asm 2 (Ff "a")
      [ .gen "a" [.line 3 (Gf (.nm "a")) (.forallElim 1)]
      , .line 4 allyG (.forallIntro 3)
      , .line 5 (.conj (Ff "a") allyG) (.andIntro 2 4) ]
  , .line 6 (.impl (Ff "a") (.conj (Ff "a") allyG)) (.cp (2, 5)) ]

theorem thm22_general_image :
    genWF thm22General = true ∧ genPositional thm22General thm22Lemmon := by
  decide +kernel

/-- When the name may occur nowhere outside its general subproof, it has none:
line 6 mentions `a`. -/
theorem thm22_no_strict_image :
    ¬ ∃ G, genStrict G = true ∧ genPositional G thm22Lemmon := by
  rintro ⟨G, st, pos⟩
  simp only [genStrict, genWF, Bool.and_eq_true, List.all_eq_true, List.mem_range] at st
  obtain ⟨⟨-, ok⟩, out⟩ := st
  unfold genPositional at pos
  generalize gBlocksL 0 G = B at ok out
  generalize gLinesL G = L at pos ok out
  rcases L with _ | ⟨⟨n1, f1, r1⟩, _ | ⟨⟨n2, f2, r2⟩, _ | ⟨⟨n3, f3, r3⟩, _ |
    ⟨⟨n4, f4, r4⟩, _ | ⟨⟨n5, f5, r5⟩, _ | ⟨⟨n6, f6, r6⟩, _ | ⟨l7, L⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [listAll2, thm22Lemmon, lineMatches, ruleMatches, Just.toFitch] at pos
  obtain ⟨⟨rfl, rfl, -⟩, ⟨rfl, rfl, -⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩ := pos
  have h3 := ok 3 (by simp)
  simp [gLineOK, gAt, gCitedLines, FRule.citedSubs] at h3
  obtain ⟨k, i, j, hb, ⟨lev, last⟩, gen⟩ := h3
  simp [gLevel] at lev
  obtain ⟨⟨hij, hj3⟩, -⟩ := lev
  have j3 : j = 3 := by
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp at last
    rfl
  subst j3
  have ka : k = .genBlock "a" := by
    cases k with
    | asmBlock => simp [gAllIOK] at gen
    | genBlock a =>
        simp [gAllIOK, allyG, Gf, Fm.inst, Trm.inst] at gen
        rw [gen.1]
  subst ka
  have := out _ hb 5 (by simp)
  simp [inBlock, gAt, Ff, Fm.names, Trm.names] at this

theorem sharedInstance_no_strict_image :
    ¬ ∃ G, genStrict G = true ∧ genPositional G sharedInstance := by
  rintro ⟨G, st, pos⟩
  simp only [genStrict, Bool.and_eq_true] at st
  exact sharedInstance_no_general_image ⟨G, st.1, pos⟩

end LF
