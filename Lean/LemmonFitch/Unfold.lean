/-
Port of LF_Unfold.thy: unfolding a correct Lemmon proof into a derivation
(Proposition 18, termination), and the traversal that emits a Fitch proof from
a derivation, with the renaming repair of Section 5.4.
-/
import LemmonFitch.Derivation

set_option linter.unusedVariables false

namespace LF

open Deriv

/-! ## Unfolding the citation graph -/

def rootLine (P : LemmonProof) : Nat := (P.getLast?.map PLine.lineNumber).getD 0

/-- One step of unfolding: the node for line `l` (number `n`), given how to unfold the
lines it cites. -/
def mkNode (P : LemmonProof) (n : Nat) (l : PLine) (rec : Nat → Option Deriv) : Option Deriv :=
  match l.justification with
  | .assumption => some (if n ∈ dischargedAssumps P then .assume l.formula n else .premise l.formula n)
  | .mp i j => return .mp l.formula (← rec i) (← rec j)
  | .dn i => return .dn l.formula (← rec i)
  | .botI i j => return .botI l.formula (← rec i) (← rec j)
  | .andIntro i j => return .andIntro l.formula (← rec i) (← rec j)
  | .andElimL i => return .andElimL l.formula (← rec i)
  | .andElimR i => return .andElimR l.formula (← rec i)
  | .orIntroL i => return .orIntroL l.formula (← rec i)
  | .orIntroR i => return .orIntroR l.formula (← rec i)
  | .iffIntro i j => return .iffIntro l.formula (← rec i) (← rec j)
  | .iffElimL i => return .iffElimL l.formula (← rec i)
  | .iffElimR i => return .iffElimR l.formula (← rec i)
  | .forallElim i => return .forallElim l.formula (← rec i)
  | .forallIntro i => return .forallIntro l.formula (← rec i)
  | .existsIntro i => return .existsIntro l.formula (← rec i)
  | .eqElim i j => return .eqElim l.formula (← rec i) (← rec j)
  | .reit i => return .reit l.formula (← rec i)
  | .cp a c => return .cp l.formula a (← fmAt P a) (← rec c)
  | .raa a c => return .raa l.formula a (← fmAt P a) (← rec c)
  | .orElim d a1 c1 a2 c2 => return .orElim l.formula (← rec d) a1 (← fmAt P a1) (← rec c1) a2 (← fmAt P a2) (← rec c2)
  | .existsElim e a c => return .existsElim l.formula (← rec e) a (← fmAt P a) (← rec c)
  | .eqIntro => some (.eqIntro l.formula)

/-- Unfolding with fuel `k`; the line number decreases along every citation. -/
def unfoldD : Nat → LemmonProof → Nat → Option Deriv
  | 0, _, _ => none
  | k + 1, P, n => (lookupLine P n).bind (fun l => mkNode P n l (unfoldD k P))

def toDerivation (P : LemmonProof) : Sum TranslationError Deriv :=
  if P = [] ∨ ¬ lemmonCorrect P then .inl (.notCorrect 0)
  else match unfoldD (rootLine P + 1) P (rootLine P) with
    | none => .inl (.notCorrect (rootLine P))
    | some d => .inr d

/-! ## (L1) Unfolding terminates -/

/-- **Proposition 18.** A correct proof cites only earlier lines, and only lines it has. -/
theorem proposition_18 {P : LemmonProof} {l : PLine} {m : Nat} (corr : lemmonCorrect P)
    (hl : l ∈ P) (hm : m ∈ l.justification.citedLines) :
    m < l.lineNumber ∧ (lookupLine P m).isSome :=
  lemmonCorrect_citesDown corr l hl m hm

theorem mkNode_isSome (P : LemmonProof) (n : Nat) (l : PLine) (rec : Nat → Option Deriv)
    (R : Nat → Deriv) (Fs : Nat → Fm)
    (hr : ∀ m ∈ l.justification.citedLines, rec m = some (R m))
    (hf : ∀ m ∈ l.justification.citedLines, fmAt P m = some (Fs m)) :
    (mkNode P n l rec).isSome := by
  unfold mkNode
  split <;> simp_all [Just.citedLines]

theorem L1 {P : LemmonProof} (cd : citesDown P) :
    ∀ k n, (lookupLine P n).isSome → n < k → (unfoldD k P n).isSome
  | 0, n, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, hs, hk => by
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨ln, lm⟩ := lookupLine_some hl
      have step : ∀ m ∈ l.justification.citedLines,
          (unfoldD k P m).isSome ∧ (fmAt P m).isSome := by
        intro m hm
        obtain ⟨lt, look⟩ := cd l lm m hm
        exact ⟨L1 cd k m look (by omega), by simpa [fmAt] using look⟩
      simp only [unfoldD, hl, Option.bind_some]
      exact mkNode_isSome P n l _ (fun m => (unfoldD k P m).getD (.eqIntro .bot))
        (fun m => (fmAt P m).getD .bot)
        (fun m hm => by
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (step m hm).1; simp [he])
        (fun m hm => by
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (step m hm).2; simp [he])

theorem unfolding_terminates {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ d, toDerivation P = .inr d := by
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  have hlast := List.getLast?_eq_some_getLast ne
  have hroot : rootLine P = (P.getLast ne).lineNumber := by simp [rootLine, hlast]
  have lk : (lookupLine P (rootLine P)).isSome := by
    rw [hroot, lookupLine_mem nd (List.getLast_mem ne)]; rfl
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1
    (L1 (lemmonCorrect_citesDown corr) (rootLine P + 1) (rootLine P) lk (Nat.lt_succ_self _))
  refine ⟨d, ?_⟩
  unfold toDerivation
  simp [ne, corr, hd]

/-! ## The traversal -/

/-- Each assumption label in scope, with the Fitch line carrying it and its formula. -/
abbrev Env := List (Nat × Nat × Fm)

def envLine (G : Env) (a : Nat) : Nat :=
  match G.find? (fun e => e.1 == a) with
  | some e => e.2.1
  | none => 0

def envFms (G : Env) : List Fm := G.map (fun e => e.2.2)

def endsAt (body : List FItem) (asmLine c : Nat) : Bool :=
  match body.getLast? with
  | none => asmLine == c
  | some (.line n _ _) => n == c
  | some (.sub _ _ _) => false

/-- Close a subproof at line `c`, reiterating `c` inside it if it is not already its last line. -/
def closeSub (asmLine : Nat) (ψ : Fm) (body : List FItem) (c nxt : Nat) : List FItem × Nat × Nat :=
  if endsAt body asmLine c then (body, c, nxt) else (body ++ [.line nxt ψ (.reit c)], nxt, nxt + 1)

theorem subLastLine_body {a c : Nat} {fa : Fm} {body : List FItem} (h : endsAt body a c = true) :
    subLastLine a fa body = c := by
  unfold endsAt at h
  split at h
  · rename_i hb
    have : body = [] := List.getLast?_eq_none_iff.1 hb
    subst this; simp at h; subst h; simp [subLastLine, flatItem, flatItems]
  · rename_i n f r hb
    simp at h; subst h
    have hne : flatItems body [a] ≠ [] := by
      intro e
      have := flatItems_getLast? (path := [a]) _ hb
      simp [e, flatItem] at this
    simp only [subLastLine, flatItem]
    rw [List.getLast?_cons, flatItems_getLast? _ hb]
    simp [flatItem]
  · simp at h

theorem subLastLine_closeSub (a : Nat) (fa ψ : Fm) (body : List FItem) (c nxt : Nat) :
    subLastLine a fa (closeSub a ψ body c nxt).1 = (closeSub a ψ body c nxt).2.1 := by
  unfold closeSub
  split
  · rename_i h; exact subLastLine_body h
  · exact subLastLine_body (by simp [endsAt])

/-! ## The renaming repair -/

def freshIdx (base k : Nat) : Nm := String.ofList (List.replicate (base + k) 'c')

theorem freshIdx_length (base k : Nat) : (freshIdx base k).length = base + k := by
  simp [freshIdx]

theorem freshIdx_fresh {used : List Nm} {base k : Nat} (h : maxlen used < base + k) :
    freshIdx base k ∉ used := by
  intro hm; have := maxlen_ge hm; rw [freshIdx_length] at this; omega

theorem freshIdx_inject {base k k' : Nat} (h : freshIdx base k = freshIdx base k') : k = k' := by
  have := congrArg String.length h; simp only [freshIdx_length] at this; omega

/-- The eigenvariable of a universal introduction, as `genOK` finds it. -/
def eigenOf (x : Vr) (p : Fm) (d : Deriv) : Option Nm :=
  match (instWitnesses x p d.form).filter (fun a => !decide (p.occurs a) && arbitraryIn a (openFms d)) with
  | [] => none
  | a :: _ => some a

theorem eigenOf_some {x : Vr} {p : Fm} {d : Deriv} {a : Nm} (h : eigenOf x p d = some a) :
    p.inst x a = d.form ∧ ¬ p.occurs a ∧ arbitraryIn a (openFms d) = true := by
  unfold eigenOf at h
  split at h
  · simp at h
  · rename_i a' as e
    simp at h; subst h
    have hm : a' ∈ (instWitnesses x p d.form).filter
        (fun a => !decide (p.occurs a) && arbitraryIn a (openFms d)) := by rw [e]; simp
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hm
    exact ⟨instWitnesses_sound hm.1, hm.2.1, hm.2.2⟩

theorem eigenOf_none_iff {x : Vr} {p : Fm} {d : Deriv} :
    eigenOf x p d = none ↔
      ¬ ∃ a ∈ instWitnesses x p d.form, ¬ p.occurs a ∧ arbitraryIn a (openFms d) = true := by
  unfold eigenOf
  split
  · rename_i e
    simp only [true_iff, not_exists, not_and]
    intro a ha hp hA
    have : a ∈ (instWitnesses x p d.form).filter
        (fun a => !decide (p.occurs a) && arbitraryIn a (openFms d)) := by simp [ha, hp, hA]
    rw [e] at this; simp at this
  · rename_i a as e
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    have : a ∈ (instWitnesses x p d.form).filter
        (fun a => !decide (p.occurs a) && arbitraryIn a (openFms d)) := by rw [e]; simp
    simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨a, this.1, this.2⟩

theorem genOK_eigenOf {x : Vr} {p : Fm} {d : Deriv} (hx : x ∈ p.fvs) :
    genOK x p d.form (openFms d) = true ↔ eigenOf x p d ≠ none := by
  rw [ne_eq, eigenOf_none_iff, Classical.not_not]
  simp [genOK, hx]

/-- The witness of an existential elimination. -/
def witnessOf (ex f ψ : Fm) (As : List Fm) : Option Nm :=
  match ex with
  | .exi x p =>
      match (instWitnesses x p f).filter
          (fun b => !decide (p.occurs b) && !decide (ψ.occurs b) && arbitraryIn b As) with
      | [] => none
      | b :: _ => some b
  | _ => none

/-- A repair is due when the licensed eigenvariable occurs in an assumption Fitch has in scope. -/
def uniRepair (G : Env) (φ : Fm) (d : Deriv) : Option Nm :=
  match φ with
  | .uni x p =>
      match eigenOf x p d with
      | none => none
      | some a => if arbitraryIn a (envFms G) then none else some a
  | _ => none

def uniD (base cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) : Deriv :=
  match uniRepair G φ d with
  | none => d
  | some a => rnD a (freshIdx base cnt) d

def uniCnt (cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) : Nat :=
  match uniRepair G φ d with
  | none => cnt
  | some _ => cnt + 1

def exRepair (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) : Option Nm :=
  match witnessOf ex f ψ (openFms d0 ++ (dropLabel a (openAsms d1)).map Prod.snd) with
  | none => none
  | some b => if arbitraryIn b (envFms G) then none else some b

def exD (base cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) : Deriv :=
  match exRepair G ex f ψ a d0 d1 with
  | none => d1
  | some b => rnD b (freshIdx base cnt) d1

def exF (base cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) : Fm :=
  match exRepair G ex f ψ a d0 d1 with
  | none => f
  | some b => f.rn b (freshIdx base cnt)

def exCnt (cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) : Nat :=
  match exRepair G ex f ψ a d0 d1 with
  | none => cnt
  | some _ => cnt + 1

/-- Number of nodes; renaming does not change it. -/
def dsize : Deriv → Nat
  | .assume φ n => 1
  | .premise φ n => 1
  | .mp φ d1 d2 => 1 + dsize d1 + dsize d2
  | .cp φ k g d1 => 1 + dsize d1
  | .raa φ k g d1 => 1 + dsize d1
  | .dn φ d1 => 1 + dsize d1
  | .botI φ d1 d2 => 1 + dsize d1 + dsize d2
  | .andIntro φ d1 d2 => 1 + dsize d1 + dsize d2
  | .andElimL φ d1 => 1 + dsize d1
  | .andElimR φ d1 => 1 + dsize d1
  | .orIntroL φ d1 => 1 + dsize d1
  | .orIntroR φ d1 => 1 + dsize d1
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => 1 + dsize d0 + dsize d1 + dsize d2
  | .iffIntro φ d1 d2 => 1 + dsize d1 + dsize d2
  | .iffElimL φ d1 => 1 + dsize d1
  | .iffElimR φ d1 => 1 + dsize d1
  | .forallElim φ d1 => 1 + dsize d1
  | .forallIntro φ d1 => 1 + dsize d1
  | .existsIntro φ d1 => 1 + dsize d1
  | .existsElim φ d0 k g d1 => 1 + dsize d0 + dsize d1
  | .eqIntro φ  => 1
  | .eqElim φ d1 d2 => 1 + dsize d1 + dsize d2
  | .reit φ d1 => 1 + dsize d1


theorem dsize_rnD (a b : Nm) (d : Deriv) : dsize (rnD a b d) = dsize d := by
  induction d <;> simp_all [rnD, dsize]

theorem dsize_uniD (base cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) :
    dsize (uniD base cnt G φ d) = dsize d := by
  unfold uniD; split <;> simp [dsize_rnD]

theorem dsize_exD (base cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) :
    dsize (exD base cnt G ex f ψ a d0 d1) = dsize d1 := by
  unfold exD; split <;> simp [dsize_rnD]

/-! ## Emitting the lines -/

/-- The items `d` contributes at its level, the line carrying its conclusion, the next
free line number, and the next free repair index. -/
def emit (base : Nat) : Env → Nat → Nat → Deriv → List FItem × Nat × Nat × Nat
  | G, nx, cnt, .assume _ a => ([], envLine G a, nx, cnt)
  | G, nx, cnt, .premise _ a => ([], envLine G a, nx, cnt)
  | G, nx, cnt, .mp φ d1 d2 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      let (i2, c2, nx2, cnt2) := emit base G nx1 cnt1 d2
      (i1 ++ i2 ++ [.line nx2 φ (.mp c1 c2)], nx2, nx2 + 1, cnt2)
  | G, nx, cnt, .botI φ d1 d2 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      let (i2, c2, nx2, cnt2) := emit base G nx1 cnt1 d2
      (i1 ++ i2 ++ [.line nx2 φ (.botI c1 c2)], nx2, nx2 + 1, cnt2)
  | G, nx, cnt, .andIntro φ d1 d2 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      let (i2, c2, nx2, cnt2) := emit base G nx1 cnt1 d2
      (i1 ++ i2 ++ [.line nx2 φ (.andIntro c1 c2)], nx2, nx2 + 1, cnt2)
  | G, nx, cnt, .iffIntro φ d1 d2 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      let (i2, c2, nx2, cnt2) := emit base G nx1 cnt1 d2
      (i1 ++ i2 ++ [.line nx2 φ (.iffIntro c1 c2)], nx2, nx2 + 1, cnt2)
  | G, nx, cnt, .eqElim φ d1 d2 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      let (i2, c2, nx2, cnt2) := emit base G nx1 cnt1 d2
      (i1 ++ i2 ++ [.line nx2 φ (.eqElim c1 c2)], nx2, nx2 + 1, cnt2)
  | G, nx, cnt, .dn φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.dn c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .andElimL φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.andElimL c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .andElimR φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.andElimR c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .orIntroL φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.orIntroL c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .orIntroR φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.orIntroR c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .iffElimL φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.iffElimL c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .iffElimR φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.iffElimR c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .forallElim φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.forallElim c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .existsIntro φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.existsIntro c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .reit φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx cnt d1
      (i1 ++ [.line nx1 φ (.reit c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .cp φ a fa d1 =>
      let (b1, cc1, nx1, cnt1) := emit base ((a, nx, fa) :: G) (nx + 1) cnt d1
      let (b1', l1, nx2) := closeSub nx d1.form b1 cc1 nx1
      ([.sub nx fa b1', .line nx2 φ (.cp (nx, l1))], nx2, nx2 + 1, cnt1)
  | G, nx, cnt, .raa φ a fa d1 =>
      let (b1, cc1, nx1, cnt1) := emit base ((a, nx, fa) :: G) (nx + 1) cnt d1
      let (b1', l1, nx2) := closeSub nx d1.form b1 cc1 nx1
      ([.sub nx fa b1', .line nx2 φ (.raa (nx, l1))], nx2, nx2 + 1, cnt1)
  | G, nx, cnt, .orElim φ d0 a1 f1 d1 a2 f2 d2 =>
      let (i0, c0, nx0, cnt0) := emit base G nx cnt d0
      let (b1, cc1, nx1, cnt1) := emit base ((a1, nx0, f1) :: G) (nx0 + 1) cnt0 d1
      let (b1', l1, nx1') := closeSub nx0 d1.form b1 cc1 nx1
      let (b2, cc2, nx2, cnt2) := emit base ((a2, nx1', f2) :: G) (nx1' + 1) cnt1 d2
      let (b2', l2, nx2') := closeSub nx1' d2.form b2 cc2 nx2
      (i0 ++ [.sub nx0 f1 b1', .sub nx1' f2 b2', .line nx2' φ (.orElim c0 (nx0, l1) (nx1', l2))],
        nx2', nx2' + 1, cnt2)
  | G, nx, cnt, .forallIntro φ d1 =>
      let (i1, c1, nx1, cnt1) := emit base G nx (uniCnt cnt G φ d1) (uniD base cnt G φ d1)
      (i1 ++ [.line nx1 φ (.forallIntro c1)], nx1, nx1 + 1, cnt1)
  | G, nx, cnt, .existsElim φ d0 a f d1 =>
      let (i0, c0, nx0, cnt0) := emit base G nx cnt d0
      let f' := exF base cnt0 G d0.form f φ a d0 d1
      let (b1, cc1, nx1, cnt1) := emit base ((a, nx0, f') :: G) (nx0 + 1)
        (exCnt cnt0 G d0.form f φ a d0 d1) (exD base cnt0 G d0.form f φ a d0 d1)
      let (b1', l1, nx2) := closeSub nx0 φ b1 cc1 nx1
      (i0 ++ [.sub nx0 f' b1', .line nx2 φ (.existsElim c0 (nx0, l1))], nx2, nx2 + 1, cnt1)
  | G, nx, cnt, .eqIntro φ => ([.line nx φ .eqIntro], nx, nx + 1, cnt)
termination_by G nx cnt d => dsize d
decreasing_by all_goals simp only [dsize, dsize_uniD, dsize_exD]; omega

/-! ## Premises first, at the outermost level -/

/-- Isabelle's `remdups`: keeps the last occurrence. -/
def remdupsI {α : Type _} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then remdupsI xs else x :: remdupsI xs

/-- Isabelle's `sort_key`, by insertion. -/
def insortKey {α : Type _} (f : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: insortKey f x ys

def sortKey {α : Type _} (f : α → Nat) (xs : List α) : List α := xs.foldr (insortKey f) []

def premEnv (d : Deriv) : Env :=
  (sortKey Prod.fst (remdupsI (openAsms d))).zipIdx.map (fun ⟨ke, i⟩ => (ke.1, i + 1, ke.2))

def premLines (G : Env) : FitchProof := G.map (fun e => .line e.2.1 e.2.2 .premise)

def derivationToFitch (d : Deriv) : FitchProof :=
  let G := premEnv d
  let base := maxlen (namesD d) + 1
  premLines G ++ (emit base G (G.length + 1) 0 d).1

/-! ## The translation -/

inductive Route where
  | direct
  | viaTree
  deriving DecidableEq, Repr

def viaTree (P : LemmonProof) : Sum TranslationError (Route × FitchProof) :=
  match toDerivation P with
  | .inl e => .inl e
  | .inr d => .inr (.viaTree, derivationToFitch d)

def lemmonToFitch (P : LemmonProof) : Sum TranslationError (Route × FitchProof) :=
  match lemmonToFitchDirect P with
  | .inr F => .inr (.direct, F)
  | .inl _ => viaTree P

/-- The variant that asks the checker before taking the positional shortcut. -/
def lemmonToFitchChecked (P : LemmonProof) : Sum TranslationError (Route × FitchProof) :=
  match lemmonToFitchDirect P with
  | .inr F => if fitchCorrect F then .inr (.direct, F) else viaTree P
  | .inl _ => viaTree P

theorem lemmonToFitchDirect_conclusion {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : fitchConclusion F = conclusion P := by
  have m := congrArg (List.map Prod.snd) (lemmonToFitchDirect_positional h)
  simp only [List.map_map, Function.comp_def] at m
  have := congrArg List.getLast? m
  simp only [List.getLast?_map] at this
  simpa [fitchConclusion, conclusion] using this

/-! ## The repair at work -/

/-- On the source of Theorem 22 the positional image is incorrect, so the checked
translation takes the tree route, whose renaming repair yields a correct proof. -/
theorem theorem_22_via_tree :
    ∃ F, lemmonToFitchChecked thm22Lemmon = .inr (.viaTree, F) ∧ fitchCorrect F := by
  have h : (match lemmonToFitchChecked thm22Lemmon with
      | .inr (.viaTree, F) => decide (fitchCorrect F)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i F e; exact ⟨F, e, of_decide_eq_true h⟩
  · simp at h

end LF
