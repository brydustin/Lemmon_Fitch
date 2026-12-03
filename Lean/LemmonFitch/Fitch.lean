/-
Port of LF_Fitch.thy: Definition 2.  A Fitch proof is a list of items, an
item being a line or a subproof.  The scope of a line is the set of
assumptions of the subproofs containing it, together with the premises
(Definition 19).

Isabelle has a separate `subproof` type; here a subproof is the item
`FItem.sub a φ body` (assumption line `a`, its formula `φ`, the body).
-/
import LemmonFitch.Lemmon

namespace LF

abbrev Subref := Nat × Nat

inductive FRule where
  | premise
  | assume
  | mp : Nat → Nat → FRule
  | cp : Subref → FRule
  | raa : Subref → FRule
  | dn : Nat → FRule
  | botI : Nat → Nat → FRule
  | andIntro : Nat → Nat → FRule
  | andElimL : Nat → FRule
  | andElimR : Nat → FRule
  | orIntroL : Nat → FRule
  | orIntroR : Nat → FRule
  | orElim : Nat → Subref → Subref → FRule
  | iffIntro : Nat → Nat → FRule
  | iffElimL : Nat → FRule
  | iffElimR : Nat → FRule
  | forallElim : Nat → FRule
  | forallIntro : Nat → FRule
  | existsIntro : Nat → FRule
  | existsElim : Nat → Subref → FRule
  | eqIntro
  | eqElim : Nat → Nat → FRule
  | reit : Nat → FRule
  deriving DecidableEq, Repr, Inhabited

inductive FItem where
  | line : Nat → Fm → FRule → FItem
  | sub : Nat → Fm → List FItem → FItem
  deriving Repr, Inhabited

mutual
def FItem.decEq : (a b : FItem) → Decidable (a = b)
  | .line n f r, .line n' f' r' =>
      if h : n = n' ∧ f = f' ∧ r = r' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .sub a f b, .sub a' f' b' =>
      if h : a = a' ∧ f = f' then
        match FItem.decEqList b b' with
        | isTrue hb => isTrue (by obtain ⟨rfl, rfl⟩ := h; rw [hb])
        | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .line _ _ _, .sub _ _ _ => isFalse (by intro e; cases e)
  | .sub _ _ _, .line _ _ _ => isFalse (by intro e; cases e)
def FItem.decEqList : (a b : List FItem) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match FItem.decEq x y, FItem.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq FItem := FItem.decEq

abbrev FitchProof := List FItem

namespace FRule

def citedLines : FRule → List Nat
  | premise | assume | cp _ | raa _ | eqIntro => []
  | mp i j | botI i j | andIntro i j | iffIntro i j | eqElim i j => [i, j]
  | dn i | andElimL i | andElimR i | orIntroL i | orIntroR i | iffElimL i | iffElimR i
  | forallElim i | forallIntro i | existsIntro i | reit i => [i]
  | orElim d _ _ => [d]
  | existsElim m _ => [m]

def citedSubs : FRule → List Subref
  | cp s | raa s => [s]
  | orElim _ s1 s2 => [s1, s2]
  | existsElim _ s => [s]
  | _ => []

def toLemmon : FRule → Just
  | premise | assume => .assumption
  | mp i j => .mp i j
  | cp (a, c) => .cp a c
  | raa (a, c) => .raa a c
  | dn i => .dn i
  | botI i j => .botI i j
  | andIntro i j => .andIntro i j
  | andElimL i => .andElimL i
  | andElimR i => .andElimR i
  | orIntroL i => .orIntroL i
  | orIntroR i => .orIntroR i
  | orElim d (a1, c1) (a2, c2) => .orElim d a1 c1 a2 c2
  | iffIntro i j => .iffIntro i j
  | iffElimL i => .iffElimL i
  | iffElimR i => .iffElimR i
  | forallElim i => .forallElim i
  | forallIntro i => .forallIntro i
  | existsIntro i => .existsIntro i
  | existsElim m (a, c) => .existsElim m a c
  | eqIntro => .eqIntro
  | eqElim i j => .eqElim i j
  | reit i => .reit i

end FRule

/-! ## Flattening, and the scope of a line -/

structure FLine where
  flNum : Nat
  flFm : Fm
  flRule : FRule
  flScope : List Nat   -- enclosing assumption lines, outermost first
  deriving DecidableEq, Repr

mutual
def flatItem : FItem → List Nat → List FLine
  | .line n f r, path => [⟨n, f, r, path⟩]
  | .sub a fa body, path => ⟨a, fa, .assume, path ++ [a]⟩ :: flatItems body (path ++ [a])
def flatItems : List FItem → List Nat → List FLine
  | [], _ => []
  | it :: its, path => flatItem it path ++ flatItems its path
end

def flatten (F : FitchProof) : List FLine := flatItems F []

theorem flatItem_ne_nil (it : FItem) (path : List Nat) : flatItem it path ≠ [] := by
  cases it <;> simp [flatItem]

/-- The number of a subproof's last line (independent of the path). -/
def subLastLine (a : Nat) (fa : Fm) (body : List FItem) : Nat :=
  ((flatItem (.sub a fa body) []).getLast?.map FLine.flNum).getD a

-- The subproofs, each with the scope path of the level it sits at.
mutual
def subrefsItem : FItem → List Nat → List (Subref × List Nat)
  | .line _ _ _, _ => []
  | .sub a fa body, path => ((a, subLastLine a fa body), path) :: subrefsItems body (path ++ [a])
def subrefsItems : List FItem → List Nat → List (Subref × List Nat)
  | [], _ => []
  | it :: its, path => subrefsItem it path ++ subrefsItems its path
end

def subrefs (F : FitchProof) : List (Subref × List Nat) := subrefsItems F []

def findFL : List FLine → Nat → Option FLine
  | [], _ => none
  | fl :: fls, n => if fl.flNum = n then some fl else findFL fls n

def scopePath (F : FitchProof) (n : Nat) : List Nat :=
  match findFL (flatten F) n with
  | none => []
  | some fl => fl.flScope

def premiseLines (F : FitchProof) : List Nat :=
  ((flatten F).filter (fun fl => fl.flRule == .premise)).map FLine.flNum

def fitchPremises (F : FitchProof) : List Fm :=
  ((flatten F).filter (fun fl => fl.flRule == .premise)).map FLine.flFm

def fitchConclusion (F : FitchProof) : Option Fm := (flatten F).getLast?.map FLine.flFm

/-- Definition 19: premises plus enclosing assumptions. -/
def scopeOf (F : FitchProof) (n : Nat) : NSet := NSet.ofList (premiseLines F ++ scopePath F n)

/-! ## Well-formedness -/

mutual
def noAssumeLinesItem : FItem → Bool
  | .line _ _ r => r != .assume
  | .sub _ _ body => noAssumeLinesItems body
def noAssumeLinesItems : List FItem → Bool
  | [] => true
  | it :: its => noAssumeLinesItem it && noAssumeLinesItems its
end

def FItem.isLine : FItem → Bool
  | .line _ _ _ => true
  | .sub _ _ _ => false

-- A subproof ends in a line, not in a further subproof.
mutual
def lastIsLineItem : FItem → Bool
  | .line _ _ _ => true
  | .sub _ _ body => lastIsLineItems body && (body.getLast?.map FItem.isLine).getD true
def lastIsLineItems : List FItem → Bool
  | [] => true
  | it :: its => lastIsLineItem it && lastIsLineItems its
end

/-- The proof ends at the outermost level. -/
def concludesAtTop (F : FitchProof) : Bool := (F.getLast?.map FItem.isLine).getD true

def premisesFirst (F : FitchProof) : Bool :=
  ((flatten F).dropWhile (fun fl => fl.flRule == .premise)).all (fun fl => fl.flRule != .premise)

def citationOK (F : FitchProof) (fl : FLine) : Bool :=
  fl.flRule.citedLines.all (fun m =>
    decide (m < fl.flNum) &&
    match findFL (flatten F) m with
    | none => false
    | some fl' => fl'.flScope.isPrefixOf fl.flScope) &&
  fl.flRule.citedSubs.all (fun s =>
    decide (s.2 < fl.flNum) && (subrefs F).contains (s, fl.flScope))

def fitchWF (F : FitchProof) : Prop :=
  ((flatten F).map FLine.flNum).Pairwise (· < ·) ∧
  noAssumeLinesItems F = true ∧
  (flatten F).all (fun fl => fl.flRule != .premise || fl.flScope.isEmpty) = true ∧
  premisesFirst F = true ∧
  lastIsLineItems F = true ∧
  concludesAtTop F = true ∧
  (flatten F).all (citationOK F) = true

instance (F : FitchProof) : Decidable (fitchWF F) := by
  unfold fitchWF; exact inferInstance

/-! ## Structural lemmas about the mutual list functions -/

theorem flatItems_append (xs ys : List FItem) (path : List Nat) :
    flatItems (xs ++ ys) path = flatItems xs path ++ flatItems ys path := by
  induction xs with
  | nil => simp [flatItems]
  | cons x xs ih => simp [flatItems, ih]

theorem mem_flatItems {fl : FLine} {path : List Nat} :
    ∀ {its : List FItem}, fl ∈ flatItems its path ↔ ∃ it ∈ its, fl ∈ flatItem it path
  | [] => by simp [flatItems]
  | it :: its => by simp [flatItems, mem_flatItems]

theorem subrefsItems_append (xs ys : List FItem) (path : List Nat) :
    subrefsItems (xs ++ ys) path = subrefsItems xs path ++ subrefsItems ys path := by
  induction xs with
  | nil => simp [subrefsItems]
  | cons x xs ih => simp [subrefsItems, ih]

theorem mem_subrefsItems {r : Subref × List Nat} {path : List Nat} :
    ∀ {its : List FItem}, r ∈ subrefsItems its path ↔ ∃ it ∈ its, r ∈ subrefsItem it path
  | [] => by simp [subrefsItems]
  | it :: its => by simp [subrefsItems, mem_subrefsItems]

theorem noAssumeLinesItems_iff : ∀ {its : List FItem},
    noAssumeLinesItems its = true ↔ ∀ it ∈ its, noAssumeLinesItem it = true
  | [] => by simp [noAssumeLinesItems]
  | it :: its => by simp [noAssumeLinesItems, noAssumeLinesItems_iff]

theorem lastIsLineItems_iff : ∀ {its : List FItem},
    lastIsLineItems its = true ↔ ∀ it ∈ its, lastIsLineItem it = true
  | [] => by simp [lastIsLineItems]
  | it :: its => by simp [lastIsLineItems, lastIsLineItems_iff]

/-- The line whose formula `fitchConclusion` reports stands outside every box. -/
theorem flatten_last_top {F : FitchProof} (top : concludesAtTop F = true) (ne : F ≠ []) :
    ∃ fl, (flatten F).getLast? = some fl ∧ fl.flScope = [] := by
  obtain ⟨xs, it, rfl⟩ : ∃ xs it, F = xs ++ [it] := ⟨F.dropLast, F.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
  cases it with
  | line n f r =>
      refine ⟨⟨n, f, r, []⟩, ?_, rfl⟩
      simp [flatten, flatItems_append, flatItems, flatItem]
  | sub a fa body => simp [concludesAtTop, FItem.isLine] at top

end LF
