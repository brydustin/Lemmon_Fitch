/-
Port of LF_HLW_Fitch.thy: the Fitch datatype of FitchTypes.hs and the total
Fitch-to-Lemmon half of FitchConvert.hs.  Isabelle's separate `hl_subproof`
type is folded into the `sub` constructor (assumption line, formula, body).
-/
import LemmonFitch.HL.HLW

namespace LF
open HlFormula HlLine

abbrev HlSubref := Int × Int

inductive HlFRule where
  | premise
  | assume
  | mp : Int → Int → HlFRule
  | mt : Int → Int → HlFRule
  | dn : Int → HlFRule
  | cp : HlSubref → HlFRule
  | andI : Int → Int → HlFRule
  | andE : Int → HlFRule
  | orI : Int → HlFRule
  | orE : Int → HlSubref → HlSubref → HlFRule
  | raa : HlSubref → HlFRule
  | forallE : Int → HlFRule
  | forallI : Int → HlFRule
  | existsI : Int → HlFRule
  | existsE : Int → HlSubref → HlFRule
  | eqI
  | eqE : Int → Int → HlFRule
  | lem
  | propTaut : List Int → HlFRule
  | iffI : Int → Int → HlFRule
  | iffE : Int → Int → HlFRule
  | qn : Int → HlFRule
  | reit : Int → HlFRule
  deriving DecidableEq, Repr, Inhabited

inductive HlFItem where
  | line : Int → HlFormula → HlFRule → HlFItem
  | sub : Int → HlFormula → List HlFItem → HlFItem
  deriving Repr, Inhabited

mutual
def HlFItem.decEq : (a b : HlFItem) → Decidable (a = b)
  | .line n f r, .line n' f' r' =>
      if h : n = n' ∧ f = f' ∧ r = r' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .sub a f b, .sub a' f' b' =>
      if h : a = a' ∧ f = f' then
        match HlFItem.decEqList b b' with
        | isTrue hb => isTrue (by obtain ⟨rfl, rfl⟩ := h; rw [hb])
        | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
  | .line _ _ _, .sub _ _ _ => isFalse (by intro e; cases e)
  | .sub _ _ _, .line _ _ _ => isFalse (by intro e; cases e)
def HlFItem.decEqList : (a b : List HlFItem) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match HlFItem.decEq x y, HlFItem.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq HlFItem := HlFItem.decEq

abbrev HlFitchProof := List HlFItem

mutual
def hlFitchLineNumbers : HlFitchProof → List Int
  | [] => []
  | i :: is => hlFitchItemLineNumbers i ++ hlFitchLineNumbers is
def hlFitchItemLineNumbers : HlFItem → List Int
  | .line n _ _ => [n]
  | .sub a _ body => a :: hlFitchLineNumbers body
end

def hlSubLastLine (a : Int) (body : HlFitchProof) : Int :=
  match (hlFitchLineNumbers body).getLast? with
  | none => a
  | some n => n

def hlItemLastLine : HlFItem → Int
  | .line n _ _ => n
  | .sub a _ body => hlSubLastLine a body

/-! ## Rule correspondence and δ -/

def hlFitchCitedLines : HlFRule → List Int
  | .premise | .assume | .cp _ | .raa _ | .eqI | .lem => []
  | .mp m n | .mt m n | .andI m n | .eqE m n | .iffI m n | .iffE m n => [m, n]
  | .dn m | .andE m | .orI m | .forallE m | .forallI m | .existsI m | .qn m | .reit m => [m]
  | .orE d _ _ => [d]
  | .existsE m _ => [m]
  | .propTaut ms => ms

def hlToLemmonRule : HlFRule → HlJust
  | .premise | .assume => .assumption
  | .mp m n => .mp m n
  | .mt m n => .mt m n
  | .dn m => .dn m
  | .cp (a, c) => .cp a c
  | .andI m n => .andIntro m n
  | .andE m => .andElim m
  | .orI m => .orIntro m
  | .orE d (a1, c1) (a2, c2) => .orElim d a1 c1 a2 c2
  | .raa (a, c) => .raa a c
  | .forallE m => .forallElim m
  | .forallI m => .forallIntro m
  | .existsI m => .existsIntro m
  | .existsE m (a, c) => .existsElim m a c
  | .eqI => .eqIntro
  | .eqE m n => .eqElim m n
  | .lem => .lem
  | .propTaut ms => .propTaut ms
  | .iffI m n => .iffIntro m n
  | .iffE m n => .iffElim m n
  | .qn m => .qn m
  | .reit m => .propTaut [m]

abbrev HlFlatLine := Int × HlFormula × HlFRule

mutual
def hlFlattenFitch : HlFitchProof → List HlFlatLine
  | [] => []
  | i :: is => hlFlattenFitchItem i ++ hlFlattenFitch is
def hlFlattenFitchItem : HlFItem → List HlFlatLine
  | .line n p r => [(n, p, r)]
  | .sub a p body => (a, p, .assume) :: hlFlattenFitch body
end

def hlDependencyLookup : List (Int × ISet) → Int → ISet
  | [], _ => ∅
  | (m, G) :: env, n => if m = n then G else hlDependencyLookup env n

def hlFitchDependenciesOf (look : Int → ISet) (r : HlFRule) (self : Int) : ISet :=
  match r with
  | .premise | .assume => ISet.single self
  | .cp (a, c) | .raa (a, c) => (look c).erase a
  | .orE d (a1, c1) (a2, c2) => look d ∪ (look c1).erase a1 ∪ (look c2).erase a2
  | .existsE m (a, c) => look m ∪ (look c).erase a
  | _ => ISet.sUnion ((hlFitchCitedLines r).map look)

def hlFitchToLemmonFrom : List (Int × ISet) → List HlFlatLine → List (Int × ISet) × HlProof
  | env, [] => (env, [])
  | env, (n, p, r) :: ls =>
      let G := hlFitchDependenciesOf (hlDependencyLookup env) r n
      let rest := hlFitchToLemmonFrom ((n, G) :: env) ls
      (rest.1, ⟨n, p, hlToLemmonRule r, G⟩ :: rest.2)

def hlFitchToLemmon (F : HlFitchProof) : HlProof := (hlFitchToLemmonFrom [] (hlFlattenFitch F)).2

/-- δ on the exact datatypes. -/
notation "δH" => hlFitchToLemmon

/-! ## The structural check in FitchTypes.hs -/

mutual
/-- One item of the FitchTypes.hs scope check; returns the lines visible after it. -/
def hlFitchScopeItem : Nat → ISet → HlFItem → Option ISet
  | depth, visible, .line n _ r =>
      if (r = .premise → depth = 0) ∧ (∀ m ∈ hlFitchCitedLines r, m ∈ visible)
      then some (visible.insert n) else none
  | depth, visible, .sub a _ body =>
      match hlFitchScopeFrom (depth + 1) (visible.insert a) body with
      | none => none
      | some _ => some ((visible.insert (hlSubLastLine a body)).insert a)
def hlFitchScopeFrom : Nat → ISet → HlFitchProof → Option ISet
  | _, visible, [] => some visible
  | depth, visible, i :: rest =>
      match hlFitchScopeItem depth visible i with
      | none => none
      | some v => hlFitchScopeFrom depth v rest
end

def hlFitchWellFormed (F : HlFitchProof) : Bool := (hlFitchScopeFrom 0 ∅ F).isSome

/-- The condition the Haskell omits (compact `concludesAtTop`, restated): the last line
stands outside every box. -/
def hlConcludesAtTop (F : HlFitchProof) : Bool :=
  match F.getLast? with
  | some (.sub _ _ _) => false
  | _ => true

/-! ## Verified nesting and the sequent boundary -/

def hlFitchCitedSubs : HlFRule → List HlSubref
  | .cp s | .raa s | .existsE _ s => [s]
  | .orE _ s1 s2 => [s1, s2]
  | _ => []

/-! Ordinary citations see earlier lines of the same or an enclosing box; completed
subproofs may be cited only at their own level; a box ends at its own level. -/

mutual
/-- One item of the nesting check; returns the updated (visible lines, completed boxes). -/
def hlFitchNestingItem : Nat → ISet → List HlSubref → HlFItem → Option (ISet × List HlSubref)
  | depth, visible, boxes, .line n _ r =>
      if r ≠ .assume ∧ (r = .premise → depth = 0) ∧
        (∀ m ∈ hlFitchCitedLines r, m ∈ visible) ∧ (∀ s ∈ hlFitchCitedSubs r, s ∈ boxes)
      then some (visible.insert n, boxes) else none
  | depth, visible, boxes, .sub a _ body =>
      if hlConcludesAtTop body && hlFitchNestingFrom (depth + 1) (visible.insert a) [] body
      then some (visible, (a, hlSubLastLine a body) :: boxes) else none
def hlFitchNestingFrom : Nat → ISet → List HlSubref → HlFitchProof → Bool
  | _, _, _, [] => true
  | depth, visible, boxes, i :: rest =>
      match hlFitchNestingItem depth visible boxes i with
      | none => false
      | some (v, b) => hlFitchNestingFrom depth v b rest
end

def hlFitchPremisesFirst (F : HlFitchProof) : Bool :=
  ((hlFlattenFitch F).dropWhile (fun l => l.2.2 = .premise)).all (fun l => l.2.2 ≠ .premise)

def hlFitchNestedWellFormed (F : HlFitchProof) : Prop :=
  hlFitchNestingFrom 0 ∅ [] F = true ∧ hlFitchPremisesFirst F = true ∧
  (∀ n ∈ hlFitchLineNumbers F, 0 < n) ∧ (hlFitchLineNumbers F).Pairwise (· < ·) ∧
  hlConcludesAtTop F = true

instance (F : HlFitchProof) : Decidable (hlFitchNestedWellFormed F) := by
  unfold hlFitchNestedWellFormed; exact inferInstance

def hlFitchPremises : HlFitchProof → List HlFormula
  | [] => []
  | .line _ p r :: rest => if r = .premise then p :: hlFitchPremises rest else hlFitchPremises rest
  | .sub _ _ _ :: rest => hlFitchPremises rest

def hlFitchConclusion (F : HlFitchProof) : Option HlFormula := (hlFlattenFitch F).getLast?.map (·.2.1)

/-- The erased Lemmon proof asserts a consequence of the displayed outer premises:
an explicit invariant at the sequent boundary. -/
def hlFitchPremiseClosed (F : HlFitchProof) : Bool :=
  (hlOpenPremises (δH F)).all (· ∈ hlFitchPremises F)

def hlFitchVerified (F : HlFitchProof) : Prop :=
  hlFitchWellFormed F = true ∧ hlConcludesAtTop F = true ∧ hlFitchNestedWellFormed F ∧
  hlFitchPremiseClosed F = true ∧ hlVerifiedCorrect (δH F)

instance (F : HlFitchProof) : Decidable (hlFitchVerified F) := by
  unfold hlFitchVerified; exact inferInstance

theorem hlFitchToLemmonFrom_formulas : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (hlFitchToLemmonFrom env ls).2.map hlFormula = ls.map (·.2.1)
  | _, [] => rfl
  | env, (n, p, r) :: ls => by
      simp only [hlFitchToLemmonFrom, List.map_cons, hlFitchToLemmonFrom_formulas _ ls]

theorem hlFitchConclusion_delta (F : HlFitchProof) : hlConclusion (δH F) = hlFitchConclusion F := by
  have h := hlFitchToLemmonFrom_formulas [] (hlFlattenFitch F)
  have := congrArg List.getLast? h
  simp only [List.getLast?_map] at this
  exact this

/-- The witness the omission admits: a bare subproof, accepted by the Haskell-faithful
check, rejected by the verified one. -/
def hlOpenAssumptionFitch : HlFitchProof := [.sub 1 (pred "P" []) []]

theorem hlOpenAssumptionFitch_wellFormed_but_not_verified :
    hlFitchWellFormed hlOpenAssumptionFitch = true ∧ hlConcludesAtTop hlOpenAssumptionFitch = false ∧
    ¬ hlFitchVerified hlOpenAssumptionFitch := by decide +kernel

/-! ## Executable examples -/

def hl_fitch_mp_example : HlFitchProof :=
  [.line 1 (impl hlP hlQ) .premise, .line 2 hlP .premise, .line 3 hlQ (.mp 1 2)]

def hl_fitch_cp_example : HlFitchProof :=
  [.line 1 hlP .premise, .sub 2 hlQ [.line 3 hlP (.reit 1)], .line 4 (impl hlQ hlP) (.cp (2, 3))]

theorem hl_delta_mp_example : δH hl_fitch_mp_example = hl_mp_example := by decide +kernel

theorem hl_delta_cp_example :
    hlFitchVerified hl_fitch_cp_example ∧ hlCorrect (δH hl_fitch_cp_example) = true := by
  decide +kernel

end LF
