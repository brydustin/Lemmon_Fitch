/-
Port of LF_HLW_Translate.thy: the direct Lemmon-to-Fitch half of FitchConvert.hs on the exact
HL datatypes, with the program's structural diagnostics and the four extra checks found
necessary in the positional-translation audit.
-/
import LemmonFitch.HL.DNF
import LemmonFitch.HL.Fitch
import LemmonFitch.Direct

namespace LF
open HlFormula HlLine

inductive HlTranslationError where
  | notNested : Int → Int → List Int → HlTranslationError
  | outOfScope : Int → Int → Int → HlTranslationError
  | unknownAssumption : Int → Int → HlTranslationError
  | missingLine : Int → HlTranslationError
  | eigenInScope : Int → HlName → Int → HlTranslationError
  | premiseInBox : Int → Int → HlTranslationError
  | premiseLate : Int → Int → HlTranslationError
  | boxReversed : Int → Int → HlTranslationError
  | assumptionReused : Int → Int → Int → HlTranslationError
  | sourceNotVerified : Int → HlTranslationError
  | targetNotVerified
  deriving DecidableEq, Repr

def hlToFitchRule : HlJust → HlFRule
  | .assumption => .premise
  | .mp m n => .mp m n
  | .mt m n => .mt m n
  | .dn m => .dn m
  | .cp a c => .cp (a, c)
  | .andIntro m n => .andI m n
  | .andElim m => .andE m
  | .orIntro m => .orI m
  | .orElim d a1 c1 a2 c2 => .orE d (a1, c1) (a2, c2)
  | .raa a c => .raa (a, c)
  | .forallElim m => .forallE m
  | .existsIntro m => .existsI m
  | .forallIntro m => .forallI m
  | .existsElim m a c => .existsE m (a, c)
  | .eqIntro => .eqI
  | .eqElim m n => .eqE m n
  | .lem => .lem
  | .propTaut ms => .propTaut ms
  | .iffIntro m n => .iffI m n
  | .iffElim m n => .iffE m n
  | .qn m => .qn m

@[simp] theorem hl_rule_maps_round_trip (j : HlJust) : hlToLemmonRule (hlToFitchRule j) = j := by
  cases j <;> rfl

/-! ## Boxes and their placement -/

def hlBoxesOf (P : HlProof) : List (Int × Int) := P.flatMap (hlDischargePairs ∘ hlJustification)

def hlDischargedAssumptions (P : HlProof) : List Int := (hlBoxesOf P).map (·.1)

def hlDischargerOf (P : HlProof) (ac : Int × Int) : Int :=
  match P.find? (fun l => ac ∈ hlDischargePairs l.hlJustification) with
  | some l => l.hlLineNumber
  | none => 0

/-- Isabelle's `sort` on integers, by insertion (structural, so the kernel evaluates it). -/
def hlInsortInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: hlInsortInt x ys

def hlSortInt (xs : List Int) : List Int := xs.foldr hlInsortInt []

def hlBoxPath (P : HlProof) (m : Int) : List Int :=
  hlSortInt (((hlBoxesOf P).filter fun ac => ac.1 ≤ m ∧ m ≤ ac.2).map (·.1))

def hlBoxOrderError (P : HlProof) : Option HlTranslationError :=
  match (hlBoxesOf P).filter (fun ac => ac.2 < ac.1) with
  | [] => none
  | ac :: _ => some (.boxReversed ac.1 ac.2)

def hlBoxHeadError (P : HlProof) : Option HlTranslationError :=
  match ((hlBoxesOf P).flatMap fun a => (hlBoxesOf P).map (a, ·)).filter (fun x => x.1.1 = x.2.1 ∧ x.1.2 ≠ x.2.2) with
  | [] => none
  | x :: _ => some (.assumptionReused x.1.1 x.1.2 x.2.2)

def hlOverlapping (ac bd : Int × Int) : Bool := ac.1 < bd.1 ∧ bd.1 ≤ ac.2 ∧ ac.2 < bd.2

def hlNestingError (P : HlProof) : Option HlTranslationError :=
  match (hlBoxesOf P).filter (fun ac => (hlBoxesOf P).any (hlOverlapping ac)) with
  | [] => none
  | ac :: _ => some (.notNested (hlDischargerOf P ac) ac.1
      (((hlBoxesOf P).filter (hlOverlapping ac)).map (·.1)))

def hlIsPremiseLine (P : HlProof) (l : HlLine) : Bool :=
  l.hlJustification = .assumption ∧ l.hlLineNumber ∉ hlDischargedAssumptions P

def hlPremiseError (P : HlProof) : Option HlTranslationError :=
  match P.filter (fun l => hlIsPremiseLine P l && !(hlBoxPath P l.hlLineNumber).isEmpty) with
  | [] => none
  | l :: _ => some (.premiseInBox l.hlLineNumber ((hlBoxPath P l.hlLineNumber).getLast?.getD 0))

def hlPremiseOrderError (P : HlProof) : Option HlTranslationError :=
  let rest := P.dropWhile (hlIsPremiseLine P)
  match rest.filter (hlIsPremiseLine P) with
  | [] => none
  | l :: _ => match rest with
      | [] => none
      | e :: _ => some (.premiseLate l.hlLineNumber e.hlLineNumber)

/-! ## Scope diagnostics -/

def hlIsPrefix [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x = y && hlIsPrefix xs ys

def hlFirstDifference : List Int → List Int → Int
  | [], _ => 0
  | x :: _, [] => x
  | x :: xs, y :: ys => if x = y then hlFirstDifference xs ys else x

def hlBadCitations (P : HlProof) : List (Int × Int) :=
  P.flatMap fun l => ((hlFitchCitedLines (hlToFitchRule l.hlJustification)).filter
    (fun m => !hlIsPrefix (hlBoxPath P m) (hlBoxPath P l.hlLineNumber))).map (l.hlLineNumber, ·)

def hlScopeError (P : HlProof) : Option HlTranslationError :=
  match hlBadCitations P with
  | [] => none
  | (n, m) :: _ => some (.outOfScope n m (hlFirstDifference (hlBoxPath P m) (hlBoxPath P n)))

def hlSubproofLevel (P : HlProof) (ac : Int × Int) : List Int := (hlBoxPath P ac.1).filter (· ≠ ac.1)

def hlBadSubproofCitations (P : HlProof) : List (Int × Int × Int) :=
  P.flatMap fun l => ((hlDischargePairs l.hlJustification).filter
    (fun ac => hlBoxPath P l.hlLineNumber ≠ hlSubproofLevel P ac)).map (fun ac => (l.hlLineNumber, ac.2, ac.1))

def hlSubproofScopeError (P : HlProof) : Option HlTranslationError :=
  match hlBadSubproofCitations P with
  | [] => none
  | (n, c, a) :: _ => some (.outOfScope n c a)

def hlGeneralizedConstants (P : HlProof) (l : HlLine) : List HlName :=
  match l.hlJustification with
  | .forallIntro m => match hlLookupLine P m with
      | none => []
      | some source => sortedSet ((hlConstantsInFormula source.hlFormula).filter
          (· ∉ hlConstantsInFormula l.hlFormula))
  | .existsElim m a _ => match hlFormulaAt P m, hlFormulaAt P a with
      | some source, some asm => sortedSet ((hlConstantsInFormula asm).filter
          (fun c => c ∉ hlConstantsInFormula source ∧ c ∉ hlConstantsInFormula l.hlFormula))
      | _, _ => []
  | _ => []

def hlEigenScopeAssumptions (P : HlProof) (l : HlLine) : List Int :=
  let n := l.hlLineNumber
  let premises := (P.filter fun p => hlIsPremiseLine P p ∧ p.hlLineNumber < n).map hlLineNumber
  premises ++ match l.hlJustification with
    | .existsElim _ a c => (hlBoxPath P c).filter (· ≠ a)
    | _ => hlBoxPath P n

def hlEigenScopeViolations (P : HlProof) : List (Int × HlName × Int) :=
  P.flatMap fun l => (hlEigenScopeAssumptions P l).flatMap fun a =>
    ((hlGeneralizedConstants P l).filter fun c => match hlFormulaAt P a with
      | none => false
      | some asm => c ∈ hlConstantsInFormula asm).map (l.hlLineNumber, ·, a)

def hlEigenScopeError (P : HlProof) : Option HlTranslationError :=
  match hlEigenScopeViolations P with
  | [] => none
  | (n, c, a) :: _ => some (.eigenInScope n c a)

/-! ## The exact direct translation -/

def hlBuildFitchItems (boxes : List (Int × Int)) : HlProof → HlFitchProof
  | [] => []
  | l :: ls =>
      match boxes.find? (fun ac => ac.1 == l.hlLineNumber) with
      | none => .line l.hlLineNumber l.hlFormula (hlToFitchRule l.hlJustification) :: hlBuildFitchItems boxes ls
      | some ac =>
          .sub l.hlLineNumber l.hlFormula
              (hlBuildFitchItems boxes (ls.takeWhile (fun l' => decide (l'.hlLineNumber ≤ ac.2))))
            :: hlBuildFitchItems boxes (ls.dropWhile (fun l' => decide (l'.hlLineNumber ≤ ac.2)))
termination_by ls => ls.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first
    | exact Nat.lt_succ_of_le (length_takeWhile_le _ _)
    | exact Nat.lt_succ_of_le (length_dropWhile_le _ _)
    | omega

def hlLemmonToFitchDirect (P : HlProof) : Sum HlTranslationError HlFitchProof :=
  if ¬ hlVerifiedCorrect P then .inl (.sourceNotVerified 0)
  else match hlBoxOrderError P with
  | some e => .inl e
  | none => match hlBoxHeadError P with
  | some e => .inl e
  | none => match hlNestingError P with
  | some e => .inl e
  | none => match hlPremiseError P with
  | some e => .inl e
  | none => match hlScopeError P with
  | some e => .inl e
  | none => match hlSubproofScopeError P with
  | some e => .inl e
  | none => match hlPremiseOrderError P with
  | some e => .inl e
  | none => match hlEigenScopeError P with
  | some e => .inl e
  | none => .inr (hlBuildFitchItems (hlBoxesOf P) P)

theorem hlBuildFitchItems_positional (boxes : List (Int × Int)) (P : HlProof) :
    (hlFlattenFitch (hlBuildFitchItems boxes P)).map (fun x => (x.1, x.2.1)) =
      P.map (fun l => (l.hlLineNumber, l.hlFormula)) := by
  induction P using hlBuildFitchItems.induct boxes with
  | case1 => simp [hlBuildFitchItems, hlFlattenFitch]
  | case2 l ls h ih =>
      rw [hlBuildFitchItems, h]; simp [hlFlattenFitch, hlFlattenFitchItem, ih]
  | case3 l ls ac h ih1 ih2 =>
      rw [hlBuildFitchItems, h]
      simp only [hlFlattenFitch, hlFlattenFitchItem, List.cons_append, List.map_cons]
      rw [List.map_append, ih1, ih2, ← List.map_append, List.takeWhile_append_dropWhile]

theorem hlLemmonToFitchDirect_positional {P : HlProof} {F : HlFitchProof}
    (h : hlLemmonToFitchDirect P = .inr F) :
    (hlFlattenFitch F).map (fun x => (x.1, x.2.1)) = P.map (fun l => (l.hlLineNumber, l.hlFormula)) := by
  unfold hlLemmonToFitchDirect at h
  split at h; · cases h
  repeat (split at h <;> try cases h)
  exact hlBuildFitchItems_positional _ _

theorem hl_exact_direct_cp_example :
    (hlLemmonToFitchDirect hl_cp_example).elim (fun _ => false)
      (fun F => decide (hlFitchVerified F ∧ δH F = hl_cp_example)) = true := by decide +kernel

end LF
