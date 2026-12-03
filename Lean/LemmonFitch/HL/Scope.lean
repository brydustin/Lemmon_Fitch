/-
Port of LF_HLW_Scope.thy: a rule checker parametrised by the assumption source used
in the two freshness checks (∀-introduction and ∃-elimination), and the Fitch scope
of Definition 19 on the exact datatypes.
-/
import LemmonFitch.HL.Fitch

namespace LF
open HlFormula HlTerm HlLine

/-! ## A parametrised rule checker -/

abbrev HlAsmSrc := HlProof → Int → ISet → ISet

def hlDepSrc : HlAsmSrc := fun _ _ G => G

/-- `hlRuleOK` with the freshness checks of ∀I (keyed on the line itself) and ∃E (keyed on
the subproof's conclusion line) reading `src` instead of the dependency column. -/
def hlRuleOKG (src : HlAsmSrc) (P : HlProof) (l : HlLine) : Bool :=
  let phi := l.hlFormula
  let G := l.hlReferences
  match l.hlJustification with
  | .assumption => decide (G = ISet.single l.hlLineNumber)
  | .mp m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match lm.hlFormula with
          | impl p q => decide (ln.hlFormula = p ∧ phi = q ∧ G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .mt m n =>
      match hlLookupLine P m, hlLookupLine P n, phi with
      | some lm, some ln, neg p =>
          match lm.hlFormula, ln.hlFormula with
          | impl q r, neg s => decide (p = q ∧ r = s ∧ G = lm.hlReferences ∪ ln.hlReferences)
          | _, _ => false
      | _, _, _ => false
  | .dn m =>
      match hlLookupLine P m with
      | some lm => decide ((lm.hlFormula = neg (neg phi) ∨ phi = neg (neg lm.hlFormula)) ∧
          G = lm.hlReferences)
      | none => false
  | .cp a c =>
      match hlLookupLine P a, hlLookupLine P c with
      | some la, some lc => decide (la.hlJustification = .assumption ∧
          phi = impl la.hlFormula lc.hlFormula ∧ G = lc.hlReferences.erase la.hlLineNumber)
      | _, _ => false
  | .andIntro m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln => decide ((phi = conj lm.hlFormula ln.hlFormula ∨
          phi = conj ln.hlFormula lm.hlFormula) ∧ G = lm.hlReferences ∪ ln.hlReferences)
      | _, _ => false
  | .andElim m =>
      match hlLookupLine P m with
      | some lm =>
          match lm.hlFormula with
          | conj p q => decide ((phi = p ∨ phi = q) ∧ G = lm.hlReferences)
          | _ => false
      | none => false
  | .orIntro m =>
      match hlLookupLine P m, phi with
      | some lm, disj p q => decide ((lm.hlFormula = p ∨ lm.hlFormula = q) ∧ G = lm.hlReferences)
      | _, _ => false
  | .orElim d a1 c1 a2 c2 =>
      match hlLookupLine P d, hlLookupLine P a1, hlLookupLine P c1, hlLookupLine P a2,
        hlLookupLine P c2 with
      | some ld, some la1, some lc1, some la2, some lc2 =>
          decide (la1.hlJustification = .assumption ∧ la2.hlJustification = .assumption ∧
            lc1.hlFormula = phi ∧ lc2.hlFormula = phi) &&
          (match ld.hlFormula with
           | disj p q => decide ((la1.hlFormula = p ∧ la2.hlFormula = q) ∨
               (la1.hlFormula = q ∧ la2.hlFormula = p))
           | _ => false) &&
          decide (G = ld.hlReferences ∪ lc1.hlReferences.erase la1.hlLineNumber ∪
            lc2.hlReferences.erase la2.hlLineNumber)
      | _, _, _, _, _ => false
  | .raa a c =>
      match hlLookupLine P a, hlLookupLine P c with
      | some la, some lc => decide (la.hlJustification = .assumption ∧
          phi = neg la.hlFormula) && hlContradiction lc.hlFormula &&
          decide (G = lc.hlReferences.erase la.hlLineNumber)
      | _, _ => false
  | .forallElim m =>
      match hlLookupLine P m with
      | some lm =>
          let src := hlCollectForalls lm.hlFormula
          let tgt := hlCollectForalls phi
          match hlEliminationCount src.1 tgt.1 with
          | some k => (hlInferWitnessConstsK src.1 src.2 k tgt.2).isSome && decide (G = lm.hlReferences)
          | none => false
      | none => false
  | .existsIntro m =>
      match hlLookupLine P m with
      | some lm =>
          let c := hlCollectExists phi
          decide (c.1 ≠ []) &&
          (List.range (c.1.length + 1)).any (fun k =>
            (hlInferWitnessConstsK c.1 (hlPrefixExists (c.1.drop k) c.2) k lm.hlFormula).isSome) &&
          decide (G = lm.hlReferences)
      | none => false
  | .forallIntro m =>
      match hlLookupLine P m with
      | some lm =>
          let c := hlCollectForalls phi
          decide (c.1 ≠ []) &&
          match hlInferWitnessConstsK c.1 c.2 c.1.length lm.hlFormula with
          | some cs =>
              let pairs := (c.1.zip cs).filter (fun xc => xc.2 ≠ "")
              decide (hlAbstractMany pairs lm.hlFormula = some c.2) &&
              pairs.all (fun xc => xc.2 ∉ hlAssumptionConstants P (src P l.hlLineNumber G)) &&
              decide (G = lm.hlReferences)
          | none => false
      | none => false
  | .existsElim m a c =>
      match hlLookupLine P m, hlLookupLine P a, hlLookupLine P c with
      | some lm, some la, some lc =>
          let s := hlCollectExists lm.hlFormula
          let t := hlCollectExists la.hlFormula
          let delta := lc.hlReferences.erase la.hlLineNumber
          let deltaSrc := (src P lc.hlLineNumber lc.hlReferences).erase la.hlLineNumber
          decide (s.1 ≠ [] ∧ la.hlJustification = .assumption) &&
          match hlEliminationCount s.1 t.1 with
          | some k =>
              let template := hlPrefixExists t.1 s.2
              match hlInferWitnessConstsK s.1 template k la.hlFormula with
              | some cs =>
                  let pairs := ((s.1.take k).zip cs).filter (fun xc => xc.2 ≠ "")
                  decide (hlAbstractMany pairs la.hlFormula = some template) &&
                  pairs.all (fun w => w.2 ∉ hlConstantsInFormula lc.hlFormula ∧
                    w.2 ∉ hlReferencedConstants P deltaSrc) &&
                  decide (phi = lc.hlFormula ∧ G = lm.hlReferences ∪ delta)
              | none => false
          | none => false
      | _, _, _ => false
  | .eqIntro =>
      match phi with
      | pred E [const a, const b] => decide (E = "=" ∧ a = b ∧ G = ∅)
      | _ => false
  | .eqElim m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match hlEqualityFormula ln.hlFormula with
          | some (const a, const b) => hlEqualUpToConstantReplacement a b lm.hlFormula phi &&
              decide (G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .lem => hlExcludedMiddle phi
  | .propTaut ms =>
      ms.all (fun m => (hlLookupLine P m).isSome) &&
      hlPropositionalConsequence (hlMapFilter (hlFormulaAt P) ms) phi &&
      decide (G = hlReferenceUnion P ms)
  | .iffIntro m n =>
      match hlLookupLine P m, hlLookupLine P n, phi with
      | some lm, some ln, iff u v =>
          match lm.hlFormula, ln.hlFormula with
          | impl p q, impl r s => decide (p = s ∧ q = r ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) ∧
              G = lm.hlReferences ∪ ln.hlReferences)
          | _, _ => false
      | _, _, _ => false
  | .iffElim m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match lm.hlFormula with
          | iff p q => decide (((ln.hlFormula = p ∧ phi = q) ∨ (ln.hlFormula = q ∧ phi = p)) ∧
              G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .qn m =>
      match hlLookupLine P m with
      | some lm => hlQuantifierNegationEquivalent lm.hlFormula phi && decide (G = lm.hlReferences)
      | none => false

theorem hlRuleOKG_hlDepSrc (P : HlProof) (l : HlLine) : hlRuleOKG hlDepSrc P l = hlRuleOK P l := by
  unfold hlRuleOKG hlRuleOK
  cases l.hlJustification <;> try rfl
  case forallIntro m =>
    simp only [hlDepSrc]
    generalize hlLookupLine P m = o
    cases o with
    | none => rfl
    | some lm =>
      simp only
      generalize hlInferWitnessConstsK _ _ _ _ = w
      cases w with
      | none => rfl
      | some cs =>
        simp only
        by_cases h : l.hlReferences = lm.hlReferences
        · rw [h]; rfl
        · simp [h]

/-! ## The generic checker -/

def hlLineOKG (src : HlAsmSrc) (P : HlProof) (l : HlLine) : Bool := hlStructureOK P l && hlRuleOKG src P l

def hlCorrectG (src : HlAsmSrc) (P : HlProof) : Bool := P.all (hlLineOKG src P)

theorem hlLineOKG_hlDepSrc (P : HlProof) (l : HlLine) : hlLineOKG hlDepSrc P l = hlLineOK P l := by
  simp [hlLineOKG, hlLineOK, hlRuleOKG_hlDepSrc]

theorem hlCorrectG_hlDepSrc (P : HlProof) : hlCorrectG hlDepSrc P = hlCorrect P := by
  unfold hlCorrectG hlCorrect
  congr 1; funext l; exact hlLineOKG_hlDepSrc P l

/-! ## Assumptions in genuine Fitch scope -/

def hlFitchPremiseNumbers : HlFitchProof → List Int
  | [] => []
  | .line n _ r :: rest => if r = .premise then n :: hlFitchPremiseNumbers rest else hlFitchPremiseNumbers rest
  | .sub _ _ _ :: rest => hlFitchPremiseNumbers rest

mutual
def hlFitchScopeRecordItem : ISet → HlFItem → List (Int × ISet)
  | scope, .line n _ _ => [(n, scope)]
  | scope, .sub a _ body => (a, scope.insert a) :: hlFitchScopeRecord (scope.insert a) body
def hlFitchScopeRecord : ISet → HlFitchProof → List (Int × ISet)
  | _, [] => []
  | scope, i :: rest => hlFitchScopeRecordItem scope i ++ hlFitchScopeRecord scope rest
end

/-- Definition 19: the root premises together with the heads of the enclosing boxes.
Earlier derived lines and closed sibling boxes contribute nothing. -/
def hlFitchScopeOf (F : HlFitchProof) (n : Int) : ISet :=
  ((hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) F).lookup n).getD ∅

def hlScopeSrc (F : HlFitchProof) : HlAsmSrc := fun _ n _ => hlFitchScopeOf F n

/-! ## Fitch correctness -/

/-- The dependency-based erasure check and the scope-based eigenconstant check do different
jobs; both are required, with verified nesting and the sequent boundary. -/
def hlFitchCorrect (F : HlFitchProof) : Prop :=
  hlFitchVerified F ∧ hlCorrectG (hlScopeSrc F) (δH F) = true

instance (F : HlFitchProof) : Decidable (hlFitchCorrect F) := by
  unfold hlFitchCorrect; exact inferInstance

theorem hlFitchCorrect_verified {F : HlFitchProof} (h : hlFitchCorrect F) : hlFitchVerified F := h.1

theorem hlFitchCorrect_delta_verified {F : HlFitchProof} (h : hlFitchCorrect F) :
    hlVerifiedCorrect (δH F) := h.1.2.2.2.2

theorem hlOpenAssumptionFitch_not_hlFitchCorrect : ¬ hlFitchCorrect hlOpenAssumptionFitch := by
  decide +kernel

theorem hlOpenAssumptionFitch_fails_only_root_scope :
    hlFitchWellFormed hlOpenAssumptionFitch = true ∧
    hlCorrectG (hlScopeSrc hlOpenAssumptionFitch) (δH hlOpenAssumptionFitch) = true ∧
    hlConcludesAtTop hlOpenAssumptionFitch = false := by decide +kernel

end LF
