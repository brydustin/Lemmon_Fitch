/-
Port of LF_HLW_Regression.thy: eigenconstants in outer premises, and a checked tree example for
every authoritative rule.
-/
import LemmonFitch.HL.Delta

namespace LF
open HlFormula HlTerm

def hl_premise_scope_source : HlProof := hl_thm22_lemmon.take 5

theorem hl_premise_scope_source_verified : hlVerifiedCorrect hl_premise_scope_source := by decide +kernel

theorem hl_premise_scope_checked_repaired :
    (hlLemmonToFitchChecked hl_premise_scope_source).elim (fun _ => false) (fun rF =>
      decide (rF.1 = .viaTree ∧ hlFitchCorrect rF.2 ∧
        hlConclusion (δH rF.2) = hlConclusion hl_premise_scope_source)) = true := by decide +kernel

theorem hl_premise_scope_tree_repaired :
    ((hlToDerivation hl_premise_scope_source).map fun d => decide (hlFitchCorrect (hlDerivationToFitch d)))
      = some true := by decide +kernel

def hl_exists_premise_scope_source : HlProof :=
  [⟨1, ex hlx (hlPredG (var hlx)), .assumption, ⟪1⟫⟩,
   ⟨2, all hlx (impl (hlPredG (var hlx)) hlP), .assumption, ⟪2⟫⟩,
   ⟨3, hlPredF (const hla), .assumption, ⟪3⟫⟩, ⟨4, hlPredG (const hla), .assumption, ⟪4⟫⟩,
   ⟨5, impl (hlPredG (const hla)) hlP, .forallElim 2, ⟪2⟫⟩, ⟨6, hlP, .mp 5 4, ⟪2, 4⟫⟩,
   ⟨7, hlP, .existsElim 1 4 6, ⟪1, 2⟫⟩, ⟨8, conj (hlPredF (const hla)) hlP, .andIntro 3 7, ⟪1, 2, 3⟫⟩]

theorem hl_exists_premise_source_verified : hlVerifiedCorrect hl_exists_premise_scope_source := by
  decide +kernel

theorem hl_exists_premise_scope_checked_repaired :
    (hlLemmonToFitchChecked hl_exists_premise_scope_source).elim (fun _ => false) (fun rF =>
      decide (rF.1 = .viaTree ∧ hlFitchCorrect rF.2 ∧
        hlConclusion (δH rF.2) = hlConclusion hl_exists_premise_scope_source)) = true := by decide +kernel

theorem hl_exists_premise_scope_tree_repaired :
    ((hlToDerivation hl_exists_premise_scope_source).map fun d =>
      decide (hlFitchCorrect (hlDerivationToFitch d))) = some true := by decide +kernel

/-- Every authoritative rule has a checked tree example. -/
theorem hl_all_rules_tree_examples :
    hl_all_rule_examples.all (fun P => (hlViaTree P).elim (fun _ => false) (fun rF =>
      decide (hlFitchCorrect rF.2 ∧ hlConclusion (δH rF.2) = hlConclusion P))) = true := by decide +kernel

end LF
