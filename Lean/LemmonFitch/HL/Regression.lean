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

/-! ## ∀ Intro on part of a quantifier prefix

Line 3 generalises `b` alone; the inner `∀x` stands on the cited line. In the second proof `b`
occurs in the assumption the line depends on, so the step is rejected. -/

def hl_partial_forall_source : HlProof :=
  [⟨1, all "z" (all "x" (pred "R" [var "x", var "z"])), .assumption, ⟪1⟫⟩,
   ⟨2, all "x" (pred "R" [var "x", const "b"]), .forallElim 1, ⟪1⟫⟩,
   ⟨3, all "y" (all "x" (pred "R" [var "x", var "y"])), .forallIntro 2, ⟪1⟫⟩]

theorem hl_partial_forall_verified : hlVerifiedCorrect hl_partial_forall_source := by decide +kernel

theorem hl_partial_forall_checked :
    (hlLemmonToFitchChecked hl_partial_forall_source).elim (fun _ => false) (fun rF =>
      decide (hlFitchCorrect rF.2 ∧
        hlConclusion (δH rF.2) = hlConclusion hl_partial_forall_source)) = true := by decide +kernel

def hl_partial_forall_eigen_source : HlProof :=
  [⟨1, all "x" (pred "R" [var "x", const "b"]), .assumption, ⟪1⟫⟩,
   ⟨2, all "y" (all "x" (pred "R" [var "x", var "y"])), .forallIntro 1, ⟪1⟫⟩]

theorem hl_partial_forall_eigen_rejected :
    hl_partial_forall_eigen_source.map (hlLineOK hl_partial_forall_eigen_source) = [true, false] := by
  decide +kernel

/-- Every authoritative rule has a checked tree example. -/
theorem hl_all_rules_tree_examples :
    hl_all_rule_examples.all (fun P => (hlViaTree P).elim (fun _ => false) (fun rF =>
      decide (hlFitchCorrect rF.2 ∧ hlConclusion (δH rF.2) = hlConclusion P))) = true := by decide +kernel

end LF
