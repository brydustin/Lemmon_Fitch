/-
Port of LF_HLW_Fitch_Semantics.thy: soundness of exact-layer Fitch proofs from their
displayed outer premises.
-/
import LemmonFitch.HL.Scope
import LemmonFitch.HL.Semantics

namespace LF
open HlFormula HlTerm

theorem hlFitchVerified_sound {F : HlFitchProof} {M : HlInterp α} {asg : HlName → α} {goal : HlFormula}
    (verified : hlFitchVerified F) (standard : hlStandardInterpretation M)
    (conclusion : hlFitchConclusion F = some goal)
    (premises_true : ∀ p ∈ hlFitchPremises F, hlSatisfies M asg p) : hlSatisfies M asg goal := by
  obtain ⟨-, -, -, closed, correct⟩ := verified
  refine hlVerifiedCorrect_sound correct standard (by rw [hlFitchConclusion_delta]; exact conclusion) ?_
  intro p hp
  exact premises_true p (by simpa using List.all_eq_true.1 closed p hp)

theorem hlFitchCorrect_sound {F : HlFitchProof} {M : HlInterp α} {asg : HlName → α} {goal : HlFormula}
    (h : hlFitchCorrect F) (standard : hlStandardInterpretation M)
    (conclusion : hlFitchConclusion F = some goal)
    (premises_true : ∀ p ∈ hlFitchPremises F, hlSatisfies M asg p) : hlSatisfies M asg goal :=
  hlFitchVerified_sound (hlFitchCorrect_verified h) standard conclusion premises_true

end LF
