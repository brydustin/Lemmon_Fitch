/-
Port of LF_HLW_Delta.thy: exact-layer scope regressions and the failed converse of Theorem 4.
-/
import LemmonFitch.HL.Examples

namespace LF
open HlFormula HlTerm

/-! ## Theorem 22 under the real Fitch checker -/

theorem hl_thm22_fitch_bad_rejected : ¬ hlFitchCorrect hl_thm22_fitch_bad := by decide +kernel

theorem hl_renaming_repair_hlFitchCorrect : hlFitchCorrect hl_thm22_fitch_good := by decide +kernel

theorem hl_sec2_fitch_hlFitchCorrect : hlFitchCorrect hl_sec2_fitch := by decide +kernel

theorem hl_ex11_ex12_fitch_witnesses_still_hold : hlFitchWellFormed hl_thm22_fitch_bad = true := by
  decide +kernel

/-- Theorem 4, the direction that fails: the bad Theorem 22 proof is rejected by the scope-based
Fitch checker, but its δ-image is a verified Lemmon proof (indeed `hl_thm22_lemmon`). -/
theorem hl_theorem_4_backward_fails :
    ¬ hlFitchCorrect hl_thm22_fitch_bad ∧ hlVerifiedCorrect (δH hl_thm22_fitch_bad) := by decide +kernel

theorem hl_theorem_22_delta_verified : δH hl_thm22_fitch_bad = hl_thm22_lemmon := by decide +kernel

/-! ## Regressions for actual nesting -/

def hlClosedBoxEscape : HlFitchProof :=
  [.sub 1 hlP [.line 2 hlP (.reit 1)], .line 3 hlP (.reit 2)]

theorem hlClosedBoxEscape_rejected :
    hlFitchWellFormed hlClosedBoxEscape = true ∧ hlVerifiedCorrect (δH hlClosedBoxEscape) ∧
    hlConcludesAtTop hlClosedBoxEscape = true ∧ hlFitchPremises hlClosedBoxEscape = [] ∧
    hlFitchConclusion hlClosedBoxEscape = some hlP ∧ ¬ hlFitchNestedWellFormed hlClosedBoxEscape ∧
    hlFitchPremiseClosed hlClosedBoxEscape = false ∧ ¬ hlFitchVerified hlClosedBoxEscape ∧
    ¬ hlFitchCorrect hlClosedBoxEscape := by decide +kernel

/-- Inaccessible citations are rejected even when the cited formula is valid. -/
theorem hlClosedBoxTautologyEscape_rejected :
    ¬ hlFitchNestedWellFormed
      [.sub 1 hlP [.line 2 (disj hlQ (neg hlQ)) .lem], .line 3 (disj hlQ (neg hlQ)) (.reit 2)] := by
  decide +kernel

theorem hlFakeDischarge_rejected :
    ¬ hlFitchNestedWellFormed
      [.line 1 hlP .premise, .line 2 hlP (.reit 1), .line 3 (impl hlP hlP) (.cp (1, 2))] := by decide +kernel

theorem hlDischargeFromOtherLevel_rejected :
    ¬ hlFitchNestedWellFormed
      [.sub 1 hlP [.sub 2 hlQ [.line 3 hlQ (.reit 2)], .line 4 hlP (.reit 1)],
       .line 5 (impl hlQ hlQ) (.cp (2, 3))] := by decide +kernel

theorem hlMalformedPlacement_rejected :
    ¬ hlFitchNestedWellFormed [.line 1 hlP .assume] ∧
    ¬ hlFitchNestedWellFormed [.line 1 (disj hlP (neg hlP)) .lem, .line 2 hlQ .premise] ∧
    ¬ hlFitchNestedWellFormed [.sub 1 hlP [.line 2 hlQ .premise], .line 3 (impl hlP hlQ) (.cp (1, 2))] ∧
    ¬ hlFitchNestedWellFormed [.sub 1 hlP [.sub 2 hlQ []], .line 3 (impl hlP hlQ) (.cp (1, 2))] ∧
    ¬ hlFitchNestedWellFormed [.line 2 hlP .premise, .line 1 hlQ .premise] ∧
    ¬ hlFitchNestedWellFormed [.line 1 hlP .premise, .line 1 hlQ .premise] := by decide +kernel

theorem hlImmediateAssumptionDischarge_accepted :
    hlFitchCorrect [.sub 1 hlP [], .line 2 (impl hlP hlP) (.cp (1, 1))] := by decide +kernel

theorem hlEnclosingCitation_accepted : hlFitchCorrect hl_fitch_cp_example := by decide +kernel

end LF
