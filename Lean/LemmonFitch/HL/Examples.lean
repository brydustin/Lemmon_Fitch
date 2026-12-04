/-
Port of LF_HLW_Examples.thy: the paper's worked examples in the exact HL datatypes, checked
against the Haskell-shaped checker.
-/
import LemmonFitch.HL.Unfold

namespace LF
open HlFormula HlTerm

abbrev hlR : HlFormula := pred "R" []
abbrev hlPredG (t : HlTerm) : HlFormula := pred "G" [t]
abbrev hly : HlName := "y"

def hl_allx_G : HlFormula := all hlx (hlPredG (var hlx))
def hl_ally_G : HlFormula := all hly (hlPredG (var hly))

/-! ## Section 2: the running example -/

def hl_sec2_lemmon : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩,
   ⟨4, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩]

def hl_sec2_fitch : HlFitchProof :=
  [.line 1 hlP .premise, .sub 2 hlQ [.line 3 (conj hlP hlQ) (.andI 1 2)],
   .line 4 (impl hlQ (conj hlP hlQ)) (.cp (2, 3))]

/-! ## Example 11 (discharge order) and Example 12 (positional trapping) -/

def hl_ex11 : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩,
   ⟨4, impl hlP (conj hlP hlQ), .cp 1 3, ⟪2⟫⟩,
   ⟨5, impl hlQ (impl hlP (conj hlP hlQ)), .cp 2 4, ∅⟩]

def hl_ex12 : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, disj hlP hlR, .orIntro 1, ⟪1⟫⟩,
   ⟨4, conj hlQ hlQ, .andIntro 2 2, ⟪2⟫⟩, ⟨5, impl hlQ (conj hlQ hlQ), .cp 2 4, ∅⟩,
   ⟨6, conj (disj hlP hlR) (impl hlQ (conj hlQ hlQ)), .andIntro 3 5, ⟪1⟫⟩]

/-! ## Theorem 22: the eigenvariable proof -/

def hl_thm22_lemmon : HlProof :=
  [⟨1, hl_allx_G, .assumption, ⟪1⟫⟩, ⟨2, hlPredF (const hla), .assumption, ⟪2⟫⟩,
   ⟨3, hlPredG (const hla), .forallElim 1, ⟪1⟫⟩, ⟨4, hl_ally_G, .forallIntro 3, ⟪1⟫⟩,
   ⟨5, conj (hlPredF (const hla)) hl_ally_G, .andIntro 2 4, ⟪1, 2⟫⟩,
   ⟨6, impl (hlPredF (const hla)) (conj (hlPredF (const hla)) hl_ally_G), .cp 2 5, ⟪1⟫⟩]

def hl_thm22_fitch_bad : HlFitchProof :=
  [.line 1 hl_allx_G .premise,
   .sub 2 (hlPredF (const hla))
     [.line 3 (hlPredG (const hla)) (.forallE 1), .line 4 hl_ally_G (.forallI 3),
      .line 5 (conj (hlPredF (const hla)) hl_ally_G) (.andI 2 4)],
   .line 6 (impl (hlPredF (const hla)) (conj (hlPredF (const hla)) hl_ally_G)) (.cp (2, 5))]

def hl_thm22_fitch_good : HlFitchProof :=
  [.line 1 hl_allx_G .premise,
   .sub 2 (hlPredF (const hla))
     [.line 3 (hlPredG (const hlb)) (.forallE 1), .line 4 hl_ally_G (.forallI 3),
      .line 5 (conj (hlPredF (const hla)) hl_ally_G) (.andI 2 4)],
   .line 6 (impl (hlPredF (const hla)) (conj (hlPredF (const hla)) hl_ally_G)) (.cp (2, 5))]

/-! ## What the examples show -/

theorem hl_correct_sources :
    hlVerifiedCorrect hl_sec2_lemmon ∧ hlVerifiedCorrect hl_ex11 ∧ hlVerifiedCorrect hl_ex12 ∧
    hlVerifiedCorrect hl_thm22_lemmon ∧ hlFitchVerified hl_sec2_fitch := by decide +kernel

theorem hl_sec2_delta : δH hl_sec2_fitch = hl_sec2_lemmon := by decide +kernel

theorem hl_sec2_roundtrip : hlLemmonToFitchDirect hl_sec2_lemmon = .inr hl_sec2_fitch := by decide +kernel

theorem hl_example_11_not_positional : (hlLemmonToFitchDirect hl_ex11).isLeft = true := by decide +kernel
theorem hl_example_12_not_positional : (hlLemmonToFitchDirect hl_ex12).isLeft = true := by decide +kernel

/-- Examples 11 and 12 are correct, and the direct translation rejects both.
Theorem 10 itself, that neither has a positional Fitch image, is `hl_theorem_10`
in `HL/Theorem10.lean`. -/
theorem hl_direct_rejects_ex11_ex12 :
    (hlVerifiedCorrect hl_ex11 ∧ ∀ F, hlLemmonToFitchDirect hl_ex11 ≠ .inr F) ∧
    (hlVerifiedCorrect hl_ex12 ∧ ∀ F, hlLemmonToFitchDirect hl_ex12 ≠ .inr F) := by
  refine ⟨⟨hl_correct_sources.2.1, fun F h => ?_⟩, ⟨hl_correct_sources.2.2.1, fun F h => ?_⟩⟩
  · have := hl_example_11_not_positional; rw [h] at this; cases this
  · have := hl_example_12_not_positional; rw [h] at this; cases this

/-- `hlFitchVerified` does not impose the Fitch eigenconstant condition against every assumption in
scope, so it accepts the paper's bad Theorem 22 proof; `hlFitchCorrect` (Scope) rejects it. -/
theorem hl_thm22_fitch_bad_currently_accepted : hlFitchVerified hl_thm22_fitch_bad := by decide +kernel

theorem hl_renaming_repair : hlFitchVerified hl_thm22_fitch_good := by decide +kernel

theorem hl_theorem_22_delta : δH hl_thm22_fitch_bad = hl_thm22_lemmon := by decide +kernel

/-! ## Conjectures 27/28: the shared-discharge witness

Two boxes, (1,3) and (2,3), nest but close at the same line: the third obstruction. -/

def hl_c27 : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩,
   ⟨4, impl hlP (conj hlP hlQ), .cp 1 3, ⟪2⟫⟩, ⟨5, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩]

theorem hl_c27_correct : hlVerifiedCorrect hl_c27 := by decide +kernel

theorem hl_c27_rejected : hlLemmonToFitchDirect hl_c27 = .inl (.outOfScope 5 3 2) := by decide +kernel

/-! ## The two added invariants are extra

`hlCanonicalOrder` is not enforced by the checker: the cp example with its first two lines swapped. -/

def hl_cp_misordered : HlProof :=
  [⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩,
   ⟨4, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩]

theorem hl_cp_misordered_accepted_but_unverified :
    hlCorrect hl_cp_misordered = true ∧ ¬ hlVerifiedCorrect hl_cp_misordered := by decide +kernel

theorem hl_cp_misordered_only_order_fails :
    hlDependencyClosed hl_cp_misordered = true ∧ ¬ hlCanonicalOrder hl_cp_misordered := by decide +kernel

theorem hl_cp_misordered_same_conclusion : hlConclusion hl_cp_misordered = hlConclusion hl_cp_example := by
  decide +kernel

/-! `hlDependencyClosed` is not enforced either: `lem` leaves the dependency set free. -/

def hl_lem_free_dependency : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, disj hlQ (neg hlQ), .lem, ⟪2⟫⟩]

theorem hl_lem_free_dependency_accepted_but_unverified :
    hlCorrect hl_lem_free_dependency = true ∧ ¬ hlVerifiedCorrect hl_lem_free_dependency := by decide +kernel

theorem hl_lem_free_dependency_only_closure_fails :
    hlCanonicalOrder hl_lem_free_dependency ∧ hlDependencyClosed hl_lem_free_dependency = false := by
  decide +kernel

theorem hl_lem_free_dependency_sequent :
    hlOpenPremises hl_lem_free_dependency = [] ∧
    hlConclusion hl_lem_free_dependency = some (disj hlQ (neg hlQ)) := by decide +kernel

theorem hl_lem_free_dependency_conclusion_valid (M : HlInterp α) (asg : HlName → α) :
    hlSatisfies M asg (disj hlQ (neg hlQ)) := Classical.em _

def hl_lem_inflated : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, disj hlQ (neg hlQ), .lem, ⟪1, 2⟫⟩,
   ⟨4, impl hlP (disj hlQ (neg hlQ)), .cp 1 3, ⟪2⟫⟩]

theorem hl_lem_inflated_fully_verified : hlVerifiedCorrect hl_lem_inflated := by decide +kernel

theorem hl_lem_inflated_reports_a_premise : hlOpenPremises hl_lem_inflated = [hlQ] := by decide +kernel

theorem hl_lem_inflated_conclusion_valid (M : HlInterp α) (asg : HlName → α) :
    hlSatisfies M asg (impl hlP (disj hlQ (neg hlQ))) := fun _ => Classical.em _

/-! Neither witness is unsound: `hlCorrect_sound` (HL/CheckerSound) proves the supplied checker
sound with neither added invariant. -/

end LF
