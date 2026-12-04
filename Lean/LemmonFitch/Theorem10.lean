/-
Port of LF_Theorem10.thy: Theorem 10 as the paper states it.  Examples 11
and 12 are correct Lemmon proofs with no well-formed Fitch image at all,
positional or otherwise.  Also: every rejection of the direct translation
is a source with no well-formed positional image, and the checks are
sufficient but not necessary.
-/
import LemmonFitch.Span

namespace LF

/-- **Proposition 20**: a line cites only earlier lines whose scope path is a
prefix of its own. -/
theorem proposition_20 {F : FitchProof} {fl : FLine} {m : Nat} (wf : fitchWF F)
    (hfl : fl ∈ flatten F) (hm : m ∈ fl.flRule.citedLines) :
    m < fl.flNum ∧ ∃ fl', findFL (flatten F) m = some fl' ∧ fl'.flScope <+: fl.flScope := by
  have cok : citationOK F fl = true := List.all_eq_true.1 wf.2.2.2.2.2.2 fl hfl
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cok
  obtain ⟨h1, h2⟩ := cok.1 m hm
  refine ⟨h1, ?_⟩
  split at h2
  · simp at h2
  · rename_i fl' hf; exact ⟨fl', hf, List.isPrefixOf_iff_prefix.1 h2⟩

/-- A discharging line of the source names a subproof of any image. -/
theorem image_subproof {F : FitchProof} {P : LemmonProof} {l : PLine} {a c : Nat}
    (wf : fitchWF F) (img : fitchImage F P) (hl : l ∈ P) (jl : l.justification ≠ .assumption)
    (d : (a, c) ∈ l.justification.dischargePairs) :
    ∃ s q, (s, q) ∈ subs F ∧ s.a = a ∧ s.last = c := by
  obtain ⟨fl, m, lm⟩ := img.1 l hl
  have r := ruleMatches_not_assumption jl lm.2.2
  have := citationOK_subs wf m (s := (a, c)) (by rw [r, citedSubs_toFitch]; exact d)
  obtain ⟨s, hs, h1, h2⟩ := subrefs_subs_proof this
  exact ⟨s, _, hs, h1, h2⟩

theorem is_prefix_antisym {xs ys : List Nat} (h1 : xs <+: ys) (h2 : ys <+: xs) : xs = ys :=
  h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le)

/-! ## Example 11: the discharges do not nest -/

theorem theorem_10_ex11 : ¬ ∃ F, fitchWF F ∧ fitchImage F ex11 := by
  rintro ⟨F, wf, img⟩
  obtain ⟨s1, p1, hs1, a1, c1⟩ := image_subproof (l := ⟨4, .impl Pf (.conj Pf Qf), .cp 1 3, ⦃2⦄⟩)
    (a := 1) (c := 3) wf img (by simp [ex11]) (by simp) (by simp [Just.dischargePairs])
  obtain ⟨s2, p2, hs2, a2, c2⟩ := image_subproof
    (l := ⟨5, .impl Qf (.impl Pf (.conj Pf Qf)), .cp 2 4, ⦃⦄⟩)
    (a := 2) (c := 4) wf img (by simp [ex11]) (by simp) (by simp [Just.dischargePairs])
  have r1 := subs_subrefs_proof hs1
  have r2 := subs_subrefs_proof hs2
  rw [a1, c1] at r1; rw [a2, c2] at r2
  obtain ⟨-, ⟨f3, rr3, e3⟩⟩ := subrefs_lines wf r1
  obtain ⟨⟨f2, e2⟩, -⟩ := subrefs_lines wf r2
  have A := (subs_span wf hs1 e2).2 (by simp [a1, c1])
  have B := (subs_span wf hs2 e3).2 (by simp [a2, c2])
  rw [a1] at A; rw [a2] at B
  have := is_prefix_antisym A B
  simp at this

/-! ## Example 12: a line trapped inside a subproof it does not depend on -/

theorem theorem_10_ex12 : ¬ ∃ F, fitchWF F ∧ fitchImage F ex12 := by
  rintro ⟨F, wf, img⟩
  obtain ⟨s, p, hs, a1, c1⟩ := image_subproof (l := ⟨5, .impl Qf (.conj Qf Qf), .cp 2 4, ⦃⦄⟩)
    (a := 2) (c := 4) wf img (by simp [ex12]) (by simp) (by simp [Just.dischargePairs])
  obtain ⟨fl6, m6, lm6⟩ := img.1 ⟨6, .conj (.disj Pf Rf) (.impl Qf (.conj Qf Qf)), .andIntro 3 5, ⦃1⦄⟩
    (by simp [ex12])
  have n6 : fl6.flNum = 6 := lm6.1
  have r6 : fl6.flRule = .andIntro 3 5 := by
    have := ruleMatches_not_assumption (by simp) lm6.2.2; simpa [Just.toFitch] using this
  obtain ⟨-, fl3, f3, pre⟩ := proposition_20 wf m6 (m := 3) (by simp [r6, FRule.citedLines])
  obtain ⟨n3, m3⟩ := findFL_some f3
  have h3 := (subs_span wf hs m3).2 (by rw [a1, c1, n3]; decide)
  have h6 := (subs_span wf hs m6).1 (h3.trans pre)
  rw [c1, n6] at h6
  omega

/-- A laminar dependency family does not guarantee an image preserving the
original numbering (Example 12). -/
def dependencyLaminar (P : LemmonProof) : Prop :=
  ∀ a ∈ (P.filter (fun l => l.justification == .assumption)).map PLine.lineNumber,
  ∀ b ∈ (P.filter (fun l => l.justification == .assumption)).map PLine.lineNumber,
    (∀ x ∈ dependents P a, x ∈ dependents P b) ∨ (∀ x ∈ dependents P b, x ∈ dependents P a) ∨
    (∀ x ∈ dependents P a, x ∉ dependents P b)

instance (P : LemmonProof) : Decidable (dependencyLaminar P) := by
  unfold dependencyLaminar; exact inferInstance

theorem ex12_dependency_laminar : dependencyLaminar ex12 := by decide +kernel

theorem dependency_laminar_not_sufficient :
    ¬ ∀ P, lemmonCorrect P ∧ dependencyLaminar P → ∃ F, fitchWF F ∧ noDuplication F P := by
  intro C
  obtain ⟨F, wf, nd⟩ := C ex12 ⟨correct_sources.2.2.1, ex12_dependency_laminar⟩
  exact theorem_10_ex12 ⟨F, wf, nd.1⟩

/-! ## Theorem 10 -/

/-- **Theorem 10.** There are correct Lemmon proofs with no positional Fitch
image. -/
theorem theorem_10 :
    (lemmonCorrect ex11 ∧ ¬ ∃ F, fitchWF F ∧ positionalImage F ex11) ∧
    (lemmonCorrect ex12 ∧ ¬ ∃ F, fitchWF F ∧ positionalImage F ex12) :=
  ⟨⟨correct_sources.2.1, fun ⟨F, wf, img⟩ => theorem_10_ex11 ⟨F, wf, positionalImage_fitchImage img⟩⟩,
   ⟨correct_sources.2.2.1, fun ⟨F, wf, img⟩ => theorem_10_ex12 ⟨F, wf, positionalImage_fitchImage img⟩⟩⟩

/-! ## The remaining two rejections also have no image -/

def backCP : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .impl Qf Pf, .cp 2 1, ⦃1⦄⟩ ]

def reused : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .conj Pf Qf, .andIntro 1 2, ⦃1, 2⦄⟩
  , ⟨4, .disj Pf Rf, .orIntroL 1, ⦃1⦄⟩
  , ⟨5, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩
  , ⟨6, .impl Qf (.disj Pf Rf), .cp 2 4, ⦃1⦄⟩ ]

theorem backCP_reused_correct_and_rejected :
    lemmonCorrect backCP ∧ lemmonToFitchDirect backCP = .inl (.boxReversed 2 1) ∧
    lemmonCorrect reused ∧ lemmonToFitchDirect reused = .inl (.assumptionReused 2 3 4) := by
  decide +kernel

/-- A cited subproof runs forwards. -/
theorem image_subproof_ordered {F : FitchProof} {P : LemmonProof} {l : PLine} {a c : Nat}
    (wf : fitchWF F) (img : fitchImage F P) (hl : l ∈ P) (jl : l.justification ≠ .assumption)
    (d : (a, c) ∈ l.justification.dischargePairs) : a ≤ c := by
  obtain ⟨s, q, sq, A, C⟩ := image_subproof wf img hl jl d
  have sr := subs_subrefs_proof sq
  rw [A, C] at sr
  obtain ⟨⟨f, hf⟩, -⟩ := subrefs_lines wf sr
  have := (subs_span wf sq hf).1 (by rw [A]; exact List.prefix_refl _)
  simp only at this
  omega

theorem backCP_no_positional_image : ¬ ∃ F, fitchWF F ∧ positionalImage F backCP := by
  rintro ⟨F, wf, img⟩
  have := image_subproof_ordered (l := ⟨3, .impl Qf Pf, .cp 2 1, ⦃1⦄⟩) (a := 2) (c := 1) wf
    (positionalImage_fitchImage img) (by simp [backCP]) (by simp) (by simp [Just.dischargePairs])
  omega

theorem reused_no_positional_image : ¬ ∃ F, fitchWF F ∧ positionalImage F reused := by
  rintro ⟨F, wf, img⟩
  have fimg := positionalImage_fitchImage img
  obtain ⟨s, q, sq, A, C⟩ := image_subproof (l := ⟨5, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩)
    (a := 2) (c := 3) wf fimg (by simp [reused]) (by simp) (by simp [Just.dischargePairs])
  obtain ⟨s', q', sq', A', C'⟩ := image_subproof (l := ⟨6, .impl Qf (.disj Pf Rf), .cp 2 4, ⦃1⦄⟩)
    (a := 2) (c := 4) wf fimg (by simp [reused]) (by simp) (by simp [Just.dischargePairs])
  obtain ⟨rfl, -⟩ := subs_unique_proof (fitchWF_nodup wf) sq sq' (by rw [A, A'])
  omega

/-- Every source the checks were built from has no well-formed positional
image. -/
theorem checks_reject_only_imageless_sources :
    (¬ ∃ F, fitchWF F ∧ positionalImage F ex11) ∧ (¬ ∃ F, fitchWF F ∧ positionalImage F ex12) ∧
    (¬ ∃ F, fitchWF F ∧ positionalImage F c27) ∧ (¬ ∃ F, fitchWF F ∧ positionalImage F premLate) ∧
    (¬ ∃ F, fitchWF F ∧ positionalImage F backCP) ∧ (¬ ∃ F, fitchWF F ∧ positionalImage F reused) :=
  ⟨theorem_10.1.2, theorem_10.2.2, sharedDischarge_no_positional_image c27_shared,
   premLate_no_positional_image, backCP_no_positional_image, reused_no_positional_image⟩

/-! ## The checks are sufficient, not necessary -/

def premMid : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, .disj Pf Rf, .orIntroL 1, ⦃1⦄⟩
  , ⟨3, Qf, .assumption, ⦃3⦄⟩
  , ⟨4, .disj Pf Rf, .orIntroL 1, ⦃1⦄⟩ ]

def premMidImage : FitchProof :=
  [ .line 1 Pf .premise
  , .line 2 (.disj Pf Rf) (.orIntroL 1)
  , .sub 3 Qf []
  , .line 4 (.disj Pf Rf) (.orIntroL 1) ]

theorem direct_checks_not_necessary :
    lemmonCorrect premMid ∧ lemmonToFitchDirect premMid = .inl (.premiseLate 3 2) ∧
    fitchCorrect premMidImage ∧ positionalImage premMidImage premMid ∧
    fitchPremises premMidImage = [Pf] ∧ fitchConclusion premMidImage = conclusion premMid := by
  decide +kernel

theorem direct_translation_incomplete :
    ∃ P, lemmonCorrect P ∧ (∃ F, fitchWF F ∧ positionalImage F P) ∧
      ¬ ∃ F, lemmonToFitchDirect P = .inr F := by
  obtain ⟨h1, h2, h3, h4, -⟩ := direct_checks_not_necessary
  refine ⟨premMid, h1, ⟨premMidImage, h3.1, h4⟩, ?_⟩
  rintro ⟨F, hF⟩; rw [h2] at hF; cases hF

end LF
