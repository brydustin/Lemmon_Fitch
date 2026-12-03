/-
Port of LF_HLW_Conclusion.thy: the emitted Fitch proof concludes with the root formula.
-/
import LemmonFitch.HL.Fuel

namespace LF

theorem hlEmitDerivationFuel_empty {fuel : List Unit} (ne : fuel ≠ []) (base : Nat)
    (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation)
    (h : (hlEmitDerivationFuel fuel base env scope first count d).1 = []) :
    ∃ i, (d.rule = .assume i ∨ d.rule = .premise i) ∧
      (hlEmitDerivationFuel fuel base env scope first count d).2 = (hlEnvironmentLine env i, first, count) := by
  cases fuel with
  | nil => exact absurd rfl ne
  | cons u fuel =>
      obtain ⟨phi, rule⟩ := d
      cases rule <;> simp [hlEmitDerivationFuel, HlDerivation.rule] at h ⊢

theorem hlEmitDerivation_empty (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int)
    (count : Nat) (d : HlDerivation) (h : (hlEmitDerivation base env scope first count d).1 = []) :
    ∃ i, (d.rule = .assume i ∨ d.rule = .premise i) ∧
      (hlEmitDerivation base env scope first count d).2 = (hlEnvironmentLine env i, first, count) :=
  hlEmitDerivationFuel_empty (by simp) base env scope first count d h

@[simp] theorem hlFlattenFitch_append (F G : HlFitchProof) :
    hlFlattenFitch (F ++ G) = hlFlattenFitch F ++ hlFlattenFitch G := by
  induction F <;> simp_all [hlFlattenFitch]

theorem hlFitchConclusion_last_line {F G : HlFitchProof} {n : Int} {p : HlFormula} {r : HlFRule}
    (h : F.getLast? = some (.line n p r)) : hlFitchConclusion (G ++ F) = some p := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' ++ [.line n p r] := by
    refine ⟨F.dropLast, ?_⟩
    have ne : F ≠ [] := by rintro rfl; cases h
    rw [List.getLast?_eq_some_getLast ne] at h
    rw [← Option.some.inj h]; exact (List.dropLast_concat_getLast ne).symm
  simp [hlFitchConclusion, hlFlattenFitch, hlFlattenFitchItem]

theorem hlClassifyAssumptions_root_not_assume (d : HlDerivation) (p : HlFormula) (i : Int) :
    hlClassifyAssumptions [] d ≠ .mk p (.assume i) := by
  obtain ⟨phi, rule⟩ := d
  cases rule <;> simp [hlClassifyAssumptions, hlClassifyRule]

theorem hlDerivationToFitch_premise (p : HlFormula) (i : Int) :
    hlDerivationToFitch (.mk p (.premise i)) = [.line 1 p .premise] := by
  simp [hlDerivationToFitch, hlPremiseEnvironment, hlPremisesOf, hlRulePremises, remdupsI, hlSortKey,
    hlInsortKey, hlNumberPremises, hlPremiseFitchLines, hlEmitDerivation, hlEmitDerivationFuel,
    hlDerivationSize, hlRuleSize]

theorem hlDerivationToFitch_conclusion {d : HlDerivation} (root : ∀ i, d.rule ≠ .assume i) :
    hlFitchConclusion (hlDerivationToFitch d) = some d.formula := by
  unfold hlDerivationToFitch
  dsimp only
  generalize hr : hlEmitDerivation _ _ _ _ _ d = r
  rcases hlEmitDerivation_last (maxlen (sortedSet (hlDerivationConstants d)) + 1) (hlPremiseEnvironment d)
      ((hlPremiseEnvironment d).map (·.2.2)) (1 + (hlPremiseEnvironment d).length) 0 d with h | ⟨j, h, -⟩
  · obtain ⟨i, hi, -⟩ := hlEmitDerivation_empty _ _ _ _ _ d h
    rcases hi with hi | hi
    · exact absurd hi (root i)
    · obtain ⟨phi, rule⟩ := d
      simp only [HlDerivation.rule] at hi; subst hi
      rw [← hr]
      have := hlDerivationToFitch_premise phi i
      unfold hlDerivationToFitch at this
      rw [this]; rfl
  · rw [← hr]; exact hlFitchConclusion_last_line h

theorem hlClassifiedDerivationToFitch_conclusion (d : HlDerivation) :
    hlFitchConclusion (hlDerivationToFitch (hlClassifyAssumptions [] d)) = some d.formula := by
  rw [hlDerivationToFitch_conclusion, hlClassifyAssumptions_root]
  intro i h
  obtain ⟨phi, rule⟩ := d
  exact hlClassifyAssumptions_root_not_assume ⟨phi, rule⟩ phi i (by
    simp only [hlClassifyAssumptions, HlDerivation.rule] at h ⊢; rw [h])

end LF
