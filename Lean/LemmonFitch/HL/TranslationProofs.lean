/-
Port of LF_HLW_Translation_Proofs.thy: the HL citation-DAG unfolding succeeds on every verified
source, and what the checked translation guarantees of its output.
-/
import LemmonFitch.HL.Unfold

namespace LF
open HlFormula HlTerm HlLine

/-! ## Every checked citation exists -/

theorem hlRuleOK_cited_exists {P : HlProof} {l : HlLine} {m : Int} (rule : hlRuleOK P l = true)
    (hm : m ∈ hlCitedLines l.hlJustification) : (hlLookupLine P m).isSome := by
  cases hj : l.hlJustification <;>
    simp only [hj, hlCitedLines, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm <;>
    simp only [hlRuleOK, hj] at rule
  case propTaut ms =>
    simp only [Bool.and_eq_true, List.all_eq_true] at rule
    exact rule.1.1 m hm
  all_goals
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    (cases h : hlLookupLine P m with
      | some _ => rfl
      | none => simp_all)

theorem hlSequenceOptions_success {β : Type} :
    ∀ xs : List (Option β), (hlSequenceOptions xs).isSome ↔ ∀ x ∈ xs, x.isSome
  | [] => by simp [hlSequenceOptions]
  | none :: xs => by simp [hlSequenceOptions]
  | some x :: xs => by
      simp only [hlSequenceOptions, Option.isSome_map, List.mem_cons, forall_eq_or_imp, Option.isSome_some,
        true_and]
      exact hlSequenceOptions_success xs

theorem hlUnfoldDerivation_step {P : HlProof} {n : Int} {l : HlLine} {fuel : Nat}
    (lookup : hlLookupLine P n = some l) (rule : hlRuleOK P l = true)
    (children : ∀ m ∈ hlCitedLines l.hlJustification, (hlUnfoldDerivation fuel P m).isSome) :
    (hlUnfoldDerivation (fuel + 1) P n).isSome := by
  have ex := fun m hm => hlRuleOK_cited_exists (m := m) rule hm
  have fa : ∀ m ∈ hlCitedLines l.hlJustification, (hlFormulaAt P m).isSome := fun m hm => by
    simp [hlFormulaAt, ex m hm]
  simp only [hlUnfoldDerivation, lookup]
  cases hj : l.hlJustification <;> simp only [hj, hlCitedLines, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at children fa ⊢
  case propTaut ms =>
    simp only [Option.isSome_map]
    exact (hlSequenceOptions_success _).2 fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact children m hm
  all_goals
    simp only [Option.isSome_iff_exists] at children fa
    first
    | rfl
    | (obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩⟩ := children
       obtain ⟨⟨_, f1⟩, ⟨_, f2⟩, ⟨_, f3⟩, ⟨_, f4⟩, ⟨_, f5⟩⟩ := fa
       simp [h1, h2, h3, h4, h5, f1, f2, f3, f4, f5])
    | (obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := children
       obtain ⟨⟨_, f1⟩, ⟨_, f2⟩, ⟨_, f3⟩⟩ := fa
       simp [h1, h2, h3, f1, f2, f3])
    | (obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := children; obtain ⟨⟨_, f1⟩, ⟨_, f2⟩⟩ := fa; simp [h1, h2, f1, f2])
    | (obtain ⟨_, h1⟩ := children; simp [h1])
    | skip

/-! ## A finite rank for the citation graph -/

def hlCitationRank (P : HlProof) (n : Int) : Nat := (P.filter fun l => l.hlLineNumber < n).length

theorem hlCitationRank_le_length (P : HlProof) (n : Int) : hlCitationRank P n ≤ P.length :=
  List.length_filter_le _ _

theorem hlCitationRank_strict {P : HlProof} {m n : Int} {lm : HlLine} (lookup : hlLookupLine P m = some lm)
    (smaller : m < n) : hlCitationRank P m < hlCitationRank P n := by
  have mem := hlLookupLine_in_set lookup
  have num := hlLookupLine_number lookup
  unfold hlCitationRank
  clear lookup
  induction P with
  | nil => exact absurd mem List.not_mem_nil
  | cons k ks ih =>
      simp only [List.filter_cons]
      rcases List.mem_cons.1 mem with rfl | mem
      · have h1 : ¬ lm.hlLineNumber < m := by omega
        have h2 : lm.hlLineNumber < n := by omega
        simp only [h1, h2, decide_false, decide_true, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons]
        have : (ks.filter fun l => l.hlLineNumber < m).length ≤ (ks.filter fun l => l.hlLineNumber < n).length :=
          by rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
             exact List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at *; omega
        omega
      · have := ih mem
        by_cases h1 : k.hlLineNumber < m
        · have h2 : k.hlLineNumber < n := by omega
          simp only [h1, h2, decide_true, ite_true, List.length_cons]; omega
        · by_cases h2 : k.hlLineNumber < n
          · simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
              List.length_cons]; omega
          · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]; omega

theorem hlUnfoldDerivation_succeeds {P : HlProof} (correct : hlCorrect P = true) :
    ∀ (fuel : Nat) (n : Int) (l : HlLine), hlLookupLine P n = some l → hlCitationRank P n < fuel →
      (hlUnfoldDerivation fuel P n).isSome
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, l, lookup, rank => by
      have ok := List.all_eq_true.1 correct l (hlLookupLine_in_set lookup)
      simp only [hlLineOK, Bool.and_eq_true] at ok
      obtain ⟨st, rule⟩ := ok
      have num := hlLookupLine_number lookup
      refine hlUnfoldDerivation_step lookup rule fun m hm => ?_
      obtain ⟨lm, hlm⟩ := Option.isSome_iff_exists.1 (hlRuleOK_cited_exists rule hm)
      simp only [hlStructureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at st
      have lt := hlCitationRank_strict hlm (num ▸ st.2 m hm)
      exact hlUnfoldDerivation_succeeds correct fuel m lm hlm (by omega)

/-! ## The exact source-to-tree interface succeeds -/

theorem hlToDerivation_total {P : HlProof} (verified : hlVerifiedCorrect P) (ne : P ≠ []) :
    (hlToDerivation P).isSome := by
  have mem := List.getLast_mem ne
  have lookup := hlCorrect_lookup_self verified.1 mem
  have := hlUnfoldDerivation_succeeds verified.1 (P.length + 1) _ _ lookup
    (Nat.lt_succ_of_le (hlCitationRank_le_length _ _))
  unfold hlToDerivation
  rw [ite_cond_eq_false _ _ (eq_false (by simp [ne, verified]))]
  simp only [List.getLast?_eq_some_getLast ne, Option.map_some, Option.getD_some, Option.isSome_map]
  exact this

theorem hlUnfoldDerivation_formula {fuel : Nat} {P : HlProof} {n : Int} {d : HlDerivation}
    (h : hlUnfoldDerivation fuel P n = some d) : hlFormulaAt P n = some d.formula := by
  cases fuel with
  | zero => simp [hlUnfoldDerivation] at h
  | succ fuel =>
      simp only [hlUnfoldDerivation] at h
      cases hl : hlLookupLine P n with
      | none => simp [hl] at h
      | some l =>
          simp only [hl] at h
          simp only [hlFormulaAt, hl, Option.map_some, Option.some.injEq]
          cases hj : l.hlJustification <;> simp only [hj] at h <;> (repeat' split at h) <;>
            first
            | (simp only [Option.some.injEq] at h; subst h; rfl)
            | (simp only [Option.map_eq_some_iff, Function.comp] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
            | (simp at h)

@[simp] theorem hlClassifyAssumptions_formula (bound : List Int) (d : HlDerivation) :
    (hlClassifyAssumptions bound d).formula = d.formula := by
  cases d; rfl

theorem hlToDerivation_conclusion {P : HlProof} {d : HlDerivation} (h : hlToDerivation P = some d) :
    hlConclusion P = some d.formula := by
  unfold hlToDerivation at h
  split at h; · cases h
  rename_i hc
  have ne : P ≠ [] := fun e => hc (.inl e)
  have correct : hlCorrect P = true := (Classical.not_not.1 (not_or.1 hc).2).1
  rw [List.getLast?_eq_some_getLast ne] at h
  simp only [Option.map_some, Option.getD_some, Option.map_eq_some_iff] at h
  obtain ⟨d0, hd0, rfl⟩ := h
  have := hlUnfoldDerivation_formula hd0
  rw [hlFormulaAt, hlCorrect_lookup_self correct (List.getLast_mem ne)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  simp [hlConclusion, List.getLast?_eq_some_getLast ne, this]

/-! ## Formula preservation through the Fitch representation -/

theorem hlLemmonToFitchDirect_conclusion {P : HlProof} {F : HlFitchProof}
    (direct : hlLemmonToFitchDirect P = .inr F) : hlConclusion (δH F) = hlConclusion P := by
  have pos := congrArg (List.map Prod.snd) (hlLemmonToFitchDirect_positional direct)
  simp only [List.map_map, Function.comp_def] at pos
  have fm := hlFitchToLemmonFrom_formulas [] (hlFlattenFitch F)
  have e : (δH F).map hlFormula = P.map hlFormula := by
    rw [show δH F = (hlFitchToLemmonFrom [] (hlFlattenFitch F)).2 from rfl, fm]; exact pos
  have := congrArg List.getLast? e
  simp only [List.getLast?_map] at this
  exact this

/-- The checked interface's output guarantee.  Fitch validity comes from the executable validator;
that the validator accepts every unfolded source is a separate obligation. -/
theorem hlViaTree_accepted {P : HlProof} {route : HlRoute} {F : HlFitchProof}
    (h : hlViaTree P = .inr (route, F)) :
    hlFitchCorrect F ∧ hlConclusion (δH F) = hlConclusion P ∧ ∀ p ∈ hlFitchPremises F, p ∈ hlOpenPremises P := by
  unfold hlViaTree at h
  split at h; · cases h
  dsimp only at h
  split at h
  · rename_i acc; simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact ⟨acc.1, acc.2.2, acc.2.1⟩
  · cases h

theorem hlLemmonToFitchChecked_accepted {P : HlProof} {route : HlRoute} {F : HlFitchProof}
    (h : hlLemmonToFitchChecked P = .inr (route, F)) :
    hlFitchCorrect F ∧ hlConclusion (δH F) = hlConclusion P ∧ ∀ p ∈ hlFitchPremises F, p ∈ hlOpenPremises P := by
  unfold hlLemmonToFitchChecked at h
  split at h
  · split at h
    · rename_i acc; simp only [Sum.inr.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨acc.1, acc.2.2, acc.2.1⟩
    · exact hlViaTree_accepted h
  · exact hlViaTree_accepted h

/-! ## Unused source assumptions must not enlarge the target sequent -/

def hl_unused_premise_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, disj hlQ (neg hlQ), .lem, ∅⟩]

theorem hl_unused_premise_source :
    hlVerifiedCorrect hl_unused_premise_example ∧ hlOpenPremises hl_unused_premise_example = [] := by
  decide +kernel

theorem hl_unused_premise_direct_enlarges_context :
    (hlLemmonToFitchDirect hl_unused_premise_example).elim (fun _ => false)
      (fun F => decide (hlFitchCorrect F ∧ hlFitchPremises F = [hlP])) = true := by decide +kernel

theorem hl_unused_premise_checked_preserves_context :
    (hlLemmonToFitchChecked hl_unused_premise_example).elim (fun _ => false) (fun rF =>
      decide (rF.1 = .viaTree ∧ hlFitchCorrect rF.2 ∧ hlFitchPremises rF.2 = [] ∧
        hlConclusion (δH rF.2) = hlConclusion hl_unused_premise_example)) = true := by decide +kernel

end LF
