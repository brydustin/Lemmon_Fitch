/-
Port of LF_HLW_Derivation_Renaming.thy: fresh renaming preserves every exact derivation rule.
-/
import LemmonFitch.HL.QuantifierRenaming

namespace LF
open HlFormula HlTerm

/-! ## Propositional rules under renaming -/

theorem hlPropositionalValue_cong {v w : HlFormula → Bool} :
    ∀ p : HlFormula, (∀ a ∈ hlPropositionalAtoms p, v a = w a) →
      hlPropositionalValue v p = hlPropositionalValue w p
  | pred P ts, h => h _ (by simp [hlPropositionalAtoms])
  | tv _, _ => rfl
  | neg p, h => by simp only [hlPropositionalValue, hlPropositionalValue_cong p h]
  | conj p q, h | disj p q, h | impl p q, h | iff p q, h => by
      simp only [hlPropositionalAtoms, List.mem_append] at h
      simp only [hlPropositionalValue, hlPropositionalValue_cong p fun a ha => h a (.inl ha),
        hlPropositionalValue_cong q fun a ha => h a (.inr ha)]
  | all x p, h | ex x p, h => h _ (by simp [hlPropositionalAtoms])

theorem hlPropositionalConsequence_valuations (G : List HlFormula) (p : HlFormula) :
    hlPropositionalConsequence G p = true ↔
      ∀ v, G.all (hlPropositionalValue v) = true → hlPropositionalValue v p = true := by
  constructor
  · intro cons v given
    let atoms := ((p :: G).flatMap hlPropositionalAtoms).eraseDups
    obtain ⟨w, hw, agree⟩ := hlValuations_complete v atoms
    have ag : ∀ q ∈ p :: G, hlPropositionalValue w q = hlPropositionalValue v q := fun q hq =>
      hlPropositionalValue_cong q fun a ha => agree a (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨q, hq, ha⟩))
    simp only [hlPropositionalConsequence, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at cons
    rcases cons w hw with h | h
    · have : G.all (hlPropositionalValue w) = true := List.all_eq_true.2 fun q hq => by
        rw [ag q (List.mem_cons_of_mem _ hq)]; exact List.all_eq_true.1 given q hq
      rw [this] at h; cases h
    · rw [← ag p List.mem_cons_self]; exact h
  · intro h
    simp only [hlPropositionalConsequence, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    intro v _
    cases hg : G.all (hlPropositionalValue v)
    · exact .inl rfl
    · exact .inr (h v hg)

theorem hlPropositionalValue_rename (old new : HlName) (v : HlFormula → Bool) :
    ∀ p : HlFormula, hlPropositionalValue v (hlRenameFormula old new p) =
      hlPropositionalValue (fun a => v (hlRenameFormula old new a)) p
  | pred _ _ | tv _ | all _ _ | ex _ _ => rfl
  | neg p => by simp only [hlRenameFormula, hlPropositionalValue, hlPropositionalValue_rename old new v p]
  | conj p q | disj p q | impl p q | iff p q => by
      simp only [hlRenameFormula, hlPropositionalValue, hlPropositionalValue_rename old new v p,
        hlPropositionalValue_rename old new v q]

theorem hlPropositionalConsequence_rename {G : List HlFormula} {p : HlFormula} (old new : HlName)
    (h : hlPropositionalConsequence G p = true) :
    hlPropositionalConsequence (G.map (hlRenameFormula old new)) (hlRenameFormula old new p) = true := by
  rw [hlPropositionalConsequence_valuations] at h ⊢
  intro v given
  rw [hlPropositionalValue_rename]
  apply h
  simp only [List.all_map, List.all_eq_true, Function.comp_apply] at given ⊢
  intro q hq; rw [← hlPropositionalValue_rename]; exact given q hq

theorem hlContradiction_rename {p : HlFormula} (old new : HlName) (h : hlContradiction p = true) :
    hlContradiction (hlRenameFormula old new p) = true := by
  unfold hlContradiction at h
  split at h
  · simp_all [hlRenameFormula, hlContradiction]
  · rename_i q r hr
    cases r <;> simp_all [hlRenameFormula, hlContradiction]
  · cases h

theorem hlExcludedMiddle_rename {p : HlFormula} (old new : HlName) (h : hlExcludedMiddle p = true) :
    hlExcludedMiddle (hlRenameFormula old new p) = true := by
  unfold hlExcludedMiddle at h
  split at h
  · simp_all [hlRenameFormula, hlExcludedMiddle]
  · rename_i q r hr
    cases r <;> simp_all [hlRenameFormula, hlExcludedMiddle]
  · cases h

theorem hlEqualityFormula_rename {p : HlFormula} {t u : HlTerm} (old new : HlName)
    (h : hlEqualityFormula p = some (t, u)) :
    hlEqualityFormula (hlRenameFormula old new p) = some (hlRenameTerm old new t, hlRenameTerm old new u) := by
  unfold hlEqualityFormula at h
  split at h
  · rename_i P a b
    split at h
    · simp_all [hlRenameFormula, hlEqualityFormula]
    · cases h
  · cases h

/-! ## Open assumptions and local freshness -/

theorem hlDropAssumption_map (a : Int) (g : HlFormula → HlFormula) (G : List (Int × HlFormula)) :
    hlDropAssumption a (G.map fun nf => (nf.1, g nf.2)) = (hlDropAssumption a G).map fun nf => (nf.1, g nf.2) := by
  simp [hlDropAssumption, List.filter_map, Function.comp_def]

mutual
theorem hlOpenAssumptions_rename (old new : HlName) : ∀ d : HlDerivation,
    hlOpenAssumptions (hlRenameDerivation old new d) =
      (hlOpenAssumptions d).map fun nf => (nf.1, hlRenameFormula old new nf.2)
  | .mk f r => by simp only [hlRenameDerivation, hlOpenAssumptions]; exact hlRuleOpen_rename old new f r
theorem hlRuleOpen_rename (old new : HlName) (f : HlFormula) : ∀ r : HlDRule,
    hlRuleOpen (hlRenameFormula old new f) (hlRenameRule old new r) =
      (hlRuleOpen f r).map fun nf => (nf.1, hlRenameFormula old new nf.2)
  | .assume _ | .premise _ | .eqI | .lem => rfl
  | .cp a _ d | .raa a _ d => by
      simp only [hlRenameRule, hlRuleOpen, hlOpenAssumptions_rename old new d, hlDropAssumption_map]
  | .orE d a _ e b _ h => by
      simp only [hlRenameRule, hlRuleOpen, hlOpenAssumptions_rename old new d, hlOpenAssumptions_rename old new e,
        hlOpenAssumptions_rename old new h, hlDropAssumption_map, List.map_append]
  | .existsE d a _ e => by
      simp only [hlRenameRule, hlRuleOpen, hlOpenAssumptions_rename old new d, hlOpenAssumptions_rename old new e,
        hlDropAssumption_map, List.map_append]
  | .mp d e | .mt d e | .andI d e | .eqE d e | .iffI d e | .iffE d e => by
      simp only [hlRenameRule, hlRuleOpen, hlOpenAssumptions_rename old new d, hlOpenAssumptions_rename old new e,
        List.map_append]
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => by
      simp only [hlRenameRule, hlRuleOpen, hlOpenAssumptions_rename old new d]
  | .propTaut ds => by simp only [hlRenameRule, hlRuleOpen]; exact hlListOpen_rename old new ds
theorem hlListOpen_rename (old new : HlName) : ∀ ds : List HlDerivation,
    hlListOpen (hlRenameList old new ds) = (hlListOpen ds).map fun nf => (nf.1, hlRenameFormula old new nf.2)
  | [] => rfl
  | d :: ds => by
      simp only [hlRenameList, hlListOpen, hlOpenAssumptions_rename old new d, hlListOpen_rename old new ds,
        List.map_append]
end

theorem hlOpenFormulas_rename (old new : HlName) (d : HlDerivation) :
    hlOpenFormulas (hlRenameDerivation old new d) = (hlOpenFormulas d).map (hlRenameFormula old new) := by
  simp [hlOpenFormulas, hlOpenAssumptions_rename, Function.comp_def]

theorem hlDischargeOK_rename {a : Int} {p : HlFormula} {d : HlDerivation} (old new : HlName)
    (h : hlDischargeOK a p d = true) :
    hlDischargeOK a (hlRenameFormula old new p) (hlRenameDerivation old new d) = true := by
  simp only [hlDischargeOK, hlOpenAssumptions_rename, List.all_map, List.all_eq_true, Function.comp_apply,
    decide_eq_true_eq] at h ⊢
  intro nf hnf e; rw [h nf hnf e]

mutual
theorem hlOpenAssumptions_in_formulas : ∀ (d : HlDerivation) (nf : Int × HlFormula),
    nf ∈ hlOpenAssumptions d → nf.2 ∈ hlDerivationFormulas d
  | .mk f r, nf, h => by
      simp only [hlOpenAssumptions] at h
      simp only [hlDerivationFormulas, List.mem_cons]
      exact hlRuleOpen_in_formulas f r nf h
theorem hlRuleOpen_in_formulas (f : HlFormula) : ∀ (r : HlDRule) (nf : Int × HlFormula),
    nf ∈ hlRuleOpen f r → nf.2 = f ∨ nf.2 ∈ hlRuleFormulas r
  | .assume _, nf, h | .premise _, nf, h => by
      simp only [hlRuleOpen, List.mem_singleton] at h; subst h; exact .inl rfl
  | .eqI, _, h | .lem, _, h => by simp [hlRuleOpen] at h
  | .cp a _ d, nf, h | .raa a _ d, nf, h => by
      simp only [hlRuleOpen, hlDropAssumption, List.mem_filter] at h
      simp only [hlRuleFormulas, List.mem_cons]
      exact .inr (.inr (hlOpenAssumptions_in_formulas d nf h.1))
  | .orE d a _ e b _ g, nf, h => by
      simp only [hlRuleOpen, hlDropAssumption, List.mem_append, List.mem_filter] at h
      simp only [hlRuleFormulas, List.mem_cons, List.mem_append]
      rcases h with (h | h) | h
      · exact .inr (.inr (.inr (.inl (.inl (hlOpenAssumptions_in_formulas d nf h)))))
      · exact .inr (.inr (.inr (.inl (.inr (hlOpenAssumptions_in_formulas e nf h.1)))))
      · exact .inr (.inr (.inr (.inr (hlOpenAssumptions_in_formulas g nf h.1))))
  | .existsE d a _ e, nf, h => by
      simp only [hlRuleOpen, hlDropAssumption, List.mem_append, List.mem_filter] at h
      simp only [hlRuleFormulas, List.mem_cons, List.mem_append]
      rcases h with h | h
      · exact .inr (.inr (.inl (hlOpenAssumptions_in_formulas d nf h)))
      · exact .inr (.inr (.inr (hlOpenAssumptions_in_formulas e nf h.1)))
  | .mp d e, nf, h | .mt d e, nf, h | .andI d e, nf, h | .eqE d e, nf, h | .iffI d e, nf, h
  | .iffE d e, nf, h => by
      simp only [hlRuleOpen, List.mem_append] at h
      simp only [hlRuleFormulas, List.mem_append]
      rcases h with h | h
      · exact .inr (.inl (hlOpenAssumptions_in_formulas d nf h))
      · exact .inr (.inr (hlOpenAssumptions_in_formulas e nf h))
  | .dn d, nf, h | .andE d, nf, h | .orI d, nf, h | .forallE d, nf, h | .forallI d, nf, h
  | .existsI d, nf, h | .qn d, nf, h => by
      simp only [hlRuleOpen] at h
      simp only [hlRuleFormulas]
      exact .inr (hlOpenAssumptions_in_formulas d nf h)
  | .propTaut ds, nf, h => by
      simp only [hlRuleOpen] at h
      simp only [hlRuleFormulas]
      exact .inr (hlListOpen_in_formulas ds nf h)
theorem hlListOpen_in_formulas : ∀ (ds : List HlDerivation) (nf : Int × HlFormula),
    nf ∈ hlListOpen ds → nf.2 ∈ hlListFormulas ds
  | [], _, h => by simp [hlListOpen] at h
  | d :: ds, nf, h => by
      simp only [hlListOpen, List.mem_append] at h
      simp only [hlListFormulas, List.mem_append]
      rcases h with h | h
      · exact .inl (hlOpenAssumptions_in_formulas d nf h)
      · exact .inr (hlListOpen_in_formulas ds nf h)
end

/-- `new` occurs in no formula of the list. -/
def HlFreshIn (new : HlName) (l : List HlFormula) : Prop := ∀ q ∈ l, new ∉ hlConstantsInFormula q

theorem hlFreshIn_scope {new : HlName} {l : List HlFormula} (h : HlFreshIn new l) :
    new ∉ hlConstantsInScope l := by
  simp only [hlConstantsInScope, List.mem_flatMap, not_exists, not_and]
  exact fun q hq => h q hq

theorem hlOpenFormulas_fresh {new : HlName} {d : HlDerivation} (h : HlFreshIn new (hlDerivationFormulas d)) :
    new ∉ hlConstantsInScope (hlOpenFormulas d) :=
  hlFreshIn_scope fun q hq => by
    obtain ⟨nf, hnf, rfl⟩ := List.mem_map.1 hq
    exact h _ (hlOpenAssumptions_in_formulas d nf hnf)

theorem hlOpenFormulas_drop_fresh {new : HlName} {d : HlDerivation} (a : Int)
    (h : HlFreshIn new (hlDerivationFormulas d)) :
    new ∉ hlConstantsInScope ((hlDropAssumption a (hlOpenAssumptions d)).map (·.2)) :=
  hlFreshIn_scope fun q hq => by
    obtain ⟨nf, hnf, rfl⟩ := List.mem_map.1 hq
    exact h _ (hlOpenAssumptions_in_formulas d nf (List.mem_filter.1 hnf).1)

theorem hlRenameDerivation_open_unchanged {old new : HlName} {d : HlDerivation}
    (h : old ∉ hlConstantsInScope (hlOpenFormulas d)) :
    hlOpenAssumptions (hlRenameDerivation old new d) = hlOpenAssumptions d := by
  rw [hlOpenAssumptions_rename]
  conv => rhs; rw [← List.map_id (hlOpenAssumptions d)]
  apply List.map_congr_left
  intro nf hnf
  rw [hlRenameFormula_absent]
  · rfl
  · intro hc; apply h
    simp only [hlConstantsInScope, hlOpenFormulas, List.mem_flatMap, List.mem_map]
    exact ⟨nf.2, ⟨nf, hnf, rfl⟩, hc⟩

theorem hlDerivationFormula_in_formulas (d : HlDerivation) : d.formula ∈ hlDerivationFormulas d := by
  cases d; simp [hlDerivationFormulas, HlDerivation.formula]

theorem hlOpenFormulas_drop_rename (old new : HlName) (a : Int) (d : HlDerivation) :
    (hlDropAssumption a (hlOpenAssumptions (hlRenameDerivation old new d))).map (·.2) =
      ((hlDropAssumption a (hlOpenAssumptions d)).map (·.2)).map (hlRenameFormula old new) := by
  simp [hlOpenAssumptions_rename, hlDropAssumption_map, Function.comp_def]

theorem hlRenameList_roots (old new : HlName) :
    ∀ ds : List HlDerivation, (hlRenameList old new ds).map HlDerivation.formula =
      (ds.map HlDerivation.formula).map (hlRenameFormula old new)
  | [] => rfl
  | d :: ds => by simp [hlRenameList, hlRenameList_roots old new ds]

/-! ## Fresh renaming preserves every exact derivation rule -/

mutual
theorem hlDerivationOK_rename {old new : HlName} (ho : old ≠ "") (hn : new ≠ "") : ∀ d : HlDerivation, hlDerivationOK d = true →
    HlFreshIn new (hlDerivationFormulas d) → hlDerivationOK (hlRenameDerivation old new d) = true
  | .mk f r, ok, fr => by
      simp only [hlDerivationOK, hlRenameDerivation] at ok ⊢
      exact hlRuleOK_rename' ho hn f r ok (fr f List.mem_cons_self) fun q hq => fr q (List.mem_cons_of_mem _ hq)
theorem hlRuleOK_rename' {old new : HlName} (ho : old ≠ "") (hn : new ≠ "") (f : HlFormula) : ∀ r : HlDRule, hlRuleOK' f r = true →
    new ∉ hlConstantsInFormula f → HlFreshIn new (hlRuleFormulas r) →
      hlRuleOK' (hlRenameFormula old new f) (hlRenameRule old new r) = true
  | .assume _, _, _, _ | .premise _, _, _, _ => rfl
  | .mp d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      simp only [hlRenameDerivation_formula, ok.2, hlRenameFormula]
  | .mt d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      have h2 := ok.2
      simp only [hlRenameDerivation_formula]
      split at h2 <;> simp_all [hlRenameFormula]
  | .dn d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fun q hq => fr q (by simpa [hlRuleFormulas] using hq), ?_⟩
      simp only [hlRenameDerivation_formula]
      rcases ok.2 with h | h <;> rw [h] <;> simp [hlRenameFormula]
  | .cp a p d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fun q hq => fr q (by simp [hlRuleFormulas, hq]),
        hlDischargeOK_rename old new ok.1.2⟩, ?_⟩
      simp only [hlRenameDerivation_formula, ok.2, hlRenameFormula]
  | .andI d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      simp only [hlRenameDerivation_formula]
      rcases ok.2 with h | h <;> rw [h] <;> simp [hlRenameFormula]
  | .andE d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fun q hq => fr q (by simpa [hlRuleFormulas] using hq), ?_⟩
      have h2 := ok.2
      simp only [hlRenameDerivation_formula]
      split at h2 <;> simp_all [hlRenameFormula]
      rcases h2 with h | h <;> simp [h]
  | .orI d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fun q hq => fr q (by simpa [hlRuleFormulas] using hq), ?_⟩
      have h2 := ok.2
      simp only [hlRenameDerivation_formula]
      split at h2 <;> simp_all [hlRenameFormula]
      rcases h2 with h | h <;> simp [h]
  | .orE d a p e b q h, ok, ff, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fh : HlFreshIn new (hlDerivationFormulas h) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, e1, e2, e3⟩ := ok
      refine ⟨⟨⟨⟨⟨hlDerivationOK_rename ho hn d o1 fd, hlDerivationOK_rename ho hn e o2 fe⟩, hlDerivationOK_rename ho hn h o3 fh⟩,
        hlDischargeOK_rename old new o4⟩, hlDischargeOK_rename old new o5⟩, ?_⟩
      simp only [hlRenameDerivation_formula, e1, e2, true_and]
      rcases e3 with e3 | e3 <;> rw [e3] <;> simp [hlRenameFormula]
  | .raa a p d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      refine ⟨⟨⟨hlDerivationOK_rename ho hn d ok.1.1.1 fun q hq => fr q (by simp [hlRuleFormulas, hq]),
        hlDischargeOK_rename old new ok.1.1.2⟩, by rw [ok.1.2]; rfl⟩, ?_⟩
      rw [hlRenameDerivation_formula]; exact hlContradiction_rename old new ok.2
  | .forallE d, ok, ff, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simpa [hlRuleFormulas] using hq)
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fd, ?_⟩
      rw [hlRenameDerivation_formula]
      exact hlForallElimStep_rename ok.2 ho (fd _ (hlDerivationFormula_in_formulas d)) ff
  | .forallI d, ok, ff, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simpa [hlRuleFormulas] using hq)
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fd, ?_⟩
      rw [hlRenameDerivation_formula, hlOpenFormulas_rename]
      exact hlForallIntroStep_rename ok.2 ho hn (fd _ (hlDerivationFormula_in_formulas d)) ff
        (hlOpenFormulas_fresh fd)
  | .existsI d, ok, ff, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simpa [hlRuleFormulas] using hq)
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fd, ?_⟩
      rw [hlRenameDerivation_formula]
      exact hlExistsIntroStep_rename ok.2 ho (fd _ (hlDerivationFormula_in_formulas d)) ff
  | .existsE d a p e, ok, ff, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fp : new ∉ hlConstantsInFormula p := fr p (by simp [hlRuleFormulas])
      obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, e1⟩, st⟩ := ok
      refine ⟨⟨⟨⟨hlDerivationOK_rename ho hn d o1 fd, hlDerivationOK_rename ho hn e o2 fe⟩,
        hlDischargeOK_rename old new o3⟩, by rw [hlRenameDerivation_formula, e1]⟩, ?_⟩
      rw [hlRenameDerivation_formula, hlOpenFormulas_drop_rename]
      exact hlExistsElimStep_rename st ho hn (fd _ (hlDerivationFormula_in_formulas d)) fp ff
        (hlOpenFormulas_drop_fresh a fe)
  | .eqI, ok, _, _ => by
      simp only [hlRuleOK', hlRenameRule] at ok ⊢
      split at ok <;> simp_all [hlRenameFormula, hlRenameName]
  | .eqE d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      have h2 := ok.2
      split at h2
      · rename_i a b heq
        simp only [hlRenameDerivation_formula, hlEqualityFormula_rename old new heq, hlRenameTerm_const]
        exact hlRenameFormula_equality_replacement h2
      · cases h2
  | .lem, ok, _, _ => hlExcludedMiddle_rename old new ok
  | .propTaut ds, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      refine ⟨hlListOK_rename ho hn ds ok.1 fr, ?_⟩
      rw [hlRenameList_roots]; exact hlPropositionalConsequence_rename old new ok.2
  | .iffI d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      have h2 := ok.2
      simp only [hlRenameDerivation_formula]
      split at h2 <;> simp_all [hlRenameFormula]
      rcases h2 with ⟨h1, h2, h3 | h3⟩ <;> simp [h1, h2, h3]
  | .iffE d e, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      have fd : HlFreshIn new (hlDerivationFormulas d) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      have fe : HlFreshIn new (hlDerivationFormulas e) := fun q hq => fr q (by simp [hlRuleFormulas, hq])
      refine ⟨⟨hlDerivationOK_rename ho hn d ok.1.1 fd, hlDerivationOK_rename ho hn e ok.1.2 fe⟩, ?_⟩
      have h2 := ok.2
      simp only [hlRenameDerivation_formula]
      split at h2 <;> simp_all [hlRenameFormula]
      rcases h2 with h | h <;> simp [h]
  | .qn d, ok, _, fr => by
      simp only [hlRuleOK', hlRenameRule, Bool.and_eq_true] at ok ⊢
      refine ⟨hlDerivationOK_rename ho hn d ok.1 fun q hq => fr q (by simpa [hlRuleFormulas] using hq), ?_⟩
      rw [hlRenameDerivation_formula]; exact hlRenameFormula_qn ok.2
theorem hlListOK_rename {old new : HlName} (ho : old ≠ "") (hn : new ≠ "") : ∀ ds : List HlDerivation, hlListOK ds = true →
    HlFreshIn new (hlListFormulas ds) → hlListOK (hlRenameList old new ds) = true
  | [], _, _ => rfl
  | d :: ds, ok, fr => by
      simp only [hlListOK, hlRenameList, Bool.and_eq_true] at ok ⊢
      exact ⟨hlDerivationOK_rename ho hn d ok.1 fun q hq => fr q (by simp [hlListFormulas, hq]),
        hlListOK_rename ho hn ds ok.2 fun q hq => fr q (by simp [hlListFormulas, hq])⟩
end

end LF
