/-
Port of LF_HLW_Renaming.thy: fresh-name renaming foundations for the exact HL calculus.
Isabelle's set equalities on constants become list equalities (`map`/`filter`), which are stronger.
-/
import LemmonFitch.HL.Unfold

namespace LF
open HlFormula HlTerm

/-! ## Names, terms, and formulas -/

def hlRenameName (old new c : HlName) : HlName := if c = old then new else c

theorem hlRenameName_injective_away {old new : HlName} {S : List HlName} (h : new ∉ S) :
    ∀ a ∈ S, ∀ b ∈ S, hlRenameName old new a = hlRenameName old new b → a = b := by
  intro a ha b hb e
  unfold hlRenameName at e
  by_cases h1 : a = old <;> by_cases h2 : b = old <;> simp only [h1, h2, ite_true, ite_false] at e
  · exact h1.trans h2.symm
  · subst e; exact absurd hb h
  · subst e; exact absurd ha h
  · exact e

theorem hlRenameName_inverse {old new c : HlName} (h : c ≠ new) :
    hlRenameName new old (hlRenameName old new c) = c := by
  unfold hlRenameName; by_cases e : c = old
  · subst e; simp
  · simp [e, h]

@[simp] theorem hlRenameTerm_const (old new c : HlName) :
    hlRenameTerm old new (const c) = const (hlRenameName old new c) := rfl

@[simp] theorem hlRenameTerm_variables (old new : HlName) (t : HlTerm) :
    hlVariablesInTerm (hlRenameTerm old new t) = hlVariablesInTerm t := by cases t <;> rfl

theorem hlRenameTerm_constants (old new : HlName) (t : HlTerm) :
    hlConstantsInTerm (hlRenameTerm old new t) = (hlConstantsInTerm t).map (hlRenameName old new) := by
  cases t <;> rfl

@[simp] theorem hlRenameTerm_is_var {old new x : HlName} {t : HlTerm} :
    hlRenameTerm old new t = var x ↔ t = var x := by
  cases t <;> simp [hlRenameTerm]

@[simp] theorem hlRenameFormula_variables (old new : HlName) (p : HlFormula) :
    hlVariablesInFormula (hlRenameFormula old new p) = hlVariablesInFormula p := by
  induction p <;> simp_all [hlRenameFormula, hlVariablesInFormula, List.flatMap_map]

@[simp] theorem hlRenameFormula_free_variables (old new : HlName) (p : HlFormula) :
    hlFreeVariables (hlRenameFormula old new p) = hlFreeVariables p := by
  induction p <;> simp_all [hlRenameFormula, hlFreeVariables, List.flatMap_map]

theorem hlRenameFormula_constants (old new : HlName) (p : HlFormula) :
    hlConstantsInFormula (hlRenameFormula old new p) =
      (hlConstantsInFormula p).map (hlRenameName old new) := by
  induction p <;> simp_all [hlRenameFormula, hlConstantsInFormula, List.flatMap_map, List.map_flatMap,
    hlRenameTerm_constants]

theorem hlRenameTerm_fresh_inverse {old new : HlName} {t : HlTerm} (h : new ∉ hlConstantsInTerm t) :
    hlRenameTerm new old (hlRenameTerm old new t) = t := by
  cases t with
  | var x => rfl
  | const c =>
      simp only [hlRenameTerm_const]
      rw [hlRenameName_inverse (by simpa [hlConstantsInTerm, eq_comm] using h)]

theorem hlRenameFormula_fresh_inverse {old new : HlName} {p : HlFormula} (h : new ∉ hlConstantsInFormula p) :
    hlRenameFormula new old (hlRenameFormula old new p) = p := by
  induction p with
  | pred P ts =>
      simp only [hlRenameFormula, List.map_map, pred.injEq, true_and]
      apply (List.map_congr_left fun t ht => _).trans (List.map_id _)
      intro t ht
      exact hlRenameTerm_fresh_inverse fun hc => h (by simp only [hlConstantsInFormula, List.mem_flatMap]; exact ⟨t, ht, hc⟩)
  | tv => rfl
  | neg p ih => simp only [hlRenameFormula, ih (by simpa [hlConstantsInFormula] using h)]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      simp only [hlConstantsInFormula, List.mem_append, not_or] at h
      simp only [hlRenameFormula, ihp h.1, ihq h.2]
  | all x p ih | ex x p ih => simp only [hlRenameFormula, ih (by simpa [hlConstantsInFormula] using h)]

theorem hlRenameFormula_fresh_injective {old new : HlName} {p q : HlFormula}
    (hp : new ∉ hlConstantsInFormula p) (hq : new ∉ hlConstantsInFormula q) :
    hlRenameFormula old new p = hlRenameFormula old new q ↔ p = q :=
  ⟨fun e => by rw [← hlRenameFormula_fresh_inverse hp, e, hlRenameFormula_fresh_inverse hq], fun e => e ▸ rfl⟩

theorem hlRenameTerm_absent {old new : HlName} {t : HlTerm} (h : old ∉ hlConstantsInTerm t) :
    hlRenameTerm old new t = t := by
  cases t with
  | var => rfl
  | const c => simp only [hlRenameTerm_const, hlRenameName]; simp_all [hlConstantsInTerm, eq_comm]

theorem hlRenameFormula_absent {old new : HlName} {p : HlFormula} (h : old ∉ hlConstantsInFormula p) :
    hlRenameFormula old new p = p := by
  induction p with
  | pred P ts =>
      simp only [hlRenameFormula, pred.injEq, true_and]
      apply (List.map_congr_left fun t ht => _).trans (List.map_id _)
      intro t ht
      exact hlRenameTerm_absent fun hc => h (by simp only [hlConstantsInFormula, List.mem_flatMap]; exact ⟨t, ht, hc⟩)
  | tv => rfl
  | neg p ih => simp only [hlRenameFormula, ih (by simpa [hlConstantsInFormula] using h)]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      simp only [hlConstantsInFormula, List.mem_append, not_or] at h
      simp only [hlRenameFormula, ihp h.1, ihq h.2]
  | all x p ih | ex x p ih => simp only [hlRenameFormula, ih (by simpa [hlConstantsInFormula] using h)]

theorem hlRenameFormula_old_absent {old new : HlName} {p : HlFormula} (h : new ∉ hlConstantsInFormula p) :
    old ∉ hlConstantsInFormula (hlRenameFormula old new p) := by
  rw [hlRenameFormula_constants]
  intro hm
  obtain ⟨c, hc, e⟩ := List.mem_map.1 hm
  unfold hlRenameName at e
  split at e
  · rename_i hco; exact h (by rw [e, ← hco]; exact hc)
  · exact ‹¬ c = old› e

/-! ## Free substitution and quantifier prefixes -/

theorem hlRenameTerm_substitute (old new x : HlName) (t u : HlTerm) :
    hlRenameTerm old new (hlSubstituteTerm x t u) =
      hlSubstituteTerm x (hlRenameTerm old new t) (hlRenameTerm old new u) := by
  cases u with
  | var y => by_cases h : x = y <;> simp [hlSubstituteTerm, hlRenameTerm, h]
  | const => rfl

theorem hlRenameFormula_substitute (old new x : HlName) (t : HlTerm) (p : HlFormula) :
    hlRenameFormula old new (hlSubstituteFree x t p) =
      hlSubstituteFree x (hlRenameTerm old new t) (hlRenameFormula old new p) := by
  induction p with
  | pred P ts => simp [hlRenameFormula, hlSubstituteFree, hlRenameTerm_substitute]
  | tv => rfl
  | neg p ih => simp only [hlRenameFormula, hlSubstituteFree, ih]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      simp only [hlRenameFormula, hlSubstituteFree, ihp, ihq]
  | all y p ih | ex y p ih =>
      simp only [hlRenameFormula, hlSubstituteFree]; split <;> simp [hlRenameFormula, ih]

theorem hlSubstituteTerm_constants_subset (x : HlName) (t u : HlTerm) :
    ∀ c ∈ hlConstantsInTerm (hlSubstituteTerm x t u), c ∈ hlConstantsInTerm u ∨ c ∈ hlConstantsInTerm t := by
  cases u with
  | var y => simp only [hlSubstituteTerm]; split <;> simp [hlConstantsInTerm]
  | const => intro c hc; exact .inl (by simpa [hlSubstituteTerm] using hc)

theorem hlSubstituteFree_constants_subset (x : HlName) (t : HlTerm) (p : HlFormula) :
    ∀ c ∈ hlConstantsInFormula (hlSubstituteFree x t p),
      c ∈ hlConstantsInFormula p ∨ c ∈ hlConstantsInTerm t := by
  induction p with
  | pred P ts =>
      simp only [hlSubstituteFree, hlConstantsInFormula, List.flatMap_map, List.mem_flatMap]
      rintro c ⟨u, hu, hc⟩
      rcases hlSubstituteTerm_constants_subset x t u c hc with h | h
      · exact .inl ⟨u, hu, h⟩
      · exact .inr h
  | tv => simp [hlSubstituteFree, hlConstantsInFormula]
  | neg p ih => exact ih
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      intro c hc
      simp only [hlSubstituteFree, hlConstantsInFormula, List.mem_append] at hc ⊢
      rcases hc with h | h
      · exact (ihp c h).imp_left .inl
      · exact (ihq c h).imp_left .inr
  | all y p ih | ex y p ih =>
      intro c hc
      simp only [hlSubstituteFree, hlConstantsInFormula] at hc ⊢
      split at hc
      · exact .inl hc
      · exact ih c hc

theorem hlRenameFormula_free_for_under (old new x : HlName) (t : HlTerm) (p : HlFormula) :
    ∀ B, hlFreeForUnder B x (hlRenameTerm old new t) (hlRenameFormula old new p) = hlFreeForUnder B x t p := by
  induction p with
  | pred P ts =>
      intro B
      simp only [hlRenameFormula, hlFreeForUnder, List.all_map, hlRenameTerm_variables]
      congr 1; funext u; cases u <;> rfl
  | tv => intro; rfl
  | neg p ih => intro B; exact ih B
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      intro B; simp only [hlRenameFormula, hlFreeForUnder, ihp, ihq]
  | all y p ih | ex y p ih => intro B; exact ih _

@[simp] theorem hlRenameFormula_free_for (old new x : HlName) (t : HlTerm) (p : HlFormula) :
    hlFreeFor x (hlRenameTerm old new t) (hlRenameFormula old new p) = hlFreeFor x t p :=
  hlRenameFormula_free_for_under old new x t p []

theorem hlRenameFormula_collect_foralls (old new : HlName) (p : HlFormula) :
    hlCollectForalls (hlRenameFormula old new p) =
      ((hlCollectForalls p).1, hlRenameFormula old new (hlCollectForalls p).2) := by
  induction p <;> simp_all [hlRenameFormula, hlCollectForalls]

theorem hlRenameFormula_collect_exists (old new : HlName) (p : HlFormula) :
    hlCollectExists (hlRenameFormula old new p) =
      ((hlCollectExists p).1, hlRenameFormula old new (hlCollectExists p).2) := by
  induction p <;> simp_all [hlRenameFormula, hlCollectExists]

theorem hlRenameFormula_prefix_foralls (old new : HlName) (xs : List HlName) (p : HlFormula) :
    hlRenameFormula old new (hlPrefixForalls xs p) = hlPrefixForalls xs (hlRenameFormula old new p) := by
  induction xs <;> simp_all [hlPrefixForalls, hlRenameFormula]

theorem hlRenameFormula_prefix_exists (old new : HlName) (xs : List HlName) (p : HlFormula) :
    hlRenameFormula old new (hlPrefixExists xs p) = hlPrefixExists xs (hlRenameFormula old new p) := by
  induction xs <;> simp_all [hlPrefixExists, hlRenameFormula]

theorem hlRenameFormula_qn_forms (old new : HlName) (p : HlFormula) :
    hlQuantifierNegationForms (hlRenameFormula old new p) =
      (hlQuantifierNegationForms p).map (hlRenameFormula old new) := by
  induction p using hlQuantifierNegationForms.induct with
  | case1 x p ih | case2 x p ih =>
      simp only [hlRenameFormula] at ih ⊢
      rw [hlQuantifierNegationForms, hlQuantifierNegationForms, ih]
      simp [hlRenameFormula, Function.comp_def]
  | case3 x p ih | case4 x p ih =>
      simp only [hlRenameFormula]
      rw [hlQuantifierNegationForms, hlQuantifierNegationForms, ih]
      simp [hlRenameFormula, Function.comp_def]
  | case5 p h1 h2 h3 h4 =>
      rw [hlQuantifierNegationForms.eq_5 p h1 h2 h3 h4, hlQuantifierNegationForms.eq_5]
      · rfl
      all_goals
        intro x q e
        cases p <;> simp only [hlRenameFormula, reduceCtorEq, neg.injEq] at e
        all_goals first
          | exact h3 _ _ rfl
          | exact h4 _ _ rfl
          | (rename_i r; cases r <;> simp only [hlRenameFormula, reduceCtorEq] at e
             first | exact h1 _ _ rfl | exact h2 _ _ rfl)

theorem hlRenameFormula_qn_member {old new : HlName} {p q : HlFormula}
    (h : q ∈ hlQuantifierNegationForms p) :
    hlRenameFormula old new q ∈ hlQuantifierNegationForms (hlRenameFormula old new p) := by
  rw [hlRenameFormula_qn_forms]; exact List.mem_map_of_mem h

theorem hlRenameFormula_qn_reachable {old new : HlName} {p q : HlFormula}
    (h : hlQuantifierNegationReachable p q = true) :
    hlQuantifierNegationReachable (hlRenameFormula old new p) (hlRenameFormula old new q) = true := by
  unfold hlQuantifierNegationReachable at h ⊢
  split at h
  · rename_i r
    simp only [hlRenameFormula, List.contains_iff_mem] at h ⊢
    exact hlRenameFormula_qn_member (p := neg r) h
  · cases h

theorem hlRenameFormula_qn {old new : HlName} {p q : HlFormula}
    (h : hlQuantifierNegationEquivalent p q = true) :
    hlQuantifierNegationEquivalent (hlRenameFormula old new p) (hlRenameFormula old new q) = true := by
  simp only [hlQuantifierNegationEquivalent, Bool.or_eq_true] at h ⊢
  exact h.imp hlRenameFormula_qn_reachable hlRenameFormula_qn_reachable

/-! ## Abstraction and equality replacement -/

theorem hlRenameTerm_abstract {old new c x : HlName} {t : HlTerm} (ht : new ∉ hlConstantsInTerm t)
    (hc : c ≠ new) :
    hlReplaceConstantInTerm (hlRenameName old new c) x (hlRenameTerm old new t) =
      hlRenameTerm old new (hlReplaceConstantInTerm c x t) := by
  cases t with
  | var => rfl
  | const d =>
      simp only [hlConstantsInTerm, List.mem_singleton] at ht
      simp only [hlRenameTerm_const, hlReplaceConstantInTerm, hlRenameName]
      by_cases e1 : c = old <;> by_cases e2 : d = old <;> by_cases e3 : c = d <;>
        simp_all [hlRenameTerm, Ne.symm ht, Ne.symm hc]

theorem hlRenameFormula_abstract {old new c x : HlName} {p : HlFormula} (hp : new ∉ hlConstantsInFormula p)
    (hc : c ≠ new) :
    hlAbstractConstantFree (hlRenameName old new c) x (hlRenameFormula old new p) =
      (hlAbstractConstantFree c x p).map (hlRenameFormula old new) := by
  induction p with
  | pred P ts =>
      simp only [hlRenameFormula, hlAbstractConstantFree, Option.map_some, List.map_map, Option.some.injEq,
        pred.injEq, true_and]
      apply List.map_congr_left
      intro t ht
      have ht' : new ∉ hlConstantsInTerm t := fun h => hp (by
        simp only [hlConstantsInFormula, List.mem_flatMap]; exact ⟨t, ht, h⟩)
      exact hlRenameTerm_abstract ht' hc
  | tv => rfl
  | neg p ih =>
      simp only [hlRenameFormula, hlAbstractConstantFree, ih (by simpa [hlConstantsInFormula] using hp),
        Option.map_map]; rfl
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      simp only [hlConstantsInFormula, List.mem_append, not_or] at hp
      simp only [hlRenameFormula, hlAbstractConstantFree, ihp hp.1, ihq hp.2]
      cases hlAbstractConstantFree c x p <;> cases hlAbstractConstantFree c x q <;> rfl
  | all y p ih | ex y p ih =>
      simp only [hlRenameFormula, hlAbstractConstantFree, ih (by simpa [hlConstantsInFormula] using hp)]
      split
      · rfl
      · simp only [Option.map_map]; rfl

theorem hlReplaceConstantInTerm_constants (c x : HlName) (t : HlTerm) :
    hlConstantsInTerm (hlReplaceConstantInTerm c x t) = (hlConstantsInTerm t).filter (· ≠ c) := by
  cases t with
  | var => rfl
  | const d => by_cases e : c = d <;> simp [hlReplaceConstantInTerm, hlConstantsInTerm, e, eq_comm]

theorem hlAbstractConstantFree_constants {c x : HlName} :
    ∀ {p q : HlFormula}, hlAbstractConstantFree c x p = some q →
      hlConstantsInFormula q = (hlConstantsInFormula p).filter (· ≠ c)
  | pred P ts, q, h => by
      simp only [hlAbstractConstantFree, Option.some.injEq] at h; subst h
      simp only [hlConstantsInFormula, List.flatMap_map, hlReplaceConstantInTerm_constants, List.filter_flatMap]
  | tv b, q, h => by simp only [hlAbstractConstantFree, Option.some.injEq] at h; subst h; rfl
  | neg p, q, h => by
      simp only [hlAbstractConstantFree, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h; simp only [hlConstantsInFormula]; exact hlAbstractConstantFree_constants hu
  | conj p r, q, h | disj p r, q, h | impl p r, q, h | iff p r, q, h => by
      simp only [hlAbstractConstantFree] at h
      split at h
      · rename_i u v hu hv
        simp only [Option.some.injEq] at h; subst h
        simp only [hlConstantsInFormula, List.filter_append, hlAbstractConstantFree_constants hu,
          hlAbstractConstantFree_constants hv]
      · cases h
  | all y p, q, h | ex y p, q, h => by
      simp only [hlAbstractConstantFree] at h
      split at h; · cases h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h; simp only [hlConstantsInFormula]; exact hlAbstractConstantFree_constants hu

theorem hlRenameFormula_abstract_many {old new : HlName} :
    ∀ {pairs : List (HlName × HlName)} {p : HlFormula}, new ∉ hlConstantsInFormula p →
      (∀ xc ∈ pairs, xc.2 ≠ new) →
      hlAbstractMany (pairs.map fun xc => (xc.1, hlRenameName old new xc.2)) (hlRenameFormula old new p) =
        (hlAbstractMany pairs p).map (hlRenameFormula old new)
  | [], _, _, _ => rfl
  | (x, c) :: pairs, p, hp, hpairs => by
      have cn : c ≠ new := hpairs (x, c) List.mem_cons_self
      simp only [List.map_cons, hlAbstractMany, hlRenameFormula_abstract hp cn]
      cases hq : hlAbstractConstantFree c x p with
      | none => rfl
      | some q =>
          simp only [Option.map_some]
          have fresh : new ∉ hlConstantsInFormula q := by
            rw [hlAbstractConstantFree_constants hq]; exact fun h => hp (List.mem_filter.1 h).1
          exact hlRenameFormula_abstract_many fresh fun xc h => hpairs xc (List.mem_cons_of_mem _ h)

theorem hlRenameTerm_equality_replacement {old new a b : HlName} {t u : HlTerm}
    (h : hlTermEqualUpToConstantReplacement a b t u = true) :
    hlTermEqualUpToConstantReplacement (hlRenameName old new a) (hlRenameName old new b)
      (hlRenameTerm old new t) (hlRenameTerm old new u) = true := by
  cases t <;> cases u <;> simp only [hlTermEqualUpToConstantReplacement, Bool.false_eq_true, hlRenameTerm_const,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  · simp only [hlRenameTerm, hlTermEqualUpToConstantReplacement, beq_iff_eq]; exact h
  · rcases h with ⟨rfl, rfl⟩ | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr rfl

theorem hlRenameTerms_equality_replacement {old new a b : HlName} :
    ∀ {ts us : List HlTerm}, hlTermsEqualUpTo a b ts us = true →
      hlTermsEqualUpTo (hlRenameName old new a) (hlRenameName old new b)
        (ts.map (hlRenameTerm old new)) (us.map (hlRenameTerm old new)) = true
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [hlTermsEqualUpTo, Bool.and_eq_true, List.map_cons] at h ⊢
      exact ⟨hlRenameTerm_equality_replacement h.1, hlRenameTerms_equality_replacement h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [hlTermsEqualUpTo] at h

theorem hlRenameFormula_equality_replacement {old new a b : HlName} :
    ∀ {p q : HlFormula}, hlEqualUpToConstantReplacement a b p q = true →
      hlEqualUpToConstantReplacement (hlRenameName old new a) (hlRenameName old new b)
        (hlRenameFormula old new p) (hlRenameFormula old new q) = true
  | pred P ts, pred Q us, h => by
      simp only [hlEqualUpToConstantReplacement, Bool.and_eq_true, hlRenameFormula] at h ⊢
      exact ⟨h.1, hlRenameTerms_equality_replacement h.2⟩
  | tv _, tv _, h => h
  | neg p, neg q, h => hlRenameFormula_equality_replacement (p := p) (q := q) h
  | conj p r, conj q s, h | disj p r, disj q s, h | impl p r, impl q s, h | iff p r, iff q s, h => by
      simp only [hlEqualUpToConstantReplacement, Bool.and_eq_true, hlRenameFormula] at h ⊢
      exact ⟨hlRenameFormula_equality_replacement h.1, hlRenameFormula_equality_replacement h.2⟩
  | all x p, all y q, h | ex x p, ex y q, h => by
      simp only [hlEqualUpToConstantReplacement, Bool.and_eq_true, hlRenameFormula] at h ⊢
      exact ⟨h.1, hlRenameFormula_equality_replacement h.2⟩
  | pred .., tv _, h | pred .., neg _, h | pred .., conj .., h | pred .., disj .., h | pred .., impl .., h
  | pred .., iff .., h | pred .., all .., h | pred .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | tv _, pred .., h | tv _, neg _, h | tv _, conj .., h | tv _, disj .., h | tv _, impl .., h
  | tv _, iff .., h | tv _, all .., h | tv _, ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | neg _, pred .., h | neg _, tv _, h | neg _, conj .., h | neg _, disj .., h | neg _, impl .., h
  | neg _, iff .., h | neg _, all .., h | neg _, ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | conj .., pred .., h | conj .., tv _, h | conj .., neg _, h | conj .., disj .., h | conj .., impl .., h
  | conj .., iff .., h | conj .., all .., h | conj .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | disj .., pred .., h | disj .., tv _, h | disj .., neg _, h | disj .., conj .., h | disj .., impl .., h
  | disj .., iff .., h | disj .., all .., h | disj .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | impl .., pred .., h | impl .., tv _, h | impl .., neg _, h | impl .., conj .., h | impl .., disj .., h
  | impl .., iff .., h | impl .., all .., h | impl .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | iff .., pred .., h | iff .., tv _, h | iff .., neg _, h | iff .., conj .., h | iff .., disj .., h
  | iff .., impl .., h | iff .., all .., h | iff .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | all .., pred .., h | all .., tv _, h | all .., neg _, h | all .., conj .., h | all .., disj .., h
  | all .., impl .., h | all .., iff .., h | all .., ex .., h => by simp [hlEqualUpToConstantReplacement] at h
  | ex .., pred .., h | ex .., tv _, h | ex .., neg _, h | ex .., conj .., h | ex .., disj .., h
  | ex .., impl .., h | ex .., iff .., h | ex .., all .., h => by simp [hlEqualUpToConstantReplacement] at h

/-! ## Witness search without an order assumption -/

theorem mem_hlInsortName {z x : HlName} : ∀ {l : List HlName}, z ∈ hlInsortName x l ↔ z = x ∨ z ∈ l
  | [] => by simp [hlInsortName]
  | y :: ys => by
      unfold hlInsortName
      split
      · simp
      · simp only [List.mem_cons, mem_hlInsortName]; constructor <;> (intro h; rcases h with h | h | h <;> simp [h])

@[simp] theorem mem_sortedSet {z : HlName} {l : List HlName} : z ∈ sortedSet l ↔ z ∈ l := by
  unfold sortedSet
  rw [List.mem_eraseDups]
  induction l with
  | nil => simp
  | cons x xs ih => simp [mem_hlInsortName, ih]

theorem hlWitnessLists_constants :
    ∀ {xs : List HlName} {p q : HlFormula} {cs : List HlName}, cs ∈ hlWitnessLists xs p q →
      ∀ c ∈ cs, c = "" ∨ c ∈ hlConstantsInFormula q
  | [], p, q, cs, h => by
      simp only [hlWitnessLists] at h; split at h
      · simp at h; subst h; simp
      · simp at h
  | x :: xs, p, q, cs, h => by
      simp only [hlWitnessLists] at h
      split at h
      · obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 h
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact .inl rfl
        · exact hlWitnessLists_constants hds c hc
      · obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 hm
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr (mem_sortedSet.1 ha)
        · exact hlWitnessLists_constants hds c hc

theorem hlWitnessLists_rename {old new : HlName} (marker : old ≠ "") :
    ∀ {xs : List HlName} {p q : HlFormula} {cs : List HlName},
      new ∉ hlConstantsInFormula p → new ∉ hlConstantsInFormula q → cs ∈ hlWitnessLists xs p q →
      cs.map (hlRenameName old new) ∈
        hlWitnessLists xs (hlRenameFormula old new p) (hlRenameFormula old new q)
  | [], p, q, cs, fp, fq, h => by
      simp only [hlWitnessLists] at h ⊢; split at h
      · rename_i e; subst e; simp at h; subst h; simp
      · simp at h
  | x :: xs, p, q, cs, fp, fq, h => by
      simp only [hlWitnessLists, hlRenameFormula_free_variables] at h ⊢
      split at h
      · rename_i hx
        rw [if_pos hx]
        obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 h
        refine List.mem_map.2 ⟨_, hlWitnessLists_rename marker fp fq hds, ?_⟩
        simp [hlRenameName, Ne.symm marker]
      · rename_i hx
        rw [if_neg hx]
        obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 hm
        have fsub : new ∉ hlConstantsInFormula (hlSubstituteFree x (const a) p) := by
          intro hn
          rcases hlSubstituteFree_constants_subset x (const a) p new hn with h1 | h1
          · exact fp h1
          · simp only [hlConstantsInTerm, List.mem_singleton] at h1; subst h1; exact fq (mem_sortedSet.1 ha)
        have ih := hlWitnessLists_rename marker fsub fq hds
        rw [hlRenameFormula_substitute, hlRenameTerm_const] at ih
        refine List.mem_flatMap.2 ⟨hlRenameName old new a, ?_, List.mem_map.2 ⟨_, ih, rfl⟩⟩
        rw [mem_sortedSet, hlRenameFormula_constants]
        exact List.mem_map_of_mem (mem_sortedSet.1 ha)

/-! ## Tree shape is unchanged -/

@[simp] theorem hlRenameDerivation_formula (old new : HlName) (d : HlDerivation) :
    (hlRenameDerivation old new d).formula = hlRenameFormula old new d.formula := by
  cases d; rfl

mutual
theorem hlRenameDerivation_size (old new : HlName) : ∀ d : HlDerivation,
    hlDerivationSize (hlRenameDerivation old new d) = hlDerivationSize d
  | .mk _ r => by simp only [hlRenameDerivation, hlDerivationSize, hlRenameRule_size old new r]
theorem hlRenameRule_size (old new : HlName) : ∀ r : HlDRule,
    hlRuleSize (hlRenameRule old new r) = hlRuleSize r
  | .assume _ | .premise _ | .eqI | .lem => rfl
  | .mp d1 d2 | .mt d1 d2 | .andI d1 d2 | .eqE d1 d2 | .iffI d1 d2 | .iffE d1 d2 => by
      simp only [hlRenameRule, hlRuleSize, hlRenameDerivation_size old new d1, hlRenameDerivation_size old new d2]
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => by
      simp only [hlRenameRule, hlRuleSize, hlRenameDerivation_size old new d]
  | .cp _ _ d | .raa _ _ d => by simp only [hlRenameRule, hlRuleSize, hlRenameDerivation_size old new d]
  | .orE d0 _ _ d1 _ _ d2 => by
      simp only [hlRenameRule, hlRuleSize, hlRenameDerivation_size old new d0,
        hlRenameDerivation_size old new d1, hlRenameDerivation_size old new d2]
  | .existsE d0 _ _ d => by
      simp only [hlRenameRule, hlRuleSize, hlRenameDerivation_size old new d0, hlRenameDerivation_size old new d]
  | .propTaut ds => by simp only [hlRenameRule, hlRuleSize, hlRenameList_size old new ds]
theorem hlRenameList_size (old new : HlName) : ∀ ds : List HlDerivation,
    hlListSize (hlRenameList old new ds) = hlListSize ds
  | [] => rfl
  | d :: ds => by
      simp only [hlRenameList, hlListSize, hlRenameDerivation_size old new d, hlRenameList_size old new ds]
end

mutual
theorem hlRenameDerivation_formulas (old new : HlName) : ∀ d : HlDerivation,
    hlDerivationFormulas (hlRenameDerivation old new d) = (hlDerivationFormulas d).map (hlRenameFormula old new)
  | .mk _ r => by simp only [hlRenameDerivation, hlDerivationFormulas, hlRenameRule_formulas old new r, List.map_cons]
theorem hlRenameRule_formulas (old new : HlName) : ∀ r : HlDRule,
    hlRuleFormulas (hlRenameRule old new r) = (hlRuleFormulas r).map (hlRenameFormula old new)
  | .assume _ | .premise _ | .eqI | .lem => rfl
  | .mp d1 d2 | .mt d1 d2 | .andI d1 d2 | .eqE d1 d2 | .iffI d1 d2 | .iffE d1 d2 => by
      simp only [hlRenameRule, hlRuleFormulas, hlRenameDerivation_formulas old new d1,
        hlRenameDerivation_formulas old new d2, List.map_append]
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => by
      simp only [hlRenameRule, hlRuleFormulas, hlRenameDerivation_formulas old new d]
  | .cp _ _ d | .raa _ _ d => by
      simp only [hlRenameRule, hlRuleFormulas, hlRenameDerivation_formulas old new d, List.map_cons]
  | .orE d0 _ _ d1 _ _ d2 => by
      simp only [hlRenameRule, hlRuleFormulas, hlRenameDerivation_formulas old new d0,
        hlRenameDerivation_formulas old new d1, hlRenameDerivation_formulas old new d2, List.map_append,
        List.map_cons]
  | .existsE d0 _ _ d => by
      simp only [hlRenameRule, hlRuleFormulas, hlRenameDerivation_formulas old new d0,
        hlRenameDerivation_formulas old new d, List.map_append, List.map_cons]
  | .propTaut ds => by simp only [hlRenameRule, hlRuleFormulas, hlRenameList_formulas old new ds]
theorem hlRenameList_formulas (old new : HlName) : ∀ ds : List HlDerivation,
    hlListFormulas (hlRenameList old new ds) = (hlListFormulas ds).map (hlRenameFormula old new)
  | [] => rfl
  | d :: ds => by
      simp only [hlRenameList, hlListFormulas, hlRenameDerivation_formulas old new d,
        hlRenameList_formulas old new ds, List.map_append]
end

theorem hlRepairDerivation_size (base : Nat) :
    ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
      hlDerivationSize (hlRepairDerivation base count bad d).2.2 = hlDerivationSize d
  | _, [], _ => rfl
  | count, old :: olds, d => by
      simp only [hlRepairDerivation]
      rw [hlRepairDerivation_size base (count + 1) olds, hlRenameDerivation_size]

theorem hlRenameDerivation_constants (old new : HlName) (d : HlDerivation) :
    hlDerivationConstants (hlRenameDerivation old new d) =
      (hlDerivationConstants d).map (hlRenameName old new) := by
  simp only [hlDerivationConstants, hlRenameDerivation_formulas, List.flatMap_map, hlRenameFormula_constants,
    List.map_flatMap]

end LF
