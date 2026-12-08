/-
Port of LF_HLW_Semantics.thy: standard semantics for the Haskell-shaped formula
language.  ModelSemantics.hs treats every predicate name uniformly; the equality
rules are sound only in models where "=" denotes identity.
An interpretation's domain is a predicate on the carrier.
-/
import LemmonFitch.HL.Scope

namespace LF
open HlFormula HlTerm HlLine

/-! ## Interpretations -/

structure HlInterp (α : Type) where
  domain : α → Prop
  const : HlName → α
  pred : HlName → List α → Prop

/-- Isabelle's `f(x := v)` on name-indexed functions. -/
def hupd {β : Type} (f : HlName → β) (x : HlName) (v : β) : HlName → β :=
  fun y => if y = x then v else f y

variable {α : Type}

def hlDenoteTerm (M : HlInterp α) (asg : HlName → α) : HlTerm → α
  | var x => asg x
  | const a => M.const a

def hlSatisfies (M : HlInterp α) : (HlName → α) → HlFormula → Prop
  | asg, pred P ts => M.pred P (ts.map (hlDenoteTerm M asg))
  | _, tv b => b = true
  | asg, neg p => ¬ hlSatisfies M asg p
  | asg, conj p q => hlSatisfies M asg p ∧ hlSatisfies M asg q
  | asg, disj p q => hlSatisfies M asg p ∨ hlSatisfies M asg q
  | asg, impl p q => hlSatisfies M asg p → hlSatisfies M asg q
  | asg, iff p q => (hlSatisfies M asg p ↔ hlSatisfies M asg q)
  | asg, all x p => ∀ d, M.domain d → hlSatisfies M (hupd asg x d) p
  | asg, ex x p => ∃ d, M.domain d ∧ hlSatisfies M (hupd asg x d) p

def hlStandardEquality (M : HlInterp α) : Prop := ∀ x y, M.pred "=" [x, y] ↔ x = y

def hlStandardInterpretation (M : HlInterp α) : Prop :=
  (∃ d, M.domain d) ∧ (∀ a, M.domain (M.const a)) ∧ hlStandardEquality M

def hlModelEntails (M : HlInterp α) (premises : List HlFormula) (conclusion : HlFormula) : Prop :=
  ∀ asg, (∀ p ∈ premises, hlSatisfies M asg p) → hlSatisfies M asg conclusion

/-! ## Finite evaluator corresponding to ModelSemantics.hs

Interpretation errors are `none`. -/

structure HlFiniteModel (α : Type) where
  domain : List α
  constants : List (HlName × α)
  predicates : List ((HlName × Nat) × List (List α))

def hlSequenceOptions {β : Type} : List (Option β) → Option (List β)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (hlSequenceOptions xs).map (x :: ·)

def hlFiniteEvalTerm (M : HlFiniteModel α) (asg : List (HlName × α)) : HlTerm → Option α
  | var x => asg.lookup x
  | const a => M.constants.lookup a

def hlOptionAll {β : Type} (f : β → Option Bool) : List β → Option Bool
  | [] => some true
  | x :: xs => match f x with
      | none => none
      | some false => some false
      | some true => hlOptionAll f xs

def hlOptionAny {β : Type} (f : β → Option Bool) : List β → Option Bool
  | [] => some false
  | x :: xs => match f x with
      | none => none
      | some true => some true
      | some false => hlOptionAny f xs

def hlFiniteEval [DecidableEq α] (M : HlFiniteModel α) : List (HlName × α) → HlFormula → Option Bool
  | _, tv b => some b
  | asg, pred P ts =>
      match hlSequenceOptions (ts.map (hlFiniteEvalTerm M asg)) with
      | none => none
      | some values => match M.predicates.lookup (P, ts.length) with
          | none => none
          | some relation => some (decide (values ∈ relation))
  | asg, neg p => (hlFiniteEval M asg p).map (!·)
  | asg, conj p q => match hlFiniteEval M asg p, hlFiniteEval M asg q with
      | some a, some b => some (a && b) | _, _ => none
  | asg, disj p q => match hlFiniteEval M asg p, hlFiniteEval M asg q with
      | some a, some b => some (a || b) | _, _ => none
  | asg, impl p q => match hlFiniteEval M asg p, hlFiniteEval M asg q with
      | some a, some b => some (!a || b) | _, _ => none
  | asg, iff p q => match hlFiniteEval M asg p, hlFiniteEval M asg q with
      | some a, some b => some (a == b) | _, _ => none
  | asg, all x p => if M.domain = [] then none
      else hlOptionAll (fun d => hlFiniteEval M ((x, d) :: asg) p) M.domain
  | asg, ex x p => if M.domain = [] then none
      else hlOptionAny (fun d => hlFiniteEval M ((x, d) :: asg) p) M.domain

def hlFiniteEvalClosed [DecidableEq α] (M : HlFiniteModel α) (p : HlFormula) : Option Bool :=
  if hlFreeVariables p = [] then hlFiniteEval M [] p else none

def hlFiniteStandardEquality [DecidableEq α] (M : HlFiniteModel α) : Bool :=
  match M.predicates.lookup ("=", 2) with
  | none => false
  | some relation =>
      let diagonal := M.domain.map fun x => [x, x]
      relation.all (· ∈ diagonal) && diagonal.all (· ∈ relation)

def hl_finite_boolean_model : HlFiniteModel HlName :=
  ⟨["d"], [], [(("P", 0), [[]]), (("Q", 0), [])]⟩

theorem hl_finite_evaluator_handles_biconditional :
    hlFiniteEvalClosed hl_finite_boolean_model (iff hlP hlQ) = some false := by decide +kernel

theorem hl_finite_evaluator_reports_empty_quantifier_domain :
    hlFiniteEval (⟨[], [], []⟩ : HlFiniteModel HlName) [] (all hlx (hlPredF (var hlx))) = none := by
  decide +kernel

/-! ## Substitution -/

theorem hupd_hupd_same {β : Type} (f : HlName → β) (x : HlName) (a b : β) :
    hupd (hupd f x a) x b = hupd f x b := by
  funext y; simp only [hupd]; split <;> rfl

theorem hupd_comm {β : Type} (f : HlName → β) {x y : HlName} (h : x ≠ y) (a b : β) :
    hupd (hupd f x a) y b = hupd (hupd f y b) x a := by
  funext z; simp only [hupd]; split <;> split <;> simp_all

theorem hupd_self {β : Type} (f : HlName → β) (x : HlName) : hupd f x (f x) = f := by
  funext y; simp only [hupd]; split <;> simp_all

theorem hlDenote_substitute_constant (M : HlInterp α) (asg : HlName → α) (x a : HlName) (t : HlTerm) :
    hlDenoteTerm M asg (hlSubstituteTerm x (const a) t) = hlDenoteTerm M (hupd asg x (M.const a)) t := by
  cases t with
  | const b => rfl
  | var y =>
      simp only [hlSubstituteTerm]; split
      · rename_i h; subst h; simp [hlDenoteTerm, hupd]
      · rename_i h
        have h' : ¬ y = x := fun e => h e.symm
        simp [hlDenoteTerm, hupd, h']

theorem hlSatisfies_substitute_constant (M : HlInterp α) (x a : HlName) :
    ∀ (p : HlFormula) (asg : HlName → α),
      hlSatisfies M asg (hlSubstituteFree x (const a) p) ↔ hlSatisfies M (hupd asg x (M.const a)) p
  | pred P ts, asg => by
      simp only [hlSubstituteFree, hlSatisfies, List.map_map]
      rw [show (hlDenoteTerm M asg ∘ hlSubstituteTerm x (const a)) = hlDenoteTerm M (hupd asg x (M.const a))
        from funext (hlDenote_substitute_constant M asg x a)]
  | tv b, _ => Iff.rfl
  | neg p, asg => by simp only [hlSubstituteFree, hlSatisfies, hlSatisfies_substitute_constant M x a p asg]
  | conj p q, asg | disj p q, asg | impl p q, asg | iff p q, asg => by
      simp only [hlSubstituteFree, hlSatisfies, hlSatisfies_substitute_constant M x a p asg,
        hlSatisfies_substitute_constant M x a q asg]
  | all y p, asg => by
      simp only [hlSubstituteFree, hlSatisfies]
      split
      · rename_i h; subst h; simp only [hupd_hupd_same]
      · rename_i h
        refine forall_congr' fun d => imp_congr_right fun _ => ?_
        rw [hlSatisfies_substitute_constant M x a p, hupd_comm asg h]
  | ex y p, asg => by
      simp only [hlSubstituteFree, hlSatisfies]
      split
      · rename_i h; subst h; simp only [hupd_hupd_same]
      · rename_i h
        refine exists_congr fun d => and_congr_right fun _ => ?_
        rw [hlSatisfies_substitute_constant M x a p, hupd_comm asg h]

theorem hlSubstituteTerm_not_variable {x : HlName} {t u : HlTerm} (h : x ∉ hlVariablesInTerm u) :
    hlSubstituteTerm x t u = u := by
  cases u with
  | const _ => rfl
  | var y =>
      simp only [hlVariablesInTerm, List.mem_singleton] at h
      by_cases e : x = y
      · exact absurd e h
      · simp [hlSubstituteTerm, e]

theorem hlSubstituteFree_not_free {x : HlName} {t : HlTerm} :
    ∀ {p : HlFormula}, x ∉ hlFreeVariables p → hlSubstituteFree x t p = p
  | pred P ts, h => by
      simp only [hlFreeVariables, List.mem_flatMap, not_exists, not_and] at h
      simp only [hlSubstituteFree, pred.injEq, true_and]
      exact (List.map_congr_left (g := id) (fun u hu => hlSubstituteTerm_not_variable (h u hu))).trans (List.map_id _)
  | tv _, _ => rfl
  | neg p, h => by simp only [hlFreeVariables] at h; simp [hlSubstituteFree, hlSubstituteFree_not_free h]
  | conj p q, h | disj p q, h | impl p q, h | iff p q, h => by
      simp only [hlFreeVariables, List.mem_append, not_or] at h
      simp [hlSubstituteFree, hlSubstituteFree_not_free h.1, hlSubstituteFree_not_free h.2]
  | all y p, h | ex y p, h => by
      simp only [hlFreeVariables, List.mem_filter, not_and, decide_eq_true_eq] at h
      simp only [hlSubstituteFree]
      split
      · rfl
      · rename_i hxy; rw [hlSubstituteFree_not_free (fun m => h m (fun e => hxy e))]

theorem hlDenoteTerm_assignment_cong (M : HlInterp α) {asg asg' : HlName → α} {t : HlTerm}
    (h : ∀ x ∈ hlVariablesInTerm t, asg x = asg' x) : hlDenoteTerm M asg t = hlDenoteTerm M asg' t := by
  cases t with
  | const _ => rfl
  | var y => exact h y (by simp [hlVariablesInTerm])

theorem hlSatisfies_assignment_cong (M : HlInterp α) :
    ∀ (p : HlFormula) (asg asg' : HlName → α), (∀ x ∈ hlFreeVariables p, asg x = asg' x) →
      (hlSatisfies M asg p ↔ hlSatisfies M asg' p)
  | pred P ts, asg, asg', h => by
      simp only [hlSatisfies]
      have : ts.map (hlDenoteTerm M asg) = ts.map (hlDenoteTerm M asg') :=
        List.map_congr_left fun t ht => hlDenoteTerm_assignment_cong M fun x hx =>
          h x (by simp only [hlFreeVariables, List.mem_flatMap]; exact ⟨t, ht, hx⟩)
      rw [this]
  | tv _, _, _, _ => Iff.rfl
  | neg p, asg, asg', h => by
      simp only [hlSatisfies, hlSatisfies_assignment_cong M p asg asg' (by simpa [hlFreeVariables] using h)]
  | conj p q, asg, asg', h | disj p q, asg, asg', h | impl p q, asg, asg', h | iff p q, asg, asg', h => by
      simp only [hlFreeVariables, List.mem_append] at h
      simp only [hlSatisfies, hlSatisfies_assignment_cong M p asg asg' (fun x hx => h x (.inl hx)),
        hlSatisfies_assignment_cong M q asg asg' (fun x hx => h x (.inr hx))]
  | all y p, asg, asg', h => by
      simp only [hlSatisfies]
      refine forall_congr' fun d => imp_congr_right fun _ => hlSatisfies_assignment_cong M p _ _ fun x hx => ?_
      simp only [hupd]; split
      · rfl
      · rename_i hxy; exact h x (by simp [hlFreeVariables, hx, hxy])
  | ex y p, asg, asg', h => by
      simp only [hlSatisfies]
      refine exists_congr fun d => and_congr_right fun _ => hlSatisfies_assignment_cong M p _ _ fun x hx => ?_
      simp only [hupd]; split
      · rfl
      · rename_i hxy; exact h x (by simp [hlFreeVariables, hx, hxy])

theorem hlSatisfies_not_free (M : HlInterp α) {x : HlName} {p : HlFormula} (h : x ∉ hlFreeVariables p)
    (asg : HlName → α) (d : α) : hlSatisfies M (hupd asg x d) p ↔ hlSatisfies M asg p :=
  hlSatisfies_assignment_cong M p _ _ fun y hy => by
    simp only [hupd]; split
    · rename_i e; subst e; exact absurd hy h
    · rfl

theorem hlVariablesInTerm_substitute_constant (x a : HlName) (t : HlTerm) (y : HlName) :
    y ∈ hlVariablesInTerm (hlSubstituteTerm x (const a) t) ↔ y ∈ hlVariablesInTerm t ∧ y ≠ x := by
  cases t with
  | const _ => simp [hlSubstituteTerm, hlVariablesInTerm]
  | var z =>
      simp only [hlSubstituteTerm]; split
      · rename_i h; subst h; simp [hlVariablesInTerm]
      · rename_i h; simp only [hlVariablesInTerm, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, Ne.symm h⟩
        · exact And.left

theorem hlFreeVariables_substitute_constant (x a : HlName) :
    ∀ (p : HlFormula) (y : HlName),
      y ∈ hlFreeVariables (hlSubstituteFree x (const a) p) ↔ y ∈ hlFreeVariables p ∧ y ≠ x
  | pred P ts, y => by
      simp only [hlSubstituteFree, hlFreeVariables, List.flatMap_map, List.mem_flatMap,
        hlVariablesInTerm_substitute_constant]
      constructor
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨⟨t, ht, h1⟩, h2⟩
      · rintro ⟨⟨t, ht, h1⟩, h2⟩; exact ⟨t, ht, h1, h2⟩
  | tv _, y => by simp [hlSubstituteFree, hlFreeVariables]
  | neg p, y => by simp only [hlSubstituteFree, hlFreeVariables]; exact hlFreeVariables_substitute_constant x a p y
  | conj p q, y | disj p q, y | impl p q, y | iff p q, y => by
      simp only [hlSubstituteFree, hlFreeVariables, List.mem_append,
        hlFreeVariables_substitute_constant x a p y, hlFreeVariables_substitute_constant x a q y]
      constructor
      · rintro (h | h)
        · exact ⟨.inl h.1, h.2⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨h | h, e⟩
        · exact .inl ⟨h, e⟩
        · exact .inr ⟨h, e⟩
  | all z p, y | ex z p, y => by
      simp only [hlSubstituteFree, hlFreeVariables]
      split
      · rename_i h; subst h
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · intro h; exact ⟨h, h.2⟩
        · exact And.left
      · simp only [List.mem_filter, decide_eq_true_eq, hlFreeVariables_substitute_constant x a p y]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem hlSatisfies_interpretation_cong {N M : HlInterp α} (domain : N.domain = M.domain)
    (predicates : N.pred = M.pred) :
    ∀ (p : HlFormula) (asg : HlName → α), (∀ a ∈ hlConstantsInFormula p, N.const a = M.const a) →
      (hlSatisfies N asg p ↔ hlSatisfies M asg p)
  | pred P ts, asg, h => by
      simp only [hlSatisfies, predicates]
      have : ts.map (hlDenoteTerm N asg) = ts.map (hlDenoteTerm M asg) :=
        List.map_congr_left fun t ht => by
          cases t with
          | var _ => rfl
          | const b => exact h b (by simp only [hlConstantsInFormula, List.mem_flatMap]; exact ⟨_, ht, by simp [hlConstantsInTerm]⟩)
      rw [this]
  | tv _, _, _ => Iff.rfl
  | neg p, asg, h => by
      simp only [hlSatisfies, hlSatisfies_interpretation_cong domain predicates p asg (by simpa [hlConstantsInFormula] using h)]
  | conj p q, asg, h | disj p q, asg, h | impl p q, asg, h | iff p q, asg, h => by
      simp only [hlConstantsInFormula, List.mem_append] at h
      simp only [hlSatisfies, hlSatisfies_interpretation_cong domain predicates p asg (fun a ha => h a (.inl ha)),
        hlSatisfies_interpretation_cong domain predicates q asg (fun a ha => h a (.inr ha))]
  | all x p, asg, h => by
      simp only [hlSatisfies, domain]
      exact forall_congr' fun d => imp_congr_right fun _ =>
        hlSatisfies_interpretation_cong domain predicates p _ (by simpa [hlConstantsInFormula] using h)
  | ex x p, asg, h => by
      simp only [hlSatisfies, domain]
      exact exists_congr fun d => and_congr_right fun _ =>
        hlSatisfies_interpretation_cong domain predicates p _ (by simpa [hlConstantsInFormula] using h)

/-- `M` with constant `a` reinterpreted as `d`. -/
def HlInterp.setConst (M : HlInterp α) (a : HlName) (d : α) : HlInterp α :=
  { M with const := hupd M.const a d }

theorem hlSatisfies_constant_update (M : HlInterp α) {a : HlName} {p : HlFormula}
    (h : a ∉ hlConstantsInFormula p) (d : α) (asg : HlName → α) :
    hlSatisfies (M.setConst a d) asg p ↔ hlSatisfies M asg p :=
  hlSatisfies_interpretation_cong (N := M.setConst a d) (M := M) rfl rfl p asg fun b hb => by
    show hupd M.const a d b = M.const b
    have : ¬ b = a := fun e => h (e ▸ hb)
    simp only [hupd, this, ite_false]

theorem hlDenote_abstracted_term (M : HlInterp α) (asg : HlName → α) (a x : HlName) (t : HlTerm) :
    hlDenoteTerm M asg (hlReplaceConstantInTerm a x t) = hlDenoteTerm (M.setConst a (asg x)) asg t := by
  cases t with
  | var _ => rfl
  | const b =>
      simp only [hlReplaceConstantInTerm]; split
      · rename_i h; subst h; simp [hlDenoteTerm, HlInterp.setConst, hupd]
      · rename_i h; simp [hlDenoteTerm, HlInterp.setConst, hupd, Ne.symm h]

theorem hlAbstractConstantFree_semantics (M : HlInterp α) (a x : HlName) :
    ∀ (p q : HlFormula) (asg : HlName → α), hlAbstractConstantFree a x p = some q →
      (hlSatisfies M asg q ↔ hlSatisfies (M.setConst a (asg x)) asg p)
  | pred P ts, q, asg, h => by
      simp only [hlAbstractConstantFree, Option.some.injEq] at h; subst h
      simp only [hlSatisfies, List.map_map]
      rw [show (hlDenoteTerm M asg ∘ hlReplaceConstantInTerm a x) = hlDenoteTerm (M.setConst a (asg x)) asg
        from funext (hlDenote_abstracted_term M asg a x)]
      rfl
  | tv b, q, asg, h => by
      simp only [hlAbstractConstantFree, Option.some.injEq] at h; subst h; exact Iff.rfl
  | neg p, q, asg, h => by
      simp only [hlAbstractConstantFree, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      simp only [hlSatisfies, hlAbstractConstantFree_semantics M a x p r asg hr]
  | conj p s, q, asg, h | disj p s, q, asg, h | impl p s, q, asg, h | iff p s, q, asg, h => by
      simp only [hlAbstractConstantFree] at h
      split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
      rename_i r t hr ht
      subst h
      simp only [hlSatisfies, hlAbstractConstantFree_semantics M a x p r asg hr,
        hlAbstractConstantFree_semantics M a x s t asg ht]
  | all y p, q, asg, h | ex y p, q, asg, h => by
      simp only [hlAbstractConstantFree] at h
      split at h
      · simp at h
      · rename_i hyx
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
        simp only [hlSatisfies, HlInterp.setConst]
        first
        | refine forall_congr' fun d => imp_congr_right fun _ => ?_
        | refine exists_congr fun d => and_congr_right fun _ => ?_
        rw [hlAbstractConstantFree_semantics M a x p r _ hr]
        have hxy : ¬ x = y := fun e => hyx e.symm
        simp only [HlInterp.setConst, hupd, hxy, ite_false]

def hlReinterpretConstants (M : HlInterp α) (asg : HlName → α) : List (HlName × HlName) → HlInterp α
  | [] => M
  | (x, a) :: pairs => (hlReinterpretConstants M asg pairs).setConst a (asg x)

@[simp] theorem hlReinterpretConstants_domain (M : HlInterp α) (asg : HlName → α) :
    ∀ pairs, (hlReinterpretConstants M asg pairs).domain = M.domain
  | [] => rfl
  | (_, _) :: pairs => hlReinterpretConstants_domain M asg pairs

@[simp] theorem hlReinterpretConstants_predicates (M : HlInterp α) (asg : HlName → α) :
    ∀ pairs, (hlReinterpretConstants M asg pairs).pred = M.pred
  | [] => rfl
  | (_, _) :: pairs => hlReinterpretConstants_predicates M asg pairs

theorem hlReinterpretConstants_fresh (M : HlInterp α) (asg : HlName → α) {a : HlName} :
    ∀ {pairs : List (HlName × HlName)}, (∀ xc ∈ pairs, xc.2 ≠ a) →
      (hlReinterpretConstants M asg pairs).const a = M.const a
  | [], _ => rfl
  | (x, b) :: pairs, h => by
      have hb : ¬ a = b := fun e => h (x, b) List.mem_cons_self e.symm
      simp only [hlReinterpretConstants, HlInterp.setConst, hupd, hb, ite_false]
      exact hlReinterpretConstants_fresh M asg (fun xc m => h xc (List.mem_cons_of_mem _ m))

theorem hlStandardInterpretation_update_constant {M : HlInterp α} (standard : hlStandardInterpretation M)
    {d : α} (hd : M.domain d) (a : HlName) : hlStandardInterpretation (M.setConst a d) := by
  refine ⟨standard.1, fun b => ?_, standard.2.2⟩
  simp only [HlInterp.setConst, hupd]
  split
  · exact hd
  · exact standard.2.1 b

theorem hlReinterpretConstants_standard {M : HlInterp α} (standard : hlStandardInterpretation M)
    (asg : HlName → α) :
    ∀ {pairs : List (HlName × HlName)}, (∀ xa ∈ pairs, M.domain (asg xa.1)) →
      hlStandardInterpretation (hlReinterpretConstants M asg pairs)
  | [], _ => standard
  | (x, a) :: pairs, h => by
      have N := hlReinterpretConstants_standard standard asg (fun xa m => h xa (List.mem_cons_of_mem _ m))
      have hx : (hlReinterpretConstants M asg pairs).domain (asg x) := by
        rw [hlReinterpretConstants_domain]; exact h (x, a) List.mem_cons_self
      exact hlStandardInterpretation_update_constant N hx a

theorem hlSatisfies_reinterpreted_constants (M : HlInterp α) (asg val : HlName → α)
    {pairs : List (HlName × HlName)} {p : HlFormula}
    (fresh : ∀ xc ∈ pairs, xc.2 ∉ hlConstantsInFormula p) :
    hlSatisfies (hlReinterpretConstants M asg pairs) val p ↔ hlSatisfies M val p :=
  hlSatisfies_interpretation_cong (hlReinterpretConstants_domain M asg pairs)
    (hlReinterpretConstants_predicates M asg pairs) p val fun a ha =>
      hlReinterpretConstants_fresh M asg fun xc m e => fresh xc m (e ▸ ha)

theorem hlSatisfies_reinterpreted_constants_list (M : HlInterp α) (asg val : HlName → α)
    {pairs : List (HlName × HlName)} {formulas : List HlFormula}
    (fresh : ∀ xc ∈ pairs, ∀ p ∈ formulas, xc.2 ∉ hlConstantsInFormula p) :
    (∀ p ∈ formulas, hlSatisfies (hlReinterpretConstants M asg pairs) val p) ↔
      ∀ p ∈ formulas, hlSatisfies M val p :=
  forall_congr' fun p => imp_congr_right fun hp =>
    hlSatisfies_reinterpreted_constants M asg val fun xc m => fresh xc m p hp

theorem hlAbstractMany_semantics (asg : HlName → α) :
    ∀ (pairs : List (HlName × HlName)) (M : HlInterp α) (p q : HlFormula),
      hlAbstractMany pairs p = some q →
      (hlSatisfies M asg q ↔ hlSatisfies (hlReinterpretConstants M asg pairs) asg p)
  | [], M, p, q, h => by
      simp only [hlAbstractMany, Option.some.injEq] at h; subst h; exact Iff.rfl
  | (x, a) :: pairs, M, p, q, h => by
      simp only [hlAbstractMany] at h
      split at h
      · simp at h
      · rename_i r hr
        rw [hlAbstractMany_semantics asg pairs M r q h,
          hlAbstractConstantFree_semantics _ a x p r asg hr]
        rfl

/-! ## Readable contracts for multi-quantifier bookkeeping -/

@[simp] theorem hlPrefixForalls_nil (p : HlFormula) : hlPrefixForalls [] p = p := rfl
@[simp] theorem hlPrefixExists_nil (p : HlFormula) : hlPrefixExists [] p = p := rfl
@[simp] theorem hlPrefixForalls_cons (x : HlName) (xs : List HlName) (p : HlFormula) :
    hlPrefixForalls (x :: xs) p = all x (hlPrefixForalls xs p) := rfl
@[simp] theorem hlPrefixExists_cons (x : HlName) (xs : List HlName) (p : HlFormula) :
    hlPrefixExists (x :: xs) p = ex x (hlPrefixExists xs p) := rfl

theorem hlPrefixForalls_append (xs ys : List HlName) (p : HlFormula) :
    hlPrefixForalls (xs ++ ys) p = hlPrefixForalls xs (hlPrefixForalls ys p) := by
  simp [hlPrefixForalls, List.foldr_append]

theorem hlPrefixForalls_take_drop (xs : List HlName) (t : Nat) (p : HlFormula) :
    hlPrefixForalls (xs.take t) (hlPrefixForalls (xs.drop t) p) = hlPrefixForalls xs p := by
  rw [← hlPrefixForalls_append, List.take_append_drop]

theorem hlPrefixExists_append (xs ys : List HlName) (p : HlFormula) :
    hlPrefixExists (xs ++ ys) p = hlPrefixExists xs (hlPrefixExists ys p) := by
  simp [hlPrefixExists, List.foldr_append]

theorem hlPrefixForalls_from_variants (M : HlInterp α) (p : HlFormula) :
    ∀ (xs : List HlName) (asg : HlName → α),
      (∀ v : HlName → α, (∀ x, x ∉ xs → v x = asg x) → (∀ x ∈ xs, M.domain (v x)) → hlSatisfies M v p) →
      hlSatisfies M asg (hlPrefixForalls xs p)
  | [], asg, h => h asg (fun _ _ => rfl) (fun _ m => absurd m List.not_mem_nil)
  | x :: xs, asg, h => by
      intro d hd
      refine hlPrefixForalls_from_variants M p xs _ fun v out ins => h v (fun y hy => ?_) (fun y hy => ?_)
      · have := out y (fun m => hy (List.mem_cons_of_mem _ m))
        rw [this]; simp only [hupd]
        have hne : ¬ y = x := fun e => hy (by rw [e]; exact List.mem_cons_self)
        simp only [hne, ite_false]
      · by_cases m : y ∈ xs
        · exact ins y m
        · have e : y = x := by simpa [m] using hy
          rw [out y m]; subst e; simp only [hupd, ite_true]; exact hd

theorem hlPrefixExists_to_variant (M : HlInterp α) (p : HlFormula) :
    ∀ (xs : List HlName) (asg : HlName → α), hlSatisfies M asg (hlPrefixExists xs p) →
      ∃ v : HlName → α, (∀ x, x ∉ xs → v x = asg x) ∧ (∀ x ∈ xs, M.domain (v x)) ∧ hlSatisfies M v p
  | [], asg, h => ⟨asg, fun _ _ => rfl, fun _ m => absurd m List.not_mem_nil, h⟩
  | x :: xs, asg, h => by
      obtain ⟨d, hd, hb⟩ := h
      obtain ⟨v, out, ins, body⟩ := hlPrefixExists_to_variant M p xs _ hb
      refine ⟨v, fun y hy => ?_, fun y hy => ?_, body⟩
      · rw [out y (fun m => hy (List.mem_cons_of_mem _ m))]; simp only [hupd]
        have hne : ¬ y = x := fun e => hy (by rw [e]; exact List.mem_cons_self)
        simp only [hne, ite_false]
      · by_cases m : y ∈ xs
        · exact ins y m
        · have e : y = x := by simpa [m] using hy
          rw [out y m]; subst e; simp only [hupd, ite_true]; exact hd

theorem hlFreeVariables_prefix_foralls (p : HlFormula) (y : HlName) :
    ∀ xs : List HlName, y ∈ hlFreeVariables (hlPrefixForalls xs p) ↔ y ∈ hlFreeVariables p ∧ y ∉ xs
  | [] => by simp
  | x :: xs => by
      simp only [hlPrefixForalls_cons, hlFreeVariables, List.mem_filter, decide_eq_true_eq,
        hlFreeVariables_prefix_foralls p y xs, List.mem_cons, not_or]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c, b⟩
      · rintro ⟨a, c, b⟩; exact ⟨⟨a, b⟩, c⟩

theorem hlFreeVariables_prefix_exists (p : HlFormula) (y : HlName) :
    ∀ xs : List HlName, y ∈ hlFreeVariables (hlPrefixExists xs p) ↔ y ∈ hlFreeVariables p ∧ y ∉ xs
  | [] => by simp
  | x :: xs => by
      simp only [hlPrefixExists_cons, hlFreeVariables, List.mem_filter, decide_eq_true_eq,
        hlFreeVariables_prefix_exists p y xs, List.mem_cons, not_or]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c, b⟩
      · rintro ⟨a, c, b⟩; exact ⟨⟨a, b⟩, c⟩

theorem hlCollectForalls_rebuild : ∀ p : HlFormula,
    hlPrefixForalls (hlCollectForalls p).1 (hlCollectForalls p).2 = p
  | all x p => by simp only [hlCollectForalls, hlPrefixForalls_cons, hlCollectForalls_rebuild p]
  | pred _ _ | tv _ | neg _ | conj _ _ | disj _ _ | impl _ _ | iff _ _ | ex _ _ => by
      simp [hlCollectForalls]

theorem hlCollectExists_rebuild : ∀ p : HlFormula,
    hlPrefixExists (hlCollectExists p).1 (hlCollectExists p).2 = p
  | ex x p => by simp only [hlCollectExists, hlPrefixExists_cons, hlCollectExists_rebuild p]
  | pred _ _ | tv _ | neg _ | conj _ _ | disj _ _ | impl _ _ | iff _ _ | all _ _ => by
      simp [hlCollectExists]

theorem hlEliminationCount_Some {source destination : List HlName} {k : Nat}
    (h : hlEliminationCount source destination = some k) :
    destination.length ≤ source.length ∧ source.drop k = destination ∧
      k = source.length - destination.length := by
  unfold hlEliminationCount at h
  dsimp only at h
  split at h
  · rename_i c; simp only [Option.some.injEq] at h; subst h; exact ⟨c.1, c.2, rfl⟩
  · simp at h

theorem hlWitnessLists_length : ∀ (xs : List HlName) (p q : HlFormula) (cs : List HlName),
    cs ∈ hlWitnessLists xs p q → cs.length = xs.length
  | [], p, q, cs, h => by
      simp only [hlWitnessLists] at h; split at h <;> simp_all
  | x :: xs, p, q, cs, h => by
      simp only [hlWitnessLists] at h
      split at h
      · obtain ⟨ds, hd, rfl⟩ := List.mem_map.1 h
        simp [hlWitnessLists_length xs p q ds hd]
      · obtain ⟨a, -, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨ds, hd, rfl⟩ := List.mem_map.1 hm
        simp [hlWitnessLists_length xs _ q ds hd]

theorem hlWitnessLists_free_variables : ∀ (xs : List HlName) (p q : HlFormula) (cs : List HlName),
    cs ∈ hlWitnessLists xs p q → ∀ y ∈ hlFreeVariables q, y ∈ hlFreeVariables p ∧ y ∉ xs
  | [], p, q, cs, h, y, hy => by
      simp only [hlWitnessLists] at h; split at h
      · rename_i e; subst e; exact ⟨hy, List.not_mem_nil⟩
      · simp at h
  | x :: xs, p, q, cs, h, y, hy => by
      simp only [hlWitnessLists] at h
      split at h
      · rename_i hx
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 h
        obtain ⟨a, b⟩ := hlWitnessLists_free_variables xs p q ds hd y hy
        refine ⟨a, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hx (e ▸ a), b⟩
      · obtain ⟨c, -, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 hm
        obtain ⟨a, b⟩ := hlWitnessLists_free_variables xs _ q ds hd y hy
        rw [hlFreeVariables_substitute_constant] at a
        simp only [List.mem_cons, not_or]
        exact ⟨a.1, a.2, b⟩

theorem hl_getLast!_mem {β : Type} [Inhabited β] {l : List β} (h : l ≠ []) : l.getLast! ∈ l := by
  unfold List.getLast!
  split
  · contradiction
  · exact List.getLast_mem _

theorem hlInferWitnessConstsK_witness {xs : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName}
    (h : hlInferWitnessConstsK xs p k q = some cs) : cs ∈ hlWitnessLists (xs.take k) p q := by
  unfold hlInferWitnessConstsK at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hne
    simp only [Option.some.injEq] at h; subst h
    exact hl_getLast!_mem hne

theorem hlInferWitnessConstsK_length {xs : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName}
    (h : hlInferWitnessConstsK xs p k q = some cs) : cs.length = (xs.take k).length :=
  hlWitnessLists_length _ _ _ _ (hlInferWitnessConstsK_witness h)

theorem hl_zip_take_of_length_le {β γ : Type} :
    ∀ {n : Nat} {xs : List β} {cs : List γ}, cs.length ≤ n → (xs.take n).zip cs = xs.zip cs
  | 0, _, [], _ => by simp
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, [], _, _ => by simp
  | _ + 1, _ :: _, [], _ => by simp
  | n + 1, x :: xs, c :: cs, h => by
      simp only [List.take_succ_cons, List.zip_cons_cons]
      rw [hl_zip_take_of_length_le (n := n) (by simp at h; omega)]

/-- A successful attempt of ∀ Intro at `t` gives the facts of the attempt that
generalises the whole prefix `xs.take t` of the goal `hlPrefixForalls (xs.take t) tailCore`. -/
theorem hlForallAttempt_spec {F : List HlName} {source core : HlFormula}
    {xs : List HlName} {t : Nat} (h : hlForallAttempt F source xs core t = true)
    (ht : t ≤ xs.length) :
    ∃ cs, hlInferWitnessConstsK (xs.take t) (hlPrefixForalls (xs.drop t) core)
        (xs.take t).length source = some cs ∧
      hlAbstractMany (((xs.take t).zip cs).filter (fun xc => xc.2 ≠ "")) source =
        some (hlPrefixForalls (xs.drop t) core) ∧
      ∀ xc ∈ ((xs.take t).zip cs).filter (fun xc => xc.2 ≠ ""), xc.2 ∉ F := by
  simp only [hlForallAttempt] at h
  cases hcs : hlInferWitnessConstsK xs (hlPrefixForalls (xs.drop t) core) t source with
  | none => simp [hcs] at h
  | some cs =>
    simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hlen : (xs.take t).length = t := List.length_take_of_le ht
    have hinf : hlInferWitnessConstsK (xs.take t) (hlPrefixForalls (xs.drop t) core)
        (xs.take t).length source = some cs := by
      rw [hlen]; unfold hlInferWitnessConstsK at hcs ⊢; simpa [List.take_take] using hcs
    have hz : (xs.take t).zip cs = xs.zip cs :=
      hl_zip_take_of_length_le (by rw [hlInferWitnessConstsK_length hcs]; exact List.length_take_le _ _)
    exact ⟨cs, hinf, by rw [hz]; exact h.1, by rw [hz]; exact h.2⟩

theorem hlZippedPair_first_in_left {x a : HlName} :
    ∀ {xs cs : List HlName}, (x, a) ∈ xs.zip cs → x ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, c :: ds, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hlZippedPair_first_in_left h)

theorem hlPrefixForalls_substitute_constant {M : HlInterp α} (standard : hlStandardInterpretation M)
    (x a : HlName) :
    ∀ (xs : List HlName) (asg : HlName → α) (p : HlFormula),
      hlSatisfies M (hupd asg x (M.const a)) (hlPrefixForalls xs p) →
      hlSatisfies M asg (hlPrefixForalls xs (hlSubstituteFree x (const a) p))
  | [], asg, p, h => (hlSatisfies_substitute_constant M x a p asg).2 h
  | y :: ys, asg, p, h => by
      intro d hd
      apply hlPrefixForalls_substitute_constant standard x a ys
      by_cases e : y = x
      · subst e
        have := h (M.const a) (standard.2.1 a)
        rw [hupd_hupd_same] at this; rw [hupd_hupd_same]; exact this
      · have := h d hd
        rw [hupd_comm asg (Ne.symm e)] at this; exact this

theorem hlPrefixExists_substitute_constant {M : HlInterp α} (standard : hlStandardInterpretation M)
    (x a : HlName) :
    ∀ (xs : List HlName) (asg : HlName → α) (p : HlFormula),
      hlSatisfies M asg (hlPrefixExists xs (hlSubstituteFree x (const a) p)) →
      hlSatisfies M (hupd asg x (M.const a)) (hlPrefixExists xs p)
  | [], asg, p, h => (hlSatisfies_substitute_constant M x a p asg).1 h
  | y :: ys, asg, p, h => by
      obtain ⟨d, hd, hb⟩ := h
      have body := hlPrefixExists_substitute_constant standard x a ys _ p hb
      by_cases e : y = x
      · subst e
        rw [hupd_hupd_same] at body
        exact ⟨M.const a, standard.2.1 a, by rw [hupd_hupd_same]; exact body⟩
      · rw [hupd_comm asg e] at body
        exact ⟨d, hd, body⟩

theorem hlWitnessLists_forall_suffix_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    (suffix : List HlName) (q : HlFormula) :
    ∀ (xs : List HlName) (p : HlFormula) (cs : List HlName) (asg : HlName → α),
      cs ∈ hlWitnessLists xs p q → hlSatisfies M asg (hlPrefixForalls (xs ++ suffix) p) →
      hlSatisfies M asg (hlPrefixForalls suffix q)
  | [], p, cs, asg, w, src => by
      simp only [hlWitnessLists] at w; split at w
      · rename_i e; subst e; simpa using src
      · simp at w
  | x :: xs, p, cs, asg, w, src => by
      have w0 := w
      simp only [hlWitnessLists] at w
      split at w
      · rename_i hx
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 w
        obtain ⟨d, hdom⟩ := standard.1
        have inner := src d hdom
        have qd := hlWitnessLists_forall_suffix_sound standard suffix q xs p ds _ hd inner
        have nf : x ∉ hlFreeVariables (hlPrefixForalls suffix q) := by
          intro m
          rw [hlFreeVariables_prefix_foralls] at m
          exact (hlWitnessLists_free_variables _ _ _ _ w0 x m.1).2 List.mem_cons_self
        exact (hlSatisfies_not_free M nf asg d).1 qd
      · obtain ⟨a, -, hm⟩ := List.mem_flatMap.1 w
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 hm
        have at_c := src (M.const a) (standard.2.1 a)
        exact hlWitnessLists_forall_suffix_sound standard suffix q xs _ ds asg hd
          (hlPrefixForalls_substitute_constant standard x a _ asg p at_c)

theorem hlWitnessLists_forall_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    {xs : List HlName} {p q : HlFormula} {cs : List HlName} {asg : HlName → α}
    (w : cs ∈ hlWitnessLists xs p q) (src : hlSatisfies M asg (hlPrefixForalls xs p)) :
    hlSatisfies M asg q :=
  hlWitnessLists_forall_suffix_sound standard [] q xs p cs asg w (by simpa using src)

theorem hlWitnessLists_exists_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    (q : HlFormula) :
    ∀ (xs : List HlName) (p : HlFormula) (cs : List HlName) (asg : HlName → α),
      cs ∈ hlWitnessLists xs p q → hlSatisfies M asg q → hlSatisfies M asg (hlPrefixExists xs p)
  | [], p, cs, asg, w, hq => by
      simp only [hlWitnessLists] at w; split at w
      · rename_i e; subst e; exact hq
      · simp at w
  | x :: xs, p, cs, asg, w, hq => by
      simp only [hlWitnessLists] at w
      split at w
      · rename_i hx
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 w
        have inner := hlWitnessLists_exists_sound standard q xs p ds asg hd hq
        obtain ⟨d, hdom⟩ := standard.1
        have nf : x ∉ hlFreeVariables (hlPrefixExists xs p) := fun m =>
          hx ((hlFreeVariables_prefix_exists p x xs).1 m).1
        exact ⟨d, hdom, (hlSatisfies_not_free M nf asg d).2 inner⟩
      · obtain ⟨a, -, hm⟩ := List.mem_flatMap.1 w
        obtain ⟨ds, hd, -⟩ := List.mem_map.1 hm
        have inst := hlWitnessLists_exists_sound standard q xs _ ds asg hd hq
        exact ⟨M.const a, standard.2.1 a, hlPrefixExists_substitute_constant standard x a xs asg p inst⟩

theorem hlForallElimination_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    {source target sourceCore targetCore : HlFormula} {sourceVars targetVars : List HlName} {k : Nat}
    (source_split : hlCollectForalls source = (sourceVars, sourceCore))
    (target_split : hlCollectForalls target = (targetVars, targetCore))
    (count : hlEliminationCount sourceVars targetVars = some k)
    (inferred : (hlInferWitnessConstsK sourceVars sourceCore k targetCore).isSome)
    {asg : HlName → α} (source_true : hlSatisfies M asg source) : hlSatisfies M asg target := by
  obtain ⟨cs, infer⟩ := Option.isSome_iff_exists.1 inferred
  have witness := hlInferWitnessConstsK_witness infer
  have suffix := (hlEliminationCount_Some count).2.1
  have sr := hlCollectForalls_rebuild source
  have tr := hlCollectForalls_rebuild target
  rw [source_split] at sr; rw [target_split] at tr
  have blocks : hlSatisfies M asg (hlPrefixForalls (sourceVars.take k ++ targetVars) sourceCore) := by
    rw [← suffix, List.take_append_drop, sr]; exact source_true
  have := hlWitnessLists_forall_suffix_sound standard targetVars targetCore _ _ cs asg witness blocks
  rw [tr] at this; exact this

theorem hlExistentialIntroduction_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    {goal core source : HlFormula} {xs : List HlName} {k : Nat}
    (goal_split : hlCollectExists goal = (xs, core)) (_bound : k ≤ xs.length)
    (inferred : (hlInferWitnessConstsK xs (hlPrefixExists (xs.drop k) core) k source).isSome)
    {asg : HlName → α} (source_true : hlSatisfies M asg source) : hlSatisfies M asg goal := by
  obtain ⟨cs, infer⟩ := Option.isSome_iff_exists.1 inferred
  have introduced := hlWitnessLists_exists_sound standard source _ _ cs asg
    (hlInferWitnessConstsK_witness infer) source_true
  rw [← hlPrefixExists_append, List.take_append_drop] at introduced
  have gr := hlCollectExists_rebuild goal
  rw [goal_split] at gr
  rw [← gr]; exact introduced

/-! ## Eigenconstant rules are semantically sound -/

theorem hlForallIntroduction_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    {goal core source : HlFormula} {xs cs : List HlName} {pairs : List (HlName × HlName)}
    {formulas : List HlFormula} {asg : HlName → α}
    (goal_split : goal = hlPrefixForalls xs core)
    (inferred : hlInferWitnessConstsK xs core xs.length source = some cs)
    (hpairs : pairs = (xs.zip cs).filter (fun xc => xc.2 ≠ ""))
    (abstracted : hlAbstractMany pairs source = some core)
    (fresh : ∀ xc ∈ pairs, ∀ p ∈ formulas, xc.2 ∉ hlConstantsInFormula p)
    (source_follows : ∀ N : HlInterp α, hlStandardInterpretation N →
      (∀ p ∈ formulas, hlSatisfies N asg p) → hlSatisfies N asg source)
    (formulas_true : ∀ p ∈ formulas, hlSatisfies M asg p) : hlSatisfies M asg goal := by
  have witnesses : cs ∈ hlWitnessLists xs core source := by
    simpa using hlInferWitnessConstsK_witness inferred
  have pair_vars : ∀ xa ∈ pairs, xa.1 ∈ xs := fun xa m => by
    rw [hpairs] at m; exact hlZippedPair_first_in_left (List.mem_filter.1 m).1
  have prefix_true : hlSatisfies M asg (hlPrefixForalls xs core) := by
    refine hlPrefixForalls_from_variants M core xs asg fun v out ins => ?_
    have Nstd := hlReinterpretConstants_standard standard v (pairs := pairs) fun xa m => ins _ (pair_vars xa m)
    have fN := (hlSatisfies_reinterpreted_constants_list M v asg fresh).2 formulas_true
    have sA := source_follows _ Nstd fN
    have sV : hlSatisfies (hlReinterpretConstants M v pairs) v source :=
      (hlSatisfies_assignment_cong _ source v asg fun x hx =>
        out x (hlWitnessLists_free_variables _ _ _ _ witnesses x hx).2).2 sA
    exact (hlAbstractMany_semantics v pairs M source core abstracted).2 sV
  rw [goal_split]; exact prefix_true

theorem hlExistentialElimination_sound {M : HlInterp α} (standard : hlStandardInterpretation M)
    {source sourceCore assumption conclusion : HlFormula} {sourceVars targetVars cs : List HlName}
    {k : Nat} {pairs : List (HlName × HlName)} {formulas : List HlFormula} {asg : HlName → α}
    (source_split : hlCollectExists source = (sourceVars, sourceCore))
    (count : hlEliminationCount sourceVars targetVars = some k)
    (inferred : hlInferWitnessConstsK sourceVars (hlPrefixExists targetVars sourceCore) k assumption = some cs)
    (hpairs : pairs = ((sourceVars.take k).zip cs).filter (fun xc => xc.2 ≠ ""))
    (abstracted : hlAbstractMany pairs assumption = some (hlPrefixExists targetVars sourceCore))
    (fresh_conclusion : ∀ xc ∈ pairs, xc.2 ∉ hlConstantsInFormula conclusion)
    (fresh_formulas : ∀ xc ∈ pairs, ∀ p ∈ formulas, xc.2 ∉ hlConstantsInFormula p)
    (source_true : hlSatisfies M asg source)
    (subproof_follows : ∀ N : HlInterp α, hlStandardInterpretation N →
      (∀ p ∈ formulas, hlSatisfies N asg p) → hlSatisfies N asg assumption → hlSatisfies N asg conclusion)
    (formulas_true : ∀ p ∈ formulas, hlSatisfies M asg p) : hlSatisfies M asg conclusion := by
  have suffix := (hlEliminationCount_Some count).2.1
  have sr := hlCollectExists_rebuild source
  rw [source_split] at sr
  have leading : hlSatisfies M asg (hlPrefixExists (sourceVars.take k) (hlPrefixExists targetVars sourceCore)) := by
    rw [← hlPrefixExists_append, ← suffix, List.take_append_drop, sr]; exact source_true
  have witnesses := hlInferWitnessConstsK_witness inferred
  have pair_vars : ∀ xa ∈ pairs, xa.1 ∈ sourceVars.take k := fun xa m => by
    rw [hpairs] at m; exact hlZippedPair_first_in_left (List.mem_filter.1 m).1
  obtain ⟨v, out, ins, template⟩ := hlPrefixExists_to_variant M _ _ asg leading
  have Nstd := hlReinterpretConstants_standard standard v (pairs := pairs) fun xa m => ins _ (pair_vars xa m)
  have aV := (hlAbstractMany_semantics v pairs M assumption _ abstracted).1 template
  have aA : hlSatisfies (hlReinterpretConstants M v pairs) asg assumption :=
    (hlSatisfies_assignment_cong _ assumption v asg fun x hx =>
      out x (hlWitnessLists_free_variables _ _ _ _ witnesses x hx).2).1 aV
  have fN := (hlSatisfies_reinterpreted_constants_list M v asg fresh_formulas).2 formulas_true
  exact (hlSatisfies_reinterpreted_constants M v asg fresh_conclusion).1 (subproof_follows _ Nstd fN aA)

/-! ## Propositional consequence is semantically sound -/

theorem hlValuations_complete (wanted : HlFormula → Bool) :
    ∀ atoms : List HlFormula, ∃ v ∈ hlValuations atoms, ∀ p ∈ atoms, v p = wanted p
  | [] => ⟨_, List.mem_singleton_self _, fun _ m => absurd m List.not_mem_nil⟩
  | p :: ps => by
      obtain ⟨v, hv, agree⟩ := hlValuations_complete wanted ps
      refine ⟨fun q => if q = p then wanted p else v q, ?_, ?_⟩
      · simp only [hlValuations, List.mem_append, List.mem_map]
        cases h : wanted p
        · exact .inl ⟨v, hv, rfl⟩
        · exact .inr ⟨v, hv, rfl⟩
      · intro q hq
        by_cases e : q = p
        · subst e; simp
        · simp only [e, ite_false]
          exact agree q (by simpa [e] using hq)

open Classical in
theorem hlPropositionalValue_agrees (M : HlInterp α) (asg : HlName → α) (v : HlFormula → Bool) :
    ∀ p : HlFormula, (∀ a ∈ hlPropositionalAtoms p, v a = decide (hlSatisfies M asg a)) →
      (hlPropositionalValue v p = true ↔ hlSatisfies M asg p)
  | pred P ts, h => by
      have := h (pred P ts) (by simp [hlPropositionalAtoms])
      simp only [hlPropositionalValue, this, decide_eq_true_eq]
  | tv b, _ => by simp [hlPropositionalValue, hlSatisfies]
  | neg p, h => by
      have := hlPropositionalValue_agrees M asg v p (by simpa [hlPropositionalAtoms] using h)
      simp only [hlPropositionalValue, hlSatisfies, Bool.not_eq_true', ← this]; simp
  | conj p q, h | disj p q, h | impl p q, h | iff p q, h => by
      simp only [hlPropositionalAtoms, List.mem_append] at h
      have hp := hlPropositionalValue_agrees M asg v p (fun a m => h a (.inl m))
      have hq := hlPropositionalValue_agrees M asg v q (fun a m => h a (.inr m))
      simp only [hlPropositionalValue, hlSatisfies, ← hp, ← hq]
      cases hlPropositionalValue v p <;> cases hlPropositionalValue v q <;> simp
  | all x p, h => by
      have := h (all x p) (by rw [show hlPropositionalAtoms (all x p) = [all x p] from rfl]; exact List.mem_singleton_self _)
      rw [show hlPropositionalValue v (all x p) = v (all x p) from rfl, this, decide_eq_true_eq]
  | ex x p, h => by
      have := h (ex x p) (by rw [show hlPropositionalAtoms (ex x p) = [ex x p] from rfl]; exact List.mem_singleton_self _)
      rw [show hlPropositionalValue v (ex x p) = v (ex x p) from rfl, this, decide_eq_true_eq]

open Classical in
theorem hlPropositionalConsequence_sound {M : HlInterp α} {asg : HlName → α}
    {Gamma : List HlFormula} {conclusion : HlFormula}
    (consequence : hlPropositionalConsequence Gamma conclusion = true)
    (premises_true : ∀ p ∈ Gamma, hlSatisfies M asg p) : hlSatisfies M asg conclusion := by
  let atoms := ((conclusion :: Gamma).flatMap hlPropositionalAtoms).eraseDups
  obtain ⟨v, hv, agree⟩ := hlValuations_complete (fun a => decide (hlSatisfies M asg a)) atoms
  have ag : ∀ p ∈ conclusion :: Gamma, (hlPropositionalValue v p = true ↔ hlSatisfies M asg p) :=
    fun p hp => hlPropositionalValue_agrees M asg v p fun a ha =>
      agree a (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p, hp, ha⟩))
  simp only [hlPropositionalConsequence, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at consequence
  rcases consequence v hv with h | h
  · have : (Gamma.all (hlPropositionalValue v)) = true :=
      List.all_eq_true.2 fun p hp => (ag p (List.mem_cons_of_mem _ hp)).2 (premises_true p hp)
    rw [this] at h; exact absurd h (by simp)
  · exact (ag conclusion List.mem_cons_self).1 h

/-! ## Why equality must denote identity -/

def hl_bad_equality_model : HlInterp HlName := ⟨fun d => d = "d", fun _ => "d", fun _ _ => False⟩

theorem hl_haskell_model_semantics_needs_equality_condition (asg : HlName → HlName) :
    hlCorrect hl_eq_intro_example = true ∧
    ¬ hlSatisfies hl_bad_equality_model asg (HlFormula.eq (const hla) (const hla)) :=
  ⟨by decide +kernel, fun h => h⟩

theorem hl_equality_introduction_sound {M : HlInterp α} (h : hlStandardEquality M) (asg : HlName → α)
    (a : HlName) : hlSatisfies M asg (HlFormula.eq (const a) (const a)) := (h _ _).2 rfl

theorem hl_excluded_middle_sound (M : HlInterp α) (asg : HlName → α) (p : HlFormula) :
    hlSatisfies M asg (disj p (neg p)) := Classical.em _

theorem hl_contradiction_false (M : HlInterp α) (asg : HlName → α) {p : HlFormula}
    (h : hlContradiction p = true) : ¬ hlSatisfies M asg p := by
  unfold hlContradiction at h
  split at h
  · rename_i q r; simp only [decide_eq_true_eq] at h; subst h
    exact fun hs => hs.2 hs.1
  · rename_i q r _; simp only [decide_eq_true_eq] at h; subst h
    exact fun hs => hs.1 hs.2
  · simp at h

/-! ## Quantifier negation and equality elimination -/

theorem hlQuantifierNegationForms_sound (M : HlInterp α) (p : HlFormula) :
    ∀ q ∈ hlQuantifierNegationForms p, ∀ asg : HlName → α, hlSatisfies M asg q ↔ hlSatisfies M asg p := by
  induction p using hlQuantifierNegationForms.induct with
  | case1 x p ih =>
      intro q hq asg
      rw [hlQuantifierNegationForms] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Iff.rfl
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        simp only [hlSatisfies]
        constructor
        · rintro ⟨d, hd, h⟩ hall; exact (ih r hr _).1 h (hall d hd)
        · intro h; apply Classical.byContradiction; intro hn
          exact h fun d hd => Classical.byContradiction fun hp => hn ⟨d, hd, (ih r hr _).2 hp⟩
  | case2 x p ih =>
      intro q hq asg
      rw [hlQuantifierNegationForms] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Iff.rfl
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
        simp only [hlSatisfies]
        constructor
        · rintro h ⟨d, hd, hp⟩; exact (ih r hr _).1 (h d hd) hp
        · intro h d hd; exact (ih r hr _).2 fun hp => h ⟨d, hd, hp⟩
  | case3 x p ih =>
      intro q hq asg
      rw [hlQuantifierNegationForms] at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact forall_congr' fun d => imp_congr_right fun _ => ih r hr _
  | case4 x p ih =>
      intro q hq asg
      rw [hlQuantifierNegationForms] at hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact exists_congr fun d => and_congr_right fun _ => ih r hr _
  | case5 p h1 h2 h3 h4 =>
      intro q hq asg
      rw [hlQuantifierNegationForms] at hq
      · rw [List.mem_singleton.1 hq]
      all_goals first | exact h1 | exact h2 | exact h3 | exact h4 | skip

theorem hlQuantifierNegationEquivalent_sound (M : HlInterp α) (asg : HlName → α) {p q : HlFormula}
    (h : hlQuantifierNegationEquivalent p q = true) : hlSatisfies M asg p ↔ hlSatisfies M asg q := by
  simp only [hlQuantifierNegationEquivalent, Bool.or_eq_true] at h
  rcases h with h | h
  · unfold hlQuantifierNegationReachable at h
    split at h
    · exact (hlQuantifierNegationForms_sound M _ _ (List.contains_iff_mem.1 h) asg).symm
    · simp at h
  · unfold hlQuantifierNegationReachable at h
    split at h
    · exact hlQuantifierNegationForms_sound M _ _ (List.contains_iff_mem.1 h) asg
    · simp at h

theorem hlTermReplacement_denotation {M : HlInterp α} (asg : HlName → α) {a b : HlName}
    (names_equal : M.const a = M.const b) :
    ∀ t u : HlTerm, hlTermEqualUpToConstantReplacement a b t u = true →
      hlDenoteTerm M asg t = hlDenoteTerm M asg u
  | var x, var y, h => by simp only [hlTermEqualUpToConstantReplacement, beq_iff_eq] at h; subst h; rfl
  | const c, const d, h => by
      simp only [hlTermEqualUpToConstantReplacement, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | rfl
      · exact names_equal
      · rfl
  | var _, const _, h | const _, var _, h => by simp [hlTermEqualUpToConstantReplacement] at h

theorem hlTermReplacements_denotation {M : HlInterp α} (asg : HlName → α) {a b : HlName}
    (names_equal : M.const a = M.const b) :
    ∀ ts us : List HlTerm, hlTermsEqualUpTo a b ts us = true →
      ts.map (hlDenoteTerm M asg) = us.map (hlDenoteTerm M asg)
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [hlTermsEqualUpTo, Bool.and_eq_true] at h
      simp only [List.map_cons, hlTermReplacement_denotation asg names_equal t u h.1,
        hlTermReplacements_denotation asg names_equal ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [hlTermsEqualUpTo] at h

theorem hlConstantReplacement_semantics {M : HlInterp α} {a b : HlName}
    (names_equal : M.const a = M.const b) :
    ∀ (p q : HlFormula) (asg : HlName → α), hlEqualUpToConstantReplacement a b p q = true →
      (hlSatisfies M asg p ↔ hlSatisfies M asg q) := by
  intro p
  induction p with
  | pred P ts =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      rename_i Q us
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [hlSatisfies, hlTermReplacements_denotation asg names_equal ts us h]
  | tv c =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      simp only [beq_iff_eq] at h; subst h; exact Iff.rfl
  | neg p ih =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      simp only [hlSatisfies, ih _ asg h]
  | conj p1 p2 ih1 ih2 | disj p1 p2 ih1 ih2 | impl p1 p2 ih1 ih2 | iff p1 p2 ih1 ih2 =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      simp only [Bool.and_eq_true] at h
      simp only [hlSatisfies, ih1 _ asg h.1, ih2 _ asg h.2]
  | all x p ih =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact forall_congr' fun d => imp_congr_right fun _ => ih _ _ h
  | ex x p ih =>
      intro q asg h; cases q <;> try (simp [hlEqualUpToConstantReplacement] at h; done)
      simp only [hlEqualUpToConstantReplacement] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact exists_congr fun d => and_congr_right fun _ => ih _ _ h

theorem hlEqualityElimination_sound {M : HlInterp α} (standard : hlStandardEquality M) {asg : HlName → α}
    {a b : HlName} {p q : HlFormula}
    (equality_true : hlSatisfies M asg (HlFormula.eq (const a) (const b)))
    (source_true : hlSatisfies M asg p) (replacement : hlEqualUpToConstantReplacement a b p q = true) :
    hlSatisfies M asg q :=
  (hlConstantReplacement_semantics ((standard _ _).1 equality_true) p q asg replacement).1 source_true

/-! ## Truth under a Lemmon dependency set -/

def hlDependenciesTrue (P : HlProof) (M : HlInterp α) (asg : HlName → α) (G : ISet) : Prop :=
  ∀ n ∈ G, match hlLookupLine P n with
    | none => False
    | some l => l.hlJustification = .assumption ∧ hlSatisfies M asg l.hlFormula

def hlAssumptionFormulas (P : HlProof) (G : ISet) : List HlFormula :=
  (P.filter fun l => l.hlLineNumber ∈ G ∧ l.hlJustification = .assumption).map hlFormula

theorem hlLookupLine_in_set : ∀ {P : HlProof} {n : Int} {l : HlLine}, hlLookupLine P n = some l → l ∈ P
  | [], _, _, h => by simp [hlLookupLine] at h
  | k :: ks, n, l, h => by
      unfold hlLookupLine at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hlLookupLine_in_set h)

theorem hlLookupLine_number : ∀ {P : HlProof} {n : Int} {l : HlLine}, hlLookupLine P n = some l →
    l.hlLineNumber = n
  | [], _, _, h => by simp [hlLookupLine] at h
  | k :: ks, n, l, h => by
      unfold hlLookupLine at h
      split at h
      · rename_i e; simp only [Option.some.injEq] at h; subst h; exact e
      · exact hlLookupLine_number h

theorem hlLookupLine_self_if_unique : ∀ {P : HlProof} {l : HlLine}, l ∈ P →
    (P.filter fun k => k.hlLineNumber = l.hlLineNumber).length = 1 → hlLookupLine P l.hlLineNumber = some l
  | [], _, m, _ => absurd m List.not_mem_nil
  | h :: P, l, m, u => by
      unfold hlLookupLine
      by_cases e : h.hlLineNumber = l.hlLineNumber
      · rw [ite_cond_eq_true _ _ (eq_true e)]
        by_cases hl : h = l
        · rw [hl]
        · have mt : l ∈ P := (List.mem_cons.1 m).resolve_left (fun x => hl x.symm)
          simp only [List.filter_cons, e, decide_true, ite_true, List.length_cons] at u
          have h0 : (P.filter fun k => k.hlLineNumber = l.hlLineNumber) = [] := List.eq_nil_of_length_eq_zero (by omega)
          have h1 : l ∈ P.filter fun k => k.hlLineNumber = l.hlLineNumber := List.mem_filter.2 ⟨mt, by simp⟩
          rw [h0] at h1; exact absurd h1 List.not_mem_nil
      · rw [ite_cond_eq_false _ _ (eq_false e)]
        have mt : l ∈ P := (List.mem_cons.1 m).resolve_left (fun x => e (x ▸ rfl))
        simp only [List.filter_cons, e, decide_false] at u
        exact hlLookupLine_self_if_unique mt (by simpa using u)

theorem hlCorrect_lookup_self {P : HlProof} {l : HlLine} (correct : hlCorrect P = true) (m : l ∈ P) :
    hlLookupLine P l.hlLineNumber = some l := by
  have ok := List.all_eq_true.1 correct l m
  simp only [hlLineOK, hlStructureOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact hlLookupLine_self_if_unique m ok.1.1

theorem hlDependenciesTrue_mono {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G H : ISet}
    (sub : G ⊆ H) (h : hlDependenciesTrue P M asg H) : hlDependenciesTrue P M asg G :=
  fun n hn => h n (sub n hn)

theorem hlDependenciesTrue_union {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G H : ISet}
    (h : hlDependenciesTrue P M asg (G ∪ H)) :
    hlDependenciesTrue P M asg G ∧ hlDependenciesTrue P M asg H :=
  ⟨fun n hn => h n (ISet.mem_union.2 (.inl hn)), fun n hn => h n (ISet.mem_union.2 (.inr hn))⟩

theorem hlDependenciesTrue_restore {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G : ISet}
    {a : Int} {la : HlLine} (remainder : hlDependenciesTrue P M asg (G.erase a))
    (lookup : hlLookupLine P a = some la) (asm : la.hlJustification = .assumption)
    (asm_true : hlSatisfies M asg la.hlFormula) : hlDependenciesTrue P M asg G := by
  intro n hn
  by_cases e : n = a
  · subst e; rw [lookup]; exact ⟨asm, asm_true⟩
  · exact remainder n (ISet.mem_erase.2 ⟨hn, e⟩)

theorem hlAssumptionFormulas_constants (P : HlProof) (G : ISet) (c : HlName) :
    (∃ p ∈ hlAssumptionFormulas P G, c ∈ hlConstantsInFormula p) ↔ c ∈ hlAssumptionConstants P G := by
  simp only [hlAssumptionFormulas, hlAssumptionConstants, List.mem_map, List.mem_flatMap, Function.comp]
  constructor
  · rintro ⟨p, ⟨a, ha, rfl⟩, hc⟩; exact ⟨a, ha, hc⟩
  · rintro ⟨a, ha, hc⟩; exact ⟨_, ⟨a, ha, rfl⟩, hc⟩

theorem hlDependenciesTrue_assumption_formulas {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G : ISet}
    (correct : hlCorrect P = true)
    (closed : ∀ n ∈ G, ∃ l ∈ P, l.hlJustification = .assumption ∧ l.hlLineNumber = n) :
    hlDependenciesTrue P M asg G ↔ ∀ p ∈ hlAssumptionFormulas P G, hlSatisfies M asg p := by
  constructor
  · intro deps p hp
    simp only [hlAssumptionFormulas, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨l, ⟨m, num, -⟩, rfl⟩ := hp
    have at_n := deps _ num
    rw [hlCorrect_lookup_self correct m] at at_n
    exact at_n.2
  · intro fs n hn
    obtain ⟨l, m, asm, rfl⟩ := closed n hn
    rw [hlCorrect_lookup_self correct m]
    have mem : l.hlFormula ∈ hlAssumptionFormulas P G := by
      simp only [hlAssumptionFormulas, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨l, ⟨m, hn, asm⟩, rfl⟩
    exact ⟨asm, fs _ mem⟩

theorem hlCanonicalOrder_positive {P : HlProof} {n : Int} {l : HlLine} (canonical : hlCanonicalOrder P)
    (lookup : hlLookupLine P n = some l) : 0 < n := by
  have := canonical.1 l.hlLineNumber (List.mem_map_of_mem (hlLookupLine_in_set lookup))
  rwa [hlLookupLine_number lookup] at this

theorem hlDependencyClosedD {P : HlProof} {l : HlLine} (closed : hlDependencyClosed P = true) (m : l ∈ P) :
    ∀ n ∈ l.hlReferences, ∃ a ∈ P, a.hlJustification = .assumption ∧ a.hlLineNumber = n := by
  intro n hn
  have := List.all_eq_true.1 (List.all_eq_true.1 closed l m) n hn
  simpa using this

theorem hlAssumptionConstants_subset_referenced (P : HlProof) (G : ISet) :
    ∀ c ∈ hlAssumptionConstants P G, c ∈ hlReferencedConstants P G := by
  intro c hc
  simp only [hlAssumptionConstants, hlReferencedConstants, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq] at hc ⊢
  obtain ⟨l, ⟨m, n, -⟩, h⟩ := hc
  exact ⟨l, ⟨m, n⟩, h⟩

theorem hlMapFilter_formulas_true {P : HlProof} {M : HlInterp α} {asg : HlName → α} :
    ∀ {ms : List Int}, (∀ m ∈ ms, ∀ l, hlLookupLine P m = some l → hlSatisfies M asg l.hlFormula) →
      ∀ p ∈ hlMapFilter (hlFormulaAt P) ms, hlSatisfies M asg p
  | [], _ => by simp [hlMapFilter]
  | m :: ms, truth => by
      have tail := hlMapFilter_formulas_true (ms := ms) fun n hn => truth n (List.mem_cons_of_mem _ hn)
      unfold hlMapFilter
      cases hlk : hlLookupLine P m with
      | none =>
          have : hlFormulaAt P m = none := by simp [hlFormulaAt, hlk]
          rw [this]; exact tail
      | some l =>
          have : hlFormulaAt P m = some l.hlFormula := by simp [hlFormulaAt, hlk]
          rw [this]
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact truth m List.mem_cons_self l hlk
          · exact tail p hp

theorem hlReferences_subset_referenceUnion {P : HlProof} {m : Int} {l : HlLine}
    (lookup : hlLookupLine P m = some l) :
    ∀ {ms : List Int}, m ∈ ms → l.hlReferences ⊆ hlReferenceUnion P ms
  | [], h => absurd h List.not_mem_nil
  | n :: ns, h => by
      intro z hz
      rw [hlReferenceUnion, ISet.mem_sUnion]
      by_cases e : m = n
      · subst e
        refine ⟨l.hlReferences, ?_, hz⟩
        unfold hlMapFilter; simp [hlReferencesAt, lookup]
      · have rest := hlReferences_subset_referenceUnion lookup ((List.mem_cons.1 h).resolve_left e) z hz
        rw [hlReferenceUnion, ISet.mem_sUnion] at rest
        obtain ⟨s, hs, hzs⟩ := rest
        refine ⟨s, ?_, hzs⟩
        unfold hlMapFilter
        cases hlReferencesAt P n with
        | none => exact hs
        | some t => exact List.mem_cons_of_mem _ hs

theorem hlEqualityFormula_some {f : HlFormula} {t u : HlTerm} (h : hlEqualityFormula f = some (t, u)) :
    f = HlFormula.eq t u := by
  unfold hlEqualityFormula at h
  split at h
  · rename_i P t' u'
    split at h
    · rename_i e; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rw [e]
    · simp at h
  · simp at h

theorem hlExcludedMiddle_sound (M : HlInterp α) (asg : HlName → α) {p : HlFormula}
    (h : hlExcludedMiddle p = true) : hlSatisfies M asg p := by
  unfold hlExcludedMiddle at h
  split at h
  · rename_i q r; simp only [decide_eq_true_eq] at h; subst h; exact Classical.em _
  · rename_i q r _; simp only [decide_eq_true_eq] at h; subst h; exact (Classical.em _).symm
  · simp at h

/-! ## Every accepted checker rule preserves truth -/

theorem hlRuleOK_sound {P : HlProof} {l : HlLine} {M : HlInterp α} {asg : HlName → α}
    (correct : hlCorrect P = true) (dependency_closed : hlDependencyClosed P = true)
    (standard : hlStandardInterpretation M)
    (current_lookup : hlLookupLine P l.hlLineNumber = some l) (rule_ok : hlRuleOK P l = true)
    (deps : hlDependenciesTrue P M asg l.hlReferences)
    (cited : ∀ (m : Int) (lm : HlLine) (N : HlInterp α), m ∈ hlCitedLines l.hlJustification →
      hlLookupLine P m = some lm → hlStandardInterpretation N →
      hlDependenciesTrue P N asg lm.hlReferences → hlSatisfies N asg lm.hlFormula) :
    hlSatisfies M asg l.hlFormula := by
  have closed : ∀ {k : Int} {lk : HlLine}, hlLookupLine P k = some lk →
      ∀ n ∈ lk.hlReferences, ∃ a ∈ P, a.hlJustification = .assumption ∧ a.hlLineNumber = n :=
    fun hk => hlDependencyClosedD dependency_closed (hlLookupLine_in_set hk)
  cases hj : l.hlJustification with
  | assumption =>
      simp only [hlRuleOK, hj, decide_eq_true_eq] at rule_ok
      have := deps l.hlLineNumber (by rw [rule_ok]; simp)
      rw [current_lookup] at this; exact this.2
  | mp m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      generalize hf : lm.hlFormula = f at rule_ok
      cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨e1, e2, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
      rw [hf] at t1; rw [e1] at t2; rw [e2]; exact t1 t2
  | mt m n =>
      simp only [hlRuleOK, hj] at rule_ok
      generalize hphi : l.hlFormula = φ at rule_ok ⊢
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      cases φ <;> simp only [Bool.false_eq_true] at rule_ok
      generalize hf : lm.hlFormula = f at rule_ok
      generalize hg : ln.hlFormula = g at rule_ok
      cases f <;> cases g <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨rfl, rfl, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
      rw [hf] at t1; rw [hg] at t2
      exact fun hp => t2 (t1 hp)
  | dn m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      rename_i lm
      obtain ⟨e, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      rcases e with e | e
      · rw [e] at t; exact Classical.not_not.1 t
      · rw [e]; exact fun h => h t
  | cp a c =>
      simp only [hlRuleOK, hj] at rule_ok
      cases ha : hlLookupLine P a <;> cases hc : hlLookupLine P c <;>
        simp only [ha, hc, Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      rename_i la lc
      obtain ⟨asm, e, hG⟩ := rule_ok
      rw [e]
      intro hA
      rw [hG] at deps
      have dl := hlDependenciesTrue_restore deps (by rw [← hlLookupLine_number ha] at ha; exact ha) asm hA
      exact cited c lc M (by simp [hj, hlCitedLines]) hc standard dl
  | andIntro m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      rename_i lm ln
      obtain ⟨e, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
      rcases e with e | e <;> rw [e]
      · exact ⟨t1, t2⟩
      · exact ⟨t2, t1⟩
  | andElim m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true] at rule_ok
      rename_i lm
      generalize hf : lm.hlFormula = f at rule_ok
      cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨e, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      rw [hf] at t
      rcases e with e | e <;> rw [e]
      · exact t.1
      · exact t.2
  | orIntro m =>
      simp only [hlRuleOK, hj] at rule_ok
      generalize hphi : l.hlFormula = φ at rule_ok ⊢
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true] at rule_ok
      rename_i lm
      cases φ <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨e, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      rcases e with e | e <;> rw [e] at t
      · exact Or.inl t
      · exact Or.inr t
  | orElim d a1 c1 a2 c2 =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hd : hlLookupLine P d <;> cases ha1 : hlLookupLine P a1 <;> cases hc1 : hlLookupLine P c1 <;>
        cases ha2 : hlLookupLine P a2 <;> cases hc2 : hlLookupLine P c2 <;>
        simp only [hd, ha1, hc1, ha2, hc2, Bool.false_eq_true] at rule_ok
      rename_i ld la1 lc1 la2 lc2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨⟨⟨asm1, asm2, e1, e2⟩, disj⟩, hG⟩ := rule_ok
      generalize hf : ld.hlFormula = f at disj
      cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at disj
      rename_i p q
      rw [hG] at deps
      obtain ⟨d12, dc2⟩ := hlDependenciesTrue_union deps
      obtain ⟨dd, dc1⟩ := hlDependenciesTrue_union d12
      have td := cited d ld M (by simp [hj, hlCitedLines]) hd standard dd
      rw [hf] at td
      have br1 : hlSatisfies M asg la1.hlFormula → hlSatisfies M asg l.hlFormula := fun hA => by
        have dl := hlDependenciesTrue_restore dc1 (by rw [← hlLookupLine_number ha1] at ha1; exact ha1) asm1 hA
        rw [← e1]; exact cited c1 lc1 M (by simp [hj, hlCitedLines]) hc1 standard dl
      have br2 : hlSatisfies M asg la2.hlFormula → hlSatisfies M asg l.hlFormula := fun hA => by
        have dl := hlDependenciesTrue_restore dc2 (by rw [← hlLookupLine_number ha2] at ha2; exact ha2) asm2 hA
        rw [← e2]; exact cited c2 lc2 M (by simp [hj, hlCitedLines]) hc2 standard dl
      rcases disj with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rw [f1] at br1 <;> rw [f2] at br2
      · exact td.elim br1 br2
      · exact td.elim br2 br1
  | raa a c =>
      simp only [hlRuleOK, hj] at rule_ok
      cases ha : hlLookupLine P a <;> cases hc : hlLookupLine P c <;>
        simp only [ha, hc, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at rule_ok
      rename_i la lc
      obtain ⟨⟨⟨asm, e⟩, contra⟩, hG⟩ := rule_ok
      rw [e]
      intro hA
      rw [hG] at deps
      have dl := hlDependenciesTrue_restore deps (by rw [← hlLookupLine_number ha] at ha; exact ha) asm hA
      exact hl_contradiction_false M asg contra (cited c lc M (by simp [hj, hlCitedLines]) hc standard dl)
  | forallElim m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true] at rule_ok
      rename_i lm
      cases hk : hlEliminationCount (hlCollectForalls lm.hlFormula).1 (hlCollectForalls l.hlFormula).1 <;>
        simp only [hk, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨inf, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      exact hlForallElimination_sound standard rfl rfl hk inf t
  | existsIntro m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.any_eq_true, List.mem_range] at rule_ok
      rename_i lm
      obtain ⟨⟨-, k, hk, inf⟩, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      exact hlExistentialIntroduction_sound standard rfl (by omega) inf t
  | forallIntro m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true, Bool.and_eq_true] at rule_ok
      rename_i lm
      obtain ⟨⟨-, rest⟩, hG⟩ := rule_ok
      simp only [decide_eq_true_eq] at hG
      obtain ⟨t, ht, ha⟩ := List.any_eq_true.1 rest
      obtain ⟨cs, hinf, abs, fr⟩ := hlForallAttempt_spec ha (by rw [List.mem_range'_1] at ht; omega)
      have lclosed := closed hm
      have fiff := fun (N : HlInterp α) => hlDependenciesTrue_assumption_formulas (M := N) (asg := asg) correct lclosed
      refine hlForallIntroduction_sound standard
        (by rw [hlPrefixForalls_take_drop, hlCollectForalls_rebuild]) hinf rfl abs ?_ ?_ ((fiff M).1 (hG ▸ deps))
      · intro xc hxc p hp hc
        exact fr xc hxc ((hlAssumptionFormulas_constants P lm.hlReferences xc.2).1 ⟨p, hp, hc⟩)
      · intro N Nstd Nf
        exact cited m lm N (by simp [hj, hlCitedLines]) hm Nstd ((fiff N).2 Nf)
  | existsElim m a c =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases ha : hlLookupLine P a <;> cases hc : hlLookupLine P c <;>
        simp only [hm, ha, hc, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at rule_ok
      rename_i lm la lc
      obtain ⟨⟨-, asm⟩, rest⟩ := rule_ok
      cases hk : hlEliminationCount (hlCollectExists lm.hlFormula).1 (hlCollectExists la.hlFormula).1 <;>
        simp only [hk, Bool.false_eq_true] at rest
      rename_i k
      cases hinf : hlInferWitnessConstsK (hlCollectExists lm.hlFormula).1
          (hlPrefixExists (hlCollectExists la.hlFormula).1 (hlCollectExists lm.hlFormula).2) k la.hlFormula <;>
        simp only [hinf, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at rest
      rename_i cs
      obtain ⟨⟨abs, fr⟩, e, hG⟩ := rest
      rw [hG] at deps
      obtain ⟨dm, ddelta⟩ := hlDependenciesTrue_union deps
      have src := cited m lm M (by simp [hj, hlCitedLines]) hm standard dm
      have dclosed : ∀ n ∈ lc.hlReferences.erase la.hlLineNumber,
          ∃ b ∈ P, b.hlJustification = .assumption ∧ b.hlLineNumber = n :=
        fun n hn => closed hc n (ISet.mem_erase.1 hn).1
      have fiff := fun (N : HlInterp α) => hlDependenciesTrue_assumption_formulas (M := N) (asg := asg) correct dclosed
      rw [e]
      refine hlExistentialElimination_sound standard rfl hk hinf rfl abs ?_ ?_ src ?_ ((fiff M).1 ddelta)
      · intro xc hxc; exact (fr xc hxc).1
      · intro xc hxc p hp hcp
        exact (fr xc hxc).2 (hlAssumptionConstants_subset_referenced P _ _
          ((hlAssumptionFormulas_constants P _ xc.2).1 ⟨p, hp, hcp⟩))
      · intro N Nstd Nf hA
        have dl := hlDependenciesTrue_restore ((fiff N).2 Nf)
          (by rw [← hlLookupLine_number ha] at ha; exact ha) asm hA
        exact cited c lc N (by simp [hj, hlCitedLines]) hc Nstd dl
  | eqIntro =>
      simp only [hlRuleOK, hj] at rule_ok
      generalize hphi : l.hlFormula = φ at rule_ok ⊢
      split at rule_ok
      · rename_i E a b
        simp only [decide_eq_true_eq] at rule_ok
        obtain ⟨rfl, rfl, -⟩ := rule_ok
        exact hl_equality_introduction_sound standard.2.2 asg a
      · simp at rule_ok
  | eqElim m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      split at rule_ok
      · rename_i a b heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at rule_ok
        obtain ⟨rep, hG⟩ := rule_ok
        rw [hG] at deps
        have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
        have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
        rw [hlEqualityFormula_some heq] at t2
        exact hlEqualityElimination_sound standard.2.2 t2 t1 rep
      · simp at rule_ok
  | lem =>
      simp only [hlRuleOK, hj] at rule_ok
      exact hlExcludedMiddle_sound M asg rule_ok
  | propTaut ms =>
      simp only [hlRuleOK, hj, Bool.and_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨⟨-, cons⟩, hG⟩ := rule_ok
      refine hlPropositionalConsequence_sound cons (hlMapFilter_formulas_true fun k hk lk hlk => ?_)
      have sub := hlReferences_subset_referenceUnion hlk hk
      exact cited k lk M (by simp [hj, hlCitedLines, hk]) hlk standard
        (hlDependenciesTrue_mono sub (hG ▸ deps))
  | iffIntro m n =>
      simp only [hlRuleOK, hj] at rule_ok
      generalize hphi : l.hlFormula = φ at rule_ok ⊢
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      cases φ <;> simp only [Bool.false_eq_true] at rule_ok
      generalize hf : lm.hlFormula = f at rule_ok
      generalize hg : ln.hlFormula = g at rule_ok
      cases f <;> cases g <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨rfl, rfl, e, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
      rw [hf] at t1; rw [hg] at t2
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t1, t2⟩
      · exact ⟨t2, t1⟩
  | iffElim m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      generalize hf : lm.hlFormula = f at rule_ok
      cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨e, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrue_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrue_union deps).2
      rw [hf] at t1
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at t2 <;> rw [e2]
      · exact t1.1 t2
      · exact t1.2 t2
  | qn m =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> simp only [hm, Bool.false_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at rule_ok
      rename_i lm
      obtain ⟨eqv, hG⟩ := rule_ok
      have t := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hG ▸ deps)
      exact (hlQuantifierNegationEquivalent_sound M asg eqv).1 t

/-! ## Soundness of a verified Lemmon proof -/

theorem hlVerifiedCorrect_line_sound {P : HlProof} (verified : hlVerifiedCorrect P) :
    ∀ (k : Nat) (n : Int) (l : HlLine) (N : HlInterp α) (val : HlName → α), n.toNat = k →
      hlLookupLine P n = some l → hlStandardInterpretation N →
      hlDependenciesTrue P N val l.hlReferences → hlSatisfies N val l.hlFormula := by
  obtain ⟨correct, dependency_closed, canonical⟩ := verified
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n l N val hk lookup Nstd deps
    have m := hlLookupLine_in_set lookup
    have ok := List.all_eq_true.1 correct l m
    simp only [hlLineOK, Bool.and_eq_true] at ok
    obtain ⟨st, rule_ok⟩ := ok
    have num := hlLookupLine_number lookup
    refine hlRuleOK_sound correct dependency_closed Nstd (num ▸ lookup) rule_ok deps ?_
    intro c lc N' hc hlc N'std cdeps
    simp only [hlStructureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at st
    have lt := st.2 c hc
    have pos := hlCanonicalOrder_positive canonical hlc
    exact ih c.toNat (by omega) c lc N' val rfl hlc N'std cdeps

theorem hlOpenPremises_as_assumption_formulas {P : HlProof} (ne : P ≠ []) :
    hlOpenPremises P = hlAssumptionFormulas P (P.getLast ne).hlReferences := by
  simp [hlOpenPremises, hlAssumptionFormulas, List.getLast?_eq_getLast ne]

/-- Soundness of the exact HL checker: a verified HL proof's conclusion holds in every
standard interpretation where its open premises hold. -/
theorem hlVerifiedCorrect_sound {P : HlProof} {M : HlInterp α} {asg : HlName → α} {goal : HlFormula}
    (verified : hlVerifiedCorrect P) (standard : hlStandardInterpretation M)
    (conclusion : hlConclusion P = some goal)
    (premises_true : ∀ p ∈ hlOpenPremises P, hlSatisfies M asg p) : hlSatisfies M asg goal := by
  have ne : P ≠ [] := by rintro rfl; simp [hlConclusion] at conclusion
  have lm := List.getLast_mem ne
  have lookup := hlCorrect_lookup_self verified.1 lm
  have lclosed := hlDependencyClosedD verified.2.1 lm
  rw [hlOpenPremises_as_assumption_formulas ne] at premises_true
  have ldeps := (hlDependenciesTrue_assumption_formulas (M := M) (asg := asg) verified.1 lclosed).2 premises_true
  have := hlVerifiedCorrect_line_sound verified _ _ _ M asg rfl lookup standard ldeps
  simp only [hlConclusion, List.getLast?_eq_getLast ne, Option.map_some, Option.some.injEq] at conclusion
  rw [← conclusion]; exact this

end LF
