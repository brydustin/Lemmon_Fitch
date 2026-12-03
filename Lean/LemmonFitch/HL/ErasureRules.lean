/-
Port of LF_HLW_Erasure.thy, part 3: rule correctness of the erased emitted proof.  Every line
the emitter writes passes `hlRuleOK` in any proof `Q` whose lines agree with the emitted items.
-/
import LemmonFitch.HL.ErasureDeps

namespace LF
open HlLine

def hlFormCtx (Q : HlProof) (env : HlLayoutEnvironment) (d : HlDerivation) : Prop :=
  ∀ nf ∈ hlOpenAssumptions d, hlLookF Q (hlEnvironmentLine env nf.1) = some nf.2

def hlEmitCtx (Q : HlProof) (env : HlLayoutEnvironment) (k : Int) (d : HlDerivation) : Prop :=
  hlDepsCtx Q env k d ∧ hlFormCtx Q env d

/-- The items agree with `Q`: formulas, translated rules, and dependency sets. -/
def hlItemsCtx (Q : HlProof) (items : HlFitchProof) : Prop :=
  (∀ t ∈ hlFlattenFitch items, hlLookF Q t.1 = some t.2.1) ∧
  (∀ t ∈ hlFlattenFitch items, ∀ l, hlLookupLine Q t.1 = some l → l.hlJustification = hlToLemmonRule t.2.2) ∧
  hlItemsDeps Q items

/-- Every line of `Q` the items name passes the rule check. -/
def hlItemsOK (Q : HlProof) (items : HlFitchProof) : Prop :=
  ∀ t ∈ hlFlattenFitch items, ∀ l, hlLookupLine Q t.1 = some l → hlRuleOK Q l = true

theorem hlEmitCtx_sub {Q : HlProof} {env : HlLayoutEnvironment} {k j : Int} {d e : HlDerivation}
    (h : hlEmitCtx Q env k d) (s : ∀ nf ∈ hlOpenAssumptions e, nf ∈ hlOpenAssumptions d) (le : k ≤ j) :
    hlEmitCtx Q env j e :=
  ⟨hlDepsCtx_sub h.1 s le, fun nf hnf => h.2 nf (s nf hnf)⟩

theorem hlItemsCtx_append {Q : HlProof} {F G : HlFitchProof} :
    hlItemsCtx Q (F ++ G) ↔ hlItemsCtx Q F ∧ hlItemsCtx Q G := by
  simp only [hlItemsCtx, hlItemsDeps_append, hlFlattenFitch_append, List.mem_append]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨fun t h => a t (.inl h), fun t h => b t (.inl h), c⟩, ⟨fun t h => a t (.inr h), fun t h => b t (.inr h), d⟩⟩
  · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩
    exact ⟨fun t h => h.elim (a t) (a' t), fun t h => h.elim (b t) (b' t), c, c'⟩

theorem hlItemsOK_append {Q : HlProof} {F G : HlFitchProof} :
    hlItemsOK Q (F ++ G) ↔ hlItemsOK Q F ∧ hlItemsOK Q G := by
  simp only [hlItemsOK, hlFlattenFitch_append, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩, fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

theorem hlLookF_some {Q : HlProof} {k : Int} {f : HlFormula} (h : hlLookF Q k = some f) :
    ∃ lk, hlLookupLine Q k = some lk ∧ lk.hlFormula = f ∧ hlRefsF Q k = lk.hlReferences := by
  unfold hlLookF at h
  obtain ⟨lk, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨lk, hl, rfl, by simp [hlRefsF, hl]⟩

/-- What a single emitted line says about the line of `Q` with its number. -/
theorem hlItemsCtx_line {Q : HlProof} {m : Int} {p : HlFormula} {r : HlFRule} {l : HlLine}
    (h : hlItemsCtx Q [.line m p r]) (hl : hlLookupLine Q m = some l) :
    l.hlFormula = p ∧ l.hlJustification = hlToLemmonRule r ∧
      l.hlReferences = hlFitchDependenciesOf (hlRefsF Q) r m := by
  have mem : (m, p, r) ∈ hlFlattenFitch [.line m p r] := by simp
  have f := h.1 _ mem
  simp only [hlLookF, hl, Option.map_some, Option.some.injEq] at f
  refine ⟨f, h.2.1 _ mem l hl, ?_⟩
  have := h.2.2 _ mem
  simp only [hlRefsF, hl] at this
  exact this

theorem hlItemsCtx_sub {Q : HlProof} {a : Int} {p : HlFormula} {body : HlFitchProof}
    (h : hlItemsCtx Q [.sub a p body]) :
    (∃ la, hlLookupLine Q a = some la ∧ la.hlFormula = p ∧ la.hlJustification = .assumption ∧
      la.hlLineNumber = a ∧ la.hlReferences = ISet.single a) ∧ hlItemsCtx Q body := by
  have mem : (a, p, HlFRule.assume) ∈ hlFlattenFitch [.sub a p body] := by simp
  obtain ⟨la, hl, f, r⟩ := hlLookF_some (h.1 _ mem)
  have dep := h.2.2 _ mem
  simp only [hlFitchDependenciesOf, r] at dep
  refine ⟨⟨la, hl, f, h.2.1 _ mem la hl, (hlLookupLine_SomeD hl).2, dep⟩, ?_, ?_, ?_⟩
  · exact fun t ht => h.1 t (by simp [ht])
  · exact fun t ht => h.2.1 t (by simp [ht])
  · exact fun t ht => h.2.2 t (by simp [ht])

theorem hlItemsOK_sub {Q : HlProof} {a : Int} {p : HlFormula} {body : HlFitchProof}
    (head : ∀ l, hlLookupLine Q a = some l → hlRuleOK Q l = true) (hb : hlItemsOK Q body) :
    hlItemsOK Q [.sub a p body] := by
  intro t ht
  simp only [hlFlattenFitch_sub, show hlFlattenFitch [] = [] from rfl, List.append_nil, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact head
  · exact hb t ht

theorem hlItemsOK_line {Q : HlProof} {m : Int} {p : HlFormula} {r : HlFRule}
    (h : ∀ l, hlLookupLine Q m = some l → hlRuleOK Q l = true) : hlItemsOK Q [.line m p r] := by
  intro t ht
  simp only [hlFlattenFitch_line, show hlFlattenFitch [] = [] from rfl, List.mem_singleton] at ht
  subst ht; exact h

/-! ## The closed box -/

theorem hlCloseBox_ctx {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlItemsCtx Q (hlCloseBox a bf bi bl n1).1) : hlItemsCtx Q bi := by
  unfold hlCloseBox at h
  split at h
  · rename_i c; rw [c.1]; simp [hlItemsCtx, hlItemsDeps, hlFlattenFitch]
  · exact h

theorem hlCloseBox_form {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlItemsCtx Q (hlCloseBox a bf bi bl n1).1) (hb : hlLookF Q bl = some bf) :
    hlLookF Q (hlCloseBox a bf bi bl n1).2.1 = some bf := by
  unfold hlCloseBox at h ⊢
  split at h
  · rename_i c; rw [ite_pos' c]
    exact h.1 (n1, bf, .reit bl) (by simp [hlFlattenFitch_line, show hlFlattenFitch [] = [] from rfl])
  · rename_i c; rw [ite_neg' c]; exact hb

theorem hlPropositionalConsequence_self (p : HlFormula) : hlPropositionalConsequence [p] p = true := by
  rw [hlPropositionalConsequence_valuations]; intro v h; simpa using h

theorem hlCloseBox_ok {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlItemsCtx Q (hlCloseBox a bf bi bl n1).1) (inner : hlItemsOK Q bi) (hb : hlLookF Q bl = some bf) :
    hlItemsOK Q (hlCloseBox a bf bi bl n1).1 := by
  unfold hlCloseBox at h ⊢
  split at h
  · rename_i c
    rw [ite_pos' c]
    obtain ⟨lb, hlb, fb, rb⟩ := hlLookF_some hb
    apply hlItemsOK_line
    intro l hl
    obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line h hl
    obtain ⟨n, f, j, G⟩ := l
    simp only [hlToLemmonRule] at fl jl rl
    subst fl jl
    have u : G = hlReferenceUnion Q [bl] := by
      rw [rl]; ext x
      simp [hlFitchDependenciesOf, hlFitchCitedLines, hlReferenceUnion, hlMapFilter, hlReferencesAt, hlb, rb]
    simp [hlRuleOK, hlb, hlMapFilter, hlFormulaAt, fb, hlPropositionalConsequence_self, u]
  · rename_i c; rw [ite_neg' c]; exact inner

/-! ## Bridges from the derivation's local check to `hlRuleOK`

Each turns the derivation-side check of one rule, and the lines the emitter cites, into the
Lemmon-side branch of `hlRuleOK`. -/

section Bridges
variable {Q : HlProof} {l lk lk2 : HlLine} {k k2 : Int} {phi : HlFormula} {e e2 : HlDerivation}

set_option hygiene false in
local macro "bridge1" : tactic => `(tactic| (
  obtain ⟨n, f, j, G⟩ := l
  simp only [hlToLemmonRule] at fl jl rl
  subst fl jl rl
  simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [hlRuleOK, hk, fk]
  first
    | (simp [ok.2]; done)
    | (have h2 := ok.2; simp only [hlForallElimStep] at h2
       generalize hlEliminationCount _ _ = c at *
       cases c <;> simp_all)
    | (have h2 := ok.2; unfold hlExistsIntroStep at h2; simpa [List.any_eq_true] using h2)
    | (have h2 := ok.2; cases f <;> simp_all <;> done)
    | (have h2 := ok.2; generalize e.formula = g at *; cases g <;> simp_all <;> done)))

theorem hlRuleOK_dn' (ok : hlRuleOK' phi (.dn e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.dn k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1
theorem hlRuleOK_andE' (ok : hlRuleOK' phi (.andE e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.andE k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1
theorem hlRuleOK_orI' (ok : hlRuleOK' phi (.orI e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.orI k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1
theorem hlRuleOK_forallE' (ok : hlRuleOK' phi (.forallE e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.forallE k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1
theorem hlRuleOK_existsI' (ok : hlRuleOK' phi (.existsI e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.existsI k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1
theorem hlRuleOK_qn' (ok : hlRuleOK' phi (.qn e) = true) (hk : hlLookupLine Q k = some lk)
    (fk : lk.hlFormula = e.formula) (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.qn k))
    (rl : l.hlReferences = lk.hlReferences) : hlRuleOK Q l = true := by bridge1

set_option hygiene false in
local macro "bridge2" : tactic => `(tactic| (
  obtain ⟨n, f, j, G⟩ := l
  simp only [hlToLemmonRule] at fl jl rl
  subst fl jl rl
  simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [hlRuleOK, hk, hk2, fk, fk2]
  first
    | (simp [ok.2]; done)
    | (simp [ok.2, ok.1.2]; done)
    | (have h2 := ok.2
       generalize e.formula = g1 at *
       generalize e2.formula = g2 at *
       split at h2 <;> simp_all <;> done)
    | (have h2 := ok.2
       generalize e.formula = g1 at *
       cases g1 <;> simp_all <;> done)
    | (have h2 := ok.2
       generalize hlEqualityFormula e2.formula = c at *
       rcases c with _ | ⟨t1, t2⟩
       · simp at h2
       · cases t1 <;> cases t2 <;> simp_all)))

theorem hlRuleOK_mp' (ok : hlRuleOK' phi (.mp e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.mp k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by bridge2
theorem hlRuleOK_mt' (ok : hlRuleOK' phi (.mt e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.mt k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by bridge2
theorem hlRuleOK_andI' (ok : hlRuleOK' phi (.andI e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.andI k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by bridge2
theorem hlRuleOK_eqE' (ok : hlRuleOK' phi (.eqE e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.eqE k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by bridge2
theorem hlRuleOK_iffI' (ok : hlRuleOK' phi (.iffI e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.iffI k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by
  obtain ⟨n, f, j, G⟩ := l
  simp only [hlToLemmonRule] at fl jl rl
  subst fl jl rl
  simp only [hlRuleOK', Bool.and_eq_true] at ok
  simp only [hlRuleOK, hk, hk2]
  have h2 := ok.2
  rw [← fk, ← fk2] at h2
  split at h2
  · rename_i h_a h_b
    simp only [h_a, h_b]; simpa using h2
  · simp at h2
theorem hlRuleOK_iffE' (ok : hlRuleOK' phi (.iffE e e2) = true) (hk : hlLookupLine Q k = some lk)
    (hk2 : hlLookupLine Q k2 = some lk2) (fk : lk.hlFormula = e.formula) (fk2 : lk2.hlFormula = e2.formula)
    (fl : l.hlFormula = phi) (jl : l.hlJustification = hlToLemmonRule (.iffE k k2))
    (rl : l.hlReferences = lk.hlReferences ∪ lk2.hlReferences) : hlRuleOK Q l = true := by bridge2

end Bridges

theorem hlRuleOK_EqIntro {P : HlProof} {l : HlLine} {a : HlName} (hj : l.hlJustification = .eqIntro)
    (hf : l.hlFormula = .pred "=" [.const a, .const a]) (hr : l.hlReferences = ∅) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, hf, hr]

theorem hlEqIntro_shape {f : HlFormula} (h : hlRuleOK' f .eqI = true) : ∃ a, f = .pred "=" [.const a, .const a] := by
  simp only [hlRuleOK'] at h
  split at h
  · rename_i E a b; simp only [decide_eq_true_eq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨a, rfl⟩
  · cases h

theorem hlRuleOK_PropTaut {P : HlProof} {l : HlLine} {ms : List Int} (hj : l.hlJustification = .propTaut ms)
    (hs : ∀ m ∈ ms, (hlLookupLine P m).isSome = true)
    (hc : hlPropositionalConsequence (hlMapFilter (hlFormulaAt P) ms) l.hlFormula = true)
    (hr : l.hlReferences = hlReferenceUnion P ms) : hlRuleOK P l = true := by
  simp only [hlRuleOK, hj, hc, hr, Bool.and_eq_true, List.all_eq_true, decide_true, and_true]
  exact hs

/-- The eigenconstant bridge: the assumption lines an emitted line depends on carry the open
assumption formulas of its subderivation. -/
theorem hlAssumptionConstants_envImage {Q : HlProof} {env : HlLayoutEnvironment} {e : HlDerivation}
    (nd : (Q.map hlLineNumber).Nodup) (envF : hlFormCtx Q env e) :
    ∀ c ∈ hlAssumptionConstants Q (hlEnvImage env e), c ∈ hlConstantsInScope (hlOpenFormulas e) := by
  intro c hc
  simp only [hlAssumptionConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Function.comp_def] at hc
  obtain ⟨l, ⟨hl, hn, -⟩, cc⟩ := hc
  obtain ⟨nf, hnf, num⟩ := mem_hlEnvImage.1 hn
  have look := envF nf hnf
  rw [num, hlLookF, hlLookupLine_self nd hl] at look
  simp only [Option.map_some, Option.some.injEq] at look
  simp only [hlConstantsInScope, hlOpenFormulas, List.mem_flatMap, List.mem_map]
  exact ⟨nf.2, ⟨nf, hnf, rfl⟩, look ▸ cc⟩

theorem hlReferencedConstants_image {Q : HlProof} {env : HlLayoutEnvironment} {S : List (Int × HlFormula)}
    (nd : (Q.map hlLineNumber).Nodup) (envF : ∀ nf ∈ S, hlLookF Q (hlEnvironmentLine env nf.1) = some nf.2)
    {D : ISet} (hD : ∀ x, x ∈ D ↔ ∃ nf ∈ S, hlEnvironmentLine env nf.1 = x) :
    ∀ c ∈ hlReferencedConstants Q D, c ∈ hlConstantsInScope (S.map (·.2)) := by
  intro c hc
  simp only [hlReferencedConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Function.comp_def] at hc
  obtain ⟨l, ⟨hl, hn⟩, cc⟩ := hc
  obtain ⟨nf, hnf, num⟩ := (hD _).1 hn
  have look := envF nf hnf
  rw [num, hlLookF, hlLookupLine_self nd hl] at look
  simp only [Option.map_some, Option.some.injEq] at look
  simp only [hlConstantsInScope, List.mem_flatMap, List.mem_map]
  exact ⟨nf.2, ⟨nf, hnf, rfl⟩, look ▸ cc⟩

theorem hlRuleOK_ForallIntro {P : HlProof} {l lm : HlLine} {m : Int} {G : List HlFormula}
    (j : l.hlJustification = .forallIntro m) (lu : hlLookupLine P m = some lm)
    (step : hlForallIntroStep lm.hlFormula l.hlFormula G = true)
    (sub : ∀ c ∈ hlAssumptionConstants P lm.hlReferences, c ∈ hlConstantsInScope G)
    (refs : l.hlReferences = lm.hlReferences) : hlRuleOK P l = true := by
  simp only [hlForallIntroStep, Bool.and_eq_true] at step
  simp only [hlRuleOK, j, lu, refs]
  rw [Bool.and_eq_true]; refine ⟨step.1, ?_⟩
  have h2 := step.2
  split at h2
  · rename_i cs hcs
    rw [hcs]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2 ⊢
    exact ⟨⟨h2.1, fun xc hxc hin => by simpa using h2.2 xc hxc |> fun h => h (sub _ hin)⟩, trivial⟩
  · cases h2

theorem hlRuleOK_ExistsElim {P : HlProof} {l lm la lc : HlLine} {m x c : Int} {G : List HlFormula}
    (j : l.hlJustification = .existsElim m x c) (hm : hlLookupLine P m = some lm)
    (hx : hlLookupLine P x = some la) (hc : hlLookupLine P c = some lc)
    (asm : la.hlJustification = .assumption)
    (step : hlExistsElimStep lm.hlFormula la.hlFormula lc.hlFormula G = true)
    (sub : ∀ w ∈ hlReferencedConstants P (lc.hlReferences.erase la.hlLineNumber), w ∈ hlConstantsInScope G)
    (fm : l.hlFormula = lc.hlFormula)
    (refs : l.hlReferences = lm.hlReferences ∪ lc.hlReferences.erase la.hlLineNumber) : hlRuleOK P l = true := by
  simp only [hlExistsElimStep, Bool.and_eq_true] at step
  simp only [hlRuleOK, j, hm, hx, hc, fm, refs, asm]
  rw [Bool.and_eq_true]; refine ⟨by simpa using step.1, ?_⟩
  have h2 := step.2
  split at h2
  · rename_i k hk
    rw [hk]
    split at h2
    · rename_i cs hcs
      dsimp only
      rw [hcs]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_true] at h2 ⊢
      refine ⟨h2.1, fun w hw => ?_⟩
      have := h2.2 w hw
      exact ⟨this.1, fun hin => this.2 (sub _ hin)⟩
    · cases h2
  · cases h2

/-! ## Emitted fragments -/

theorem hlListOK_mem {e : HlDerivation} : ∀ {ds : List HlDerivation}, hlListOK ds = true → e ∈ ds →
    hlDerivationOK e = true
  | d :: ds, h, he => by
      simp only [hlListOK, Bool.and_eq_true] at h
      rcases List.mem_cons.1 he with rfl | he
      · exact h.1
      · exact hlListOK_mem h.2 he

theorem hlDischargeOK_mem {a : Int} {p : HlFormula} {d : HlDerivation} (h : hlDischargeOK a p d = true)
    {nf : Int × HlFormula} (hnf : nf ∈ hlOpenAssumptions d) (ha : nf.1 = a) : nf.2 = p := by
  simp only [hlDischargeOK, List.all_eq_true, decide_eq_true_eq] at h
  exact h nf hnf ha

theorem hlMapFilter_some {α β : Type} {f : α → Option β} {x : α} {y : β} (h : f x = some y) (xs : List α) :
    hlMapFilter f (x :: xs) = y :: hlMapFilter f xs := by
  simp [hlMapFilter, h]

theorem hlRefs_one {Q : HlProof} {l lk : HlLine} {r : HlFRule} {m k : Int}
    (rl : l.hlReferences = hlFitchDependenciesOf (hlRefsF Q) r m) (hs : hlFitchCitedSubs r = [])
    (hp : r ≠ .premise) (ha : r ≠ .assume) (hc : hlFitchCitedLines r = [k]) (rk : hlRefsF Q k = lk.hlReferences) :
    l.hlReferences = lk.hlReferences := by
  rw [rl, hlFitchDependenciesOf_plain hs hp ha, hc]; ext x; simp [rk]

theorem hlRefs_two {Q : HlProof} {l lk lk2 : HlLine} {r : HlFRule} {m k k2 : Int}
    (rl : l.hlReferences = hlFitchDependenciesOf (hlRefsF Q) r m) (hs : hlFitchCitedSubs r = [])
    (hp : r ≠ .premise) (ha : r ≠ .assume) (hc : hlFitchCitedLines r = [k, k2])
    (rk : hlRefsF Q k = lk.hlReferences) (rk2 : hlRefsF Q k2 = lk2.hlReferences) :
    l.hlReferences = lk.hlReferences ∪ lk2.hlReferences := by
  rw [rl, hlFitchDependenciesOf_plain hs hp ha, hc]; ext x; simp [rk, rk2]

/-- The list traversal behind propositional tautology lines. -/
theorem hlRuleOK_emit_list {Q : HlProof} (emit : Int → Nat → HlDerivation → HlEmitResult)
    (mono : ∀ fi ct e, fi ≤ (emit fi ct e).2.2.1) (cmono : ∀ fi ct e, ct ≤ (emit fi ct e).2.2.2) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
    (∀ e ∈ ds, ∀ fi ct, first ≤ fi → count ≤ ct → hlItemsCtx Q (emit fi ct e).1 →
      hlItemsOK Q (emit fi ct e).1 ∧ hlLookF Q (emit fi ct e).2.1 = some e.formula) →
    hlItemsCtx Q (hlEmitDerivationsUsing emit first count ds).1 →
    hlItemsOK Q (hlEmitDerivationsUsing emit first count ds).1 ∧
      hlMapFilter (hlFormulaAt Q) (hlEmitDerivationsUsing emit first count ds).2.1 = ds.map HlDerivation.formula ∧
      ∀ m ∈ (hlEmitDerivationsUsing emit first count ds).2.1, (hlLookupLine Q m).isSome = true
  | [], _, _, _, _ => ⟨by simp [hlItemsOK, hlEmitDerivationsUsing, hlFlattenFitch], by
      simp [hlEmitDerivationsUsing, hlMapFilter], by simp [hlEmitDerivationsUsing]⟩
  | e :: ds, first, count, each, hi => by
      simp only [hlEmitDerivationsUsing] at hi ⊢
      rw [hlItemsCtx_append] at hi
      rw [hlItemsOK_append]
      have h1 := each e List.mem_cons_self first count (Int.le_refl _) (Nat.le_refl _) hi.1
      have h2 := hlRuleOK_emit_list emit mono cmono ds _ _ (fun e' he' fi ct l1 l2 => each e' (List.mem_cons_of_mem _ he')
        fi ct (Int.le_trans (mono first count e) l1) (Nat.le_trans (cmono first count e) l2)) hi.2
      obtain ⟨lk, hk, fk, -⟩ := hlLookF_some h1.2
      refine ⟨⟨h1.1, h2.1⟩, ?_, ?_⟩
      · rw [hlMapFilter_some (show hlFormulaAt Q _ = some e.formula by simp [hlFormulaAt, hk, fk]), h2.2.1]
        rfl
      · intro m hm
        rcases List.mem_cons.1 hm with rfl | hm
        · simp [hk]
        · exact h2.2.2 m hm

/-- Every open assumption of a box body other than the box's own resolves to a visible,
self-dependent line carrying its formula. -/
def hlBoxCov (Q : HlProof) (env : HlLayoutEnvironment) (a : Int) (body : HlDerivation) : Prop :=
  ∀ nf ∈ hlOpenAssumptions body, nf.1 ≠ a → nf.1 ∈ env.map (·.1) ∧
    hlRefsF Q (hlEnvironmentLine env nf.1) = ISet.single (hlEnvironmentLine env nf.1) ∧
    hlLookF Q (hlEnvironmentLine env nf.1) = some nf.2

/-- A box: its assumption line, its closed body, and the line its citation names. -/
theorem hlBox_ok {Q : HlProof} {fs : List Unit} {base : Nat}
    (IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count, hlDerivationOK e = true →
      hlEmitCtx Q env first e → hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
      HlNamesBelow base count e → hlItemsOK Q (hlEmitDerivationFuel fs base env scope first count e).1)
    {env : HlLayoutEnvironment} {scope : List HlFormula} {k : Int} {cnt : Nat} {a : Int} {af : HlFormula}
    {body : HlDerivation} (sb : hlDerivationSize body < fs.length) (okb : hlDerivationOK body = true)
    (disc : hlDischargeOK a af body = true) (below : hlEnvBelow env k)
    (cov : hlBoxCov Q env a body)
    (nbb : HlNamesBelow base cnt body)
    (hsub : hlItemsCtx Q [.sub k af (hlCloseBox k body.formula
      (hlEmitDerivationFuel fs base ((a, k, af) :: env) scope (k + 1) cnt body).1
      (hlEmitDerivationFuel fs base ((a, k, af) :: env) scope (k + 1) cnt body).2.1
      (hlEmitDerivationFuel fs base ((a, k, af) :: env) scope (k + 1) cnt body).2.2.1).1]) :
    let r := hlEmitDerivationFuel fs base ((a, k, af) :: env) scope (k + 1) cnt body
    let c := hlCloseBox k body.formula r.1 r.2.1 r.2.2.1
    hlItemsOK Q [.sub k af c.1] ∧
      ∃ la lc, hlLookupLine Q k = some la ∧ la.hlFormula = af ∧ la.hlJustification = .assumption ∧
        la.hlLineNumber = k ∧ hlLookupLine Q c.2.1 = some lc ∧ lc.hlFormula = body.formula ∧
        hlRefsF Q c.2.1 = lc.hlReferences ∧
        ∀ x, x ∈ lc.hlReferences.erase k ↔ ∃ nf ∈ hlDropAssumption a (hlOpenAssumptions body),
          hlEnvironmentLine env nf.1 = x := by
  intro r c
  obtain ⟨⟨la, hla, fla, jla, nla, rla⟩, hcb⟩ := hlItemsCtx_sub hsub
  have head : hlRefsF Q k = ISet.single k := by simp [hlRefsF, hla, rla]
  have ctxb : hlEmitCtx Q ((a, k, af) :: env) (k + 1) body := by
    refine ⟨hlDepsCtx_box below (Int.le_refl k) (fun nf h hne => (cov nf h hne).1)
      (fun nf h hne => (cov nf h hne).2.1) head, fun nf hnf => ?_⟩
    simp only [hlEnvironmentLine]
    split
    · rename_i e; rw [hlDischargeOK_mem disc hnf e.symm]; simp [hlLookF, hla, fla]
    · rename_i hne; exact (cov nf hnf (Ne.symm hne)).2.2
  have hbi := hlCloseBox_ctx hcb
  have IHb := IH body sb _ scope (k + 1) cnt okb ctxb hbi nbb
  have blf : hlLookF Q r.2.1 = some body.formula :=
    hlEmitDerivationFuel_returns_formula sb ctxb.2 hbi.1
  have cbOK := hlCloseBox_ok hcb IHb blf
  obtain ⟨lc, hlc, flc, rlc⟩ := hlLookF_some (hlCloseBox_form hcb blf)
  have deps := hlEmitDerivationFuel_deps Q fs base body sb _ scope (k + 1) cnt ctxb.1 hbi.2.2
  have cdeps := (hlCloseBox_deps hcb.2.2).2
  refine ⟨hlItemsOK_sub (fun l hl => ?_) cbOK, la, lc, hla, fla, jla, nla, hlc, flc, rlc, fun x => ?_⟩
  · rw [hla] at hl; cases hl
    exact hlRuleOK_Assumption jla (by rw [rla, nla])
  · rw [← rlc, cdeps, deps]
    exact hlEnvImage_drop below (fun nf h hne => (cov nf h hne).1) x

/-! ## Rule correctness of the emitted proof -/

theorem hlEmitDerivationFuel_ruleOK (Q : HlProof) (nd : (Q.map hlLineNumber).Nodup) {base : Nat} (pos : 0 < base) :
    ∀ (fuel : List Unit) (d : HlDerivation), hlDerivationSize d < fuel.length →
    ∀ (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int) (count : Nat),
    hlDerivationOK d = true → hlEmitCtx Q env first d →
    hlItemsCtx Q (hlEmitDerivationFuel fuel base env scope first count d).1 → HlNamesBelow base count d →
      hlItemsOK Q (hlEmitDerivationFuel fuel base env scope first count d).1
  | [], _, h, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: fs, .mk phi rule, hsz, env, scope, first, count, ok, ctx, hi, nb => by
      have hsz' : hlRuleSize rule < fs.length := by
        simp only [hlDerivationSize, List.length_cons] at hsz; omega
      have IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count, hlDerivationOK e = true →
          hlEmitCtx Q env first e → hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
          HlNamesBelow base count e → hlItemsOK Q (hlEmitDerivationFuel fs base env scope first count e).1 :=
        fun e he => hlEmitDerivationFuel_ruleOK Q nd pos fs e he
      have RV : ∀ env scope first count e, hlDerivationSize e < fs.length → hlFormCtx Q env e →
          hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
          ∃ lk, hlLookupLine Q (hlEmitDerivationFuel fs base env scope first count e).2.1 = some lk ∧
            lk.hlFormula = e.formula ∧
            hlRefsF Q (hlEmitDerivationFuel fs base env scope first count e).2.1 = lk.hlReferences :=
        fun env scope first count e se fc h => hlLookF_some (hlEmitDerivationFuel_returns_formula se fc h.1)
      have NB : ∀ e ∈ hlSubDerivations rule, ∀ ct, count ≤ ct → HlNamesBelow base ct e :=
        fun e he ct le => hlNamesBelow_mono (hlNamesBelow_sub nb (hlDerivationConstants_sub he)) le
      have CL := hlEmitDerivationFuel_count_le fs base
      have SL := hlEmitDerivationFuel_start_le fs base
      have ok' : hlRuleOK' phi rule = true := by simpa only [hlDerivationOK] using ok
      have opn : ∀ nf ∈ hlRuleOpen phi rule, nf ∈ hlOpenAssumptions (.mk phi rule) := fun nf h => by
        simpa [hlOpenAssumptions] using h
      cases rule with
      | assume i | premise i => simp [hlEmitDerivationFuel, hlItemsOK, hlFlattenFitch]
      | eqI =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          refine hlItemsOK_line fun l hl => ?_
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi hl
          obtain ⟨a, ha⟩ := hlEqIntro_shape ok'
          exact hlRuleOK_EqIntro (by simpa [hlToLemmonRule] using jl) (fl.trans ha)
            (by rw [rl]; ext x; simp [hlFitchDependenciesOf, hlFitchCitedLines])
      | lem =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          refine hlItemsOK_line fun l hl => ?_
          obtain ⟨fl, jl, -⟩ := hlItemsCtx_line hi hl
          exact hlRuleOK_LEM (by simpa [hlToLemmonRule] using jl) (by rw [fl]; simpa [hlRuleOK'] using ok')
      | dn e | andE e | orI e | forallE e | existsI e | qn e =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append]
          have se : hlDerivationSize e < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have oke : hlDerivationOK e = true := by
            have h := ok'; simp only [hlRuleOK', Bool.and_eq_true] at h; exact h.1
          have ce : hlEmitCtx Q env first e :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simpa [hlRuleOpen] using h)) (Int.le_refl _)
          have nbe := NB e (by simp [hlSubDerivations]) count (Nat.le_refl _)
          refine ⟨IH e se env scope first count oke ce hi.1 nbe, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨lk, hk, fk, rk⟩ := RV env scope first count e se ce.2 hi.1
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          have rl' := hlRefs_one rl (by simp [hlFitchCitedSubs]) (by simp) (by simp) (by simp [hlFitchCitedLines]) rk
          first
            | exact hlRuleOK_dn' ok' hk fk fl jl rl'
            | exact hlRuleOK_andE' ok' hk fk fl jl rl'
            | exact hlRuleOK_orI' ok' hk fk fl jl rl'
            | exact hlRuleOK_forallE' ok' hk fk fl jl rl'
            | exact hlRuleOK_existsI' ok' hk fk fl jl rl'
            | exact hlRuleOK_qn' ok' hk fk fl jl rl'
      | mp e1 e2 | mt e1 e2 | andI e1 e2 | eqE e1 e2 | iffI e1 e2 | iffE e1 e2 =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [hlItemsOK_append, hlItemsOK_append]
          have s1 : hlDerivationSize e1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize e2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have ok12 : hlDerivationOK e1 = true ∧ hlDerivationOK e2 = true := by
            have h := ok'; simp only [hlRuleOK', Bool.and_eq_true] at h; exact h.1
          have c1 : hlEmitCtx Q env first e1 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (Int.le_refl _)
          have c2 : hlEmitCtx Q env _ e2 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (SL env scope first count e1)
          have n1 := NB e1 (by simp [hlSubDerivations]) count (Nat.le_refl _)
          have n2 := NB e2 (by simp [hlSubDerivations]) _ (CL env scope first count e1)
          refine ⟨⟨IH e1 s1 env scope first count ok12.1 c1 hi.1.1 n1, IH e2 s2 env scope _ _ ok12.2 c2 hi.1.2 n2⟩,
            hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨lk, hk, fk, rk⟩ := RV env scope first count e1 s1 c1.2 hi.1.1
          obtain ⟨lk2, hk2, fk2, rk2⟩ := RV env scope _ _ e2 s2 c2.2 hi.1.2
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          have rl' := hlRefs_two rl (by simp [hlFitchCitedSubs]) (by simp) (by simp) (by simp [hlFitchCitedLines]) rk rk2
          first
            | exact hlRuleOK_mp' ok' hk hk2 fk fk2 fl jl rl'
            | exact hlRuleOK_mt' ok' hk hk2 fk fk2 fl jl rl'
            | exact hlRuleOK_andI' ok' hk hk2 fk fk2 fl jl rl'
            | exact hlRuleOK_eqE' ok' hk hk2 fk fk2 fl jl rl'
            | exact hlRuleOK_iffI' ok' hk hk2 fk fk2 fl jl rl'
            | exact hlRuleOK_iffE' ok' hk hk2 fk fk2 fl jl rl'
      | forallI e =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append]
          have fresh := hlForallRepair_fresh scope ok
          have nophi : ∀ old ∈ hlForallRepairConstants scope phi e, old ∉ hlConstantsInFormula phi :=
            fun old h => (mem_hlForallRepairConstants.1 h).2.1
          have okD : hlDerivationOK (.mk phi (.forallI
              (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2)) = true := by
            have := hlDerivationOK_repair pos count _ _ ok nb (fun o h => (fresh o h).2)
            rwa [hlRepairDerivation_ForallI base count _ e nophi] at this
          simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true] at okD
          have same := hlOpenAssumptions_repair_unchanged (base := base) (count := count)
            (fun o h => (fresh o h).1)
          have se : hlDerivationSize (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2
              < fs.length := by simp only [hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          have ce : hlEmitCtx Q env first (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by rw [same] at h; simpa [hlRuleOpen] using h)) (Int.le_refl _)
          have nbrep := hlNamesBelow_repair base count (hlForallRepairConstants scope phi e) e
            (NB e (by simp [hlSubDerivations]) count (Nat.le_refl _))
          refine ⟨IH _ se env scope first _ okD.1 ce hi.1 nbrep, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨lk, hk, fk, rk⟩ := RV env scope first _ _ se ce.2 hi.1
          have deps := hlEmitDerivationFuel_deps Q fs base _ se env scope first _ ce.1 hi.1.2.2
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          have rl' := hlRefs_one rl (by simp [hlFitchCitedSubs]) (by simp) (by simp) (by simp [hlFitchCitedLines]) rk
          refine hlRuleOK_ForallIntro (by simpa [hlToLemmonRule] using jl) hk (by rw [fk, fl]; exact okD.2)
            (fun c hc => ?_) rl'
          rw [← rk, deps] at hc
          exact hlAssumptionConstants_envImage nd ce.2 c hc
      | cp a af body | raa a af body =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (x y : HlFItem), [x, y] = [x] ++ [y] from fun _ _ => rfl, hlItemsCtx_append] at hi
          rw [show ∀ (x y : HlFItem), [x, y] = [x] ++ [y] from fun _ _ => rfl, hlItemsOK_append]
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at h
          have sb : hlDerivationSize body < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have cov : hlBoxCov Q env a body := fun nf hnf hne =>
            have m := opn nf (by simp [hlRuleOpen, hlDropAssumption, hnf, hne])
            ⟨ctx.1.2.1 nf m, ctx.1.2.2 nf m, ctx.2 nf m⟩
          obtain ⟨okbox, la, lc, hla, fla, jla, nla, hlc, flc, rlc, -⟩ :=
            hlBox_ok IH sb (by first | exact h.1.1.1 | exact h.1.1) (by first | exact h.1.1.2 | exact h.1.2)
              ctx.1.1 cov (NB body (by simp [hlSubDerivations]) count (Nat.le_refl _)) hi.1
          refine ⟨okbox, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          simp only [hlFitchDependenciesOf] at rl
          rw [rlc, ← nla] at rl
          first
            | exact hlRuleOK_CP (by simpa [hlToLemmonRule] using jl) hla hlc jla (by rw [fl, fla, flc]; exact h.2) rl
            | exact hlRuleOK_RAA (by simpa [hlToLemmonRule] using jl) hla hlc jla (by rw [fl, fla]; exact h.1.2)
                (by rw [flc]; exact h.2) rl
      | existsE src a af body =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (F : HlFitchProof) (x y : HlFItem), F ++ [x, y] = F ++ [x] ++ [y] from
            fun _ _ _ => by simp, hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [show ∀ (F : HlFitchProof) (x y : HlFItem), F ++ [x, y] = F ++ [x] ++ [y] from
            fun _ _ _ => by simp, hlItemsOK_append, hlItemsOK_append]
          have fresh := hlExistsRepair_fresh scope ok
          have nophi : ∀ old ∈ hlExistsRepairConstants scope af src phi, old ∉ hlConstantsInFormula phi :=
            fun old h => (mem_hlExistsRepairConstants.1 h).2.2.1
          have nosrc : ∀ old ∈ hlExistsRepairConstants scope af src phi, old ∉ hlConstantsInFormula src.formula :=
            fun old h => (mem_hlExistsRepairConstants.1 h).2.1
          have le0 := CL env scope first count src
          have okD := hlDerivationOK_repair pos _ _ _ ok (hlNamesBelow_mono nb le0) (fun o h => (fresh o h).2)
          rw [hlRepairDerivation_ExistsE base _ _ src body af nophi] at okD
          simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at okD
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true] at h
          have fsrc := hlDerivationFormula_repair_absent (base := base)
            (count := (hlEmitDerivationFuel fs base env scope first count src).2.2.2) nosrc
          have sameB := hlDropAssumption_repair (base := base)
            (count := (hlEmitDerivationFuel fs base env scope first count src).2.2.2) (a := a)
            (fun o h => (fresh o h).1)
          have ss : hlDerivationSize src < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have sb : hlDerivationSize (hlRepairDerivation base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
              (hlExistsRepairConstants scope af src phi) body).2.2 < fs.length := by
            simp only [hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          have cs : hlEmitCtx Q env first src :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (Int.le_refl _)
          have below0 := hlEnvBelow_mono ctx.1.1 (SL env scope first count src)
          have inD : ∀ nf ∈ hlOpenAssumptions (hlRepairDerivation base
              (hlEmitDerivationFuel fs base env scope first count src).2.2.2
              (hlExistsRepairConstants scope af src phi) body).2.2, nf.1 ≠ a →
              nf ∈ hlOpenAssumptions (.mk phi (.existsE src a af body)) := fun nf hnf hne => by
            have : nf ∈ hlDropAssumption a (hlOpenAssumptions body) := by
              rw [← sameB]; simp [hlDropAssumption, hnf, hne]
            exact opn nf (by simp only [hlRuleOpen, List.mem_append]; exact .inr this)
          have cov : hlBoxCov Q env a (hlRepairDerivation base
              (hlEmitDerivationFuel fs base env scope first count src).2.2.2
              (hlExistsRepairConstants scope af src phi) body).2.2 := fun nf hnf hne =>
            have m := inD nf hnf hne
            ⟨ctx.1.2.1 nf m, ctx.1.2.2 nf m, ctx.2 nf m⟩
          have nbrb := hlNamesBelow_repair base _ (hlExistsRepairConstants scope af src phi) body
            (NB body (by simp [hlSubDerivations]) _ le0)
          obtain ⟨okbox, la, lc, hla, fla, jla, nla, hlc, flc, rlc, drop⟩ :=
            hlBox_ok IH sb okD.1.1.1.2 okD.1.1.2 below0 cov nbrb hi.1.2
          have IH0 := IH src ss env scope first count h.1.1.1.1 cs hi.1.1
            (NB src (by simp [hlSubDerivations]) count (Nat.le_refl _))
          refine ⟨⟨IH0, okbox⟩, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨lm, hm, fm, rm⟩ := RV env scope first count src ss cs.2 hi.1.1
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          simp only [hlFitchDependenciesOf] at rl
          rw [rm, rlc, ← nla] at rl
          refine hlRuleOK_ExistsElim (by simpa [hlToLemmonRule] using jl) hm hla hlc jla
            (G := (hlDropAssumption a (hlOpenAssumptions (hlRepairDerivation base
              (hlEmitDerivationFuel fs base env scope first count src).2.2.2
              (hlExistsRepairConstants scope af src phi) body).2.2)).map (·.2))
            (by rw [fm, fla, flc, okD.1.2, ← fsrc]; exact okD.2) (fun w hw => ?_) (by rw [fl, flc, okD.1.2]) rl
          rw [nla] at hw
          exact hlReferencedConstants_image nd
            (fun nf hnf => by
              simp only [hlDropAssumption, List.mem_filter, decide_eq_true_eq] at hnf
              exact (cov nf hnf.1 hnf.2).2.2) drop w hw
      | orE d0 a1 f1 b1 a2 f2 b2 =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (F : HlFitchProof) (x y z : HlFItem), F ++ [x, y, z] = F ++ [x] ++ [y] ++ [z] from
            fun _ _ _ _ => by simp, hlItemsCtx_append, hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [show ∀ (F : HlFitchProof) (x y z : HlFItem), F ++ [x, y, z] = F ++ [x] ++ [y] ++ [z] from
            fun _ _ _ _ => by simp, hlItemsOK_append, hlItemsOK_append, hlItemsOK_append]
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at h
          have s0 : hlDerivationSize d0 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s1 : hlDerivationSize b1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize b2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have c0 : hlEmitCtx Q env first d0 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (Int.le_refl _)
          have le0 := CL env scope first count d0
          have cov1 : hlBoxCov Q env a1 b1 := fun nf hnf hne =>
            have m := opn nf (by simp [hlRuleOpen, hlDropAssumption, hnf, hne])
            ⟨ctx.1.2.1 nf m, ctx.1.2.2 nf m, ctx.2 nf m⟩
          have cov2 : hlBoxCov Q env a2 b2 := fun nf hnf hne =>
            have m := opn nf (by simp [hlRuleOpen, hlDropAssumption, hnf, hne])
            ⟨ctx.1.2.1 nf m, ctx.1.2.2 nf m, ctx.2 nf m⟩
          have below1 := hlEnvBelow_mono ctx.1.1 (SL env scope first count d0)
          obtain ⟨okbox1, la1, lc1, hla1, fla1, jla1, nla1, hlc1, flc1, rlc1, -⟩ :=
            hlBox_ok IH s1 h.1.1.1.1.2 h.1.1.2 below1 cov1
              (NB b1 (by simp [hlSubDerivations]) _ le0) hi.1.1.2
          have le2 := hlCloseBox_after (bf := b1.formula) (bl :=
            (hlEmitDerivationFuel fs base ((a1, (hlEmitDerivationFuel fs base env scope first count d0).2.2.1, f1) :: env)
              (f1 :: scope) ((hlEmitDerivationFuel fs base env scope first count d0).2.2.1 + 1)
              (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 b1).2.1)
            (hlEmitDerivationFuel_allocated fs base
              ((a1, (hlEmitDerivationFuel fs base env scope first count d0).2.2.1, f1) :: env) (f1 :: scope)
              ((hlEmitDerivationFuel fs base env scope first count d0).2.2.1 + 1)
              (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 b1)
          have below2 := hlEnvBelow_mono below1 (Int.le_trans (Int.le_add_of_nonneg_right (by decide)) le2)
          have le1 := Nat.le_trans le0 (CL ((a1, (hlEmitDerivationFuel fs base env scope first count d0).2.2.1, f1) :: env)
            (f1 :: scope) ((hlEmitDerivationFuel fs base env scope first count d0).2.2.1 + 1)
            (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 b1)
          obtain ⟨okbox2, la2, lc2, hla2, fla2, jla2, nla2, hlc2, flc2, rlc2, -⟩ :=
            hlBox_ok IH s2 h.1.1.1.2 h.1.2 below2 cov2
              (NB b2 (by simp [hlSubDerivations]) _ le1) hi.1.2
          have IH0 := IH d0 s0 env scope first count h.1.1.1.1.1 c0 hi.1.1.1
            (NB d0 (by simp [hlSubDerivations]) count (Nat.le_refl _))
          refine ⟨⟨⟨IH0, okbox1⟩, okbox2⟩, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨ld, hd, fd, rd⟩ := RV env scope first count d0 s0 c0.2 hi.1.1.1
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          simp only [hlFitchDependenciesOf] at rl
          refine hlRuleOK_OrElim (by simpa [hlToLemmonRule] using jl) hd hla1 hlc1 hla2 hlc2 jla1 jla2
            (by rw [flc1, fl]; exact h.2.1) (by rw [flc2, fl]; exact h.2.2.1) (by rw [fd, fla1, fla2]; exact h.2.2.2)
            (by rw [rl]; simp only [rd, rlc1, rlc2, nla1, nla2])
      | propTaut ds =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append]
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true] at h
          have L := hlRuleOK_emit_list (Q := Q) (fun nx ct d => hlEmitDerivationFuel fs base env scope nx ct d)
            (fun fi ct e => SL env scope fi ct e) (fun fi ct e => CL env scope fi ct e) ds first count
            (fun e he fi ct l1 l2 hd => by
              have se : hlDerivationSize e < fs.length := by
                have := hlListSize_mem he; simp only [hlRuleSize] at hsz'; omega
              have ce : hlEmitCtx Q env fi e := hlEmitCtx_sub ctx (fun nf h => opn nf (by
                simp only [hlRuleOpen]; exact hlListOpen_mem he h)) l1
              exact ⟨IH e se env scope fi ct (hlListOK_mem h.1 he) ce hd
                (NB e (by simpa [hlSubDerivations] using he) ct l2),
                hlEmitDerivationFuel_returns_formula se ce.2 hd.1⟩) hi.1
          refine ⟨L.1, hlItemsOK_line fun l hl => ?_⟩
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          refine hlRuleOK_PropTaut (by simpa [hlToLemmonRule] using jl) L.2.2 (by rw [L.2.1, fl]; exact h.2) ?_
          rw [rl, hlFitchDependenciesOf_plain (by simp [hlFitchCitedSubs]) (by simp) (by simp)]
          ext x
          rw [hlReferenceUnion_mem]
          simp only [hlFitchCitedLines, ISet.mem_sUnion, List.mem_map]
          constructor
          · rintro ⟨_, ⟨m, hm, rfl⟩, hx⟩; exact ⟨m, hm, hx⟩
          · rintro ⟨m, hm, hx⟩; exact ⟨_, ⟨m, hm, rfl⟩, hx⟩

end LF
