/-
Port of LF_HLW_Derivation.thy: children and open assumptions of exact derivation trees, the
exact quantifier side conditions, `hlDerivationOK`, and ancestor classification.
-/
import LemmonFitch.HL.Unfold

namespace LF
open HlFormula HlTerm

/-! ## Children and open assumptions -/

def hlSubDerivations : HlDRule → List HlDerivation
  | .assume _ | .premise _ | .eqI | .lem => []
  | .mp d e | .mt d e | .andI d e | .eqE d e | .iffI d e | .iffE d e => [d, e]
  | .dn d | .cp _ _ d | .andE d | .orI d | .raa _ _ d | .forallE d | .forallI d | .existsI d | .qn d => [d]
  | .orE d _ _ e _ _ h => [d, e, h]
  | .existsE d _ _ e => [d, e]
  | .propTaut ds => ds

def hlDropAssumption (a : Int) (G : List (Int × HlFormula)) : List (Int × HlFormula) :=
  G.filter fun nf => nf.1 ≠ a

mutual
def hlOpenAssumptions : HlDerivation → List (Int × HlFormula)
  | .mk f r => hlRuleOpen f r
def hlRuleOpen (f : HlFormula) : HlDRule → List (Int × HlFormula)
  | .assume n | .premise n => [(n, f)]
  | .cp a _ d | .raa a _ d => hlDropAssumption a (hlOpenAssumptions d)
  | .orE d a _ e b _ h =>
      hlOpenAssumptions d ++ hlDropAssumption a (hlOpenAssumptions e) ++ hlDropAssumption b (hlOpenAssumptions h)
  | .existsE d a _ e => hlOpenAssumptions d ++ hlDropAssumption a (hlOpenAssumptions e)
  | .eqI | .lem => []
  | .mp d e | .mt d e | .andI d e | .eqE d e | .iffI d e | .iffE d e =>
      hlOpenAssumptions d ++ hlOpenAssumptions e
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => hlOpenAssumptions d
  | .propTaut ds => hlListOpen ds
def hlListOpen : List HlDerivation → List (Int × HlFormula)
  | [] => []
  | d :: ds => hlOpenAssumptions d ++ hlListOpen ds
end

def hlOpenFormulas (d : HlDerivation) : List HlFormula := (hlOpenAssumptions d).map (·.2)

def hlDischargeOK (a : Int) (f : HlFormula) (d : HlDerivation) : Bool :=
  (hlOpenAssumptions d).all fun nf => nf.1 = a → nf.2 = f

/-! ## The exact quantifier side conditions on formulas -/

def hlForallElimStep (source goal : HlFormula) : Bool :=
  let s := hlCollectForalls source
  let g := hlCollectForalls goal
  match hlEliminationCount s.1 g.1 with
  | some k => (hlInferWitnessConstsK s.1 s.2 k g.2).isSome
  | none => false

def hlExistsIntroStep (source goal : HlFormula) : Bool :=
  let c := hlCollectExists goal
  c.1 ≠ [] && (List.range (c.1.length + 1)).any fun k =>
    (hlInferWitnessConstsK c.1 (hlPrefixExists (c.1.drop k) c.2) k source).isSome

def hlForallIntroStep (source goal : HlFormula) (G : List HlFormula) : Bool :=
  let c := hlCollectForalls goal
  c.1 ≠ [] && match hlInferWitnessConstsK c.1 c.2 c.1.length source with
    | some cs =>
        let pairs := (c.1.zip cs).filter fun xc => xc.2 ≠ ""
        decide (hlAbstractMany pairs source = some c.2) && pairs.all fun xc => xc.2 ∉ hlConstantsInScope G
    | none => false

def hlExistsElimStep (source assumption goal : HlFormula) (G : List HlFormula) : Bool :=
  let s := hlCollectExists source
  let t := hlCollectExists assumption
  s.1 ≠ [] && match hlEliminationCount s.1 t.1 with
    | some k =>
        let template := hlPrefixExists t.1 s.2
        match hlInferWitnessConstsK s.1 template k assumption with
        | some cs =>
            let pairs := ((s.1.take k).zip cs).filter fun xc => xc.2 ≠ ""
            decide (hlAbstractMany pairs assumption = some template) &&
              pairs.all fun w => w.2 ∉ hlConstantsInFormula goal ∧ w.2 ∉ hlConstantsInScope G
        | none => false
    | none => false

theorem hlConstantsInScope_mono {G H : List HlFormula} (h : ∀ p ∈ G, p ∈ H) {c : HlName}
    (hc : c ∈ hlConstantsInScope G) : c ∈ hlConstantsInScope H := by
  simp only [hlConstantsInScope, List.mem_flatMap] at hc ⊢
  obtain ⟨p, hp, hcp⟩ := hc; exact ⟨p, h p hp, hcp⟩

theorem hlForallIntroStep_antitone {p q : HlFormula} {G H : List HlFormula}
    (h : hlForallIntroStep p q H = true) (sub : ∀ r ∈ G, r ∈ H) : hlForallIntroStep p q G = true := by
  unfold hlForallIntroStep at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2 ⊢
    exact ⟨h2.1, fun xc hxc hn => h2.2 xc hxc (hlConstantsInScope_mono sub hn)⟩
  · cases h2

theorem hlExistsElimStep_antitone {p a q : HlFormula} {G H : List HlFormula}
    (h : hlExistsElimStep p a q H = true) (sub : ∀ r ∈ G, r ∈ H) : hlExistsElimStep p a q G = true := by
  unfold hlExistsElimStep at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · split at h2
    · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2 ⊢
      exact ⟨h2.1, fun w hw => ⟨(h2.2 w hw).1, fun hn => (h2.2 w hw).2 (hlConstantsInScope_mono sub hn)⟩⟩
    · cases h2
  · cases h2

/-! ## Correctness of exact derivation trees

The twenty-one rule patterns on child formulas.  Both leaf tags have the same local meaning;
discharge checks enforce agreement between each discharged label and its leaves. -/

mutual
def hlDerivationOK : HlDerivation → Bool
  | .mk f r => hlRuleOK' f r
def hlRuleOK' (f : HlFormula) : HlDRule → Bool
  | .assume _ | .premise _ => true
  | .mp d e => hlDerivationOK d && hlDerivationOK e && decide (d.formula = impl e.formula f)
  | .mt d e => hlDerivationOK d && hlDerivationOK e &&
      match d.formula, e.formula, f with
      | impl p q, neg r, neg s => decide (p = s ∧ q = r)
      | _, _, _ => false
  | .dn d => hlDerivationOK d && decide (d.formula = neg (neg f) ∨ f = neg (neg d.formula))
  | .cp a p d => hlDerivationOK d && hlDischargeOK a p d && decide (f = impl p d.formula)
  | .andI d e => hlDerivationOK d && hlDerivationOK e &&
      decide (f = conj d.formula e.formula ∨ f = conj e.formula d.formula)
  | .andE d => hlDerivationOK d && match d.formula with
      | conj p q => decide (f = p ∨ f = q)
      | _ => false
  | .orI d => hlDerivationOK d && match f with
      | disj p q => decide (d.formula = p ∨ d.formula = q)
      | _ => false
  | .orE d a p e b q h => hlDerivationOK d && hlDerivationOK e && hlDerivationOK h &&
      hlDischargeOK a p e && hlDischargeOK b q h &&
      decide (e.formula = f ∧ h.formula = f ∧ (d.formula = disj p q ∨ d.formula = disj q p))
  | .raa a p d => hlDerivationOK d && hlDischargeOK a p d && decide (f = neg p) && hlContradiction d.formula
  | .forallE d => hlDerivationOK d && hlForallElimStep d.formula f
  | .forallI d => hlDerivationOK d && hlForallIntroStep d.formula f (hlOpenFormulas d)
  | .existsI d => hlDerivationOK d && hlExistsIntroStep d.formula f
  | .existsE d a p e => hlDerivationOK d && hlDerivationOK e && hlDischargeOK a p e &&
      decide (e.formula = f) &&
      hlExistsElimStep d.formula p f ((hlDropAssumption a (hlOpenAssumptions e)).map (·.2))
  | .eqI => match f with
      | pred E [const a, const b] => decide (E = "=" ∧ a = b)
      | _ => false
  | .eqE d e => hlDerivationOK d && hlDerivationOK e &&
      match hlEqualityFormula e.formula with
      | some (const a, const b) => hlEqualUpToConstantReplacement a b d.formula f
      | _ => false
  | .lem => hlExcludedMiddle f
  | .propTaut ds => hlListOK ds && hlPropositionalConsequence (ds.map HlDerivation.formula) f
  | .iffI d e => hlDerivationOK d && hlDerivationOK e &&
      match d.formula, e.formula, f with
      | impl p q, impl r s, iff u v => decide (p = s ∧ q = r ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)))
      | _, _, _ => false
  | .iffE d e => hlDerivationOK d && hlDerivationOK e &&
      match d.formula with
      | iff p q => decide ((e.formula = p ∧ f = q) ∨ (e.formula = q ∧ f = p))
      | _ => false
  | .qn d => hlDerivationOK d && hlQuantifierNegationEquivalent d.formula f
def hlListOK : List HlDerivation → Bool
  | [] => true
  | d :: ds => hlDerivationOK d && hlListOK ds
end

/-! ## Ancestor classification preserves the derivation -/

@[simp] theorem hlClassifyAssumptions_root (bound : List Int) (d : HlDerivation) :
    (hlClassifyAssumptions bound d).formula = d.formula := by cases d; rfl

@[simp] theorem hlClassifyList_formulas (bound : List Int) :
    ∀ ds : List HlDerivation, (hlClassifyList bound ds).map HlDerivation.formula = ds.map HlDerivation.formula
  | [] => rfl
  | d :: ds => by simp [hlClassifyList, hlClassifyList_formulas bound ds]

mutual
@[simp] theorem hlClassifyAssumptions_open (bound : List Int) : ∀ d : HlDerivation,
    hlOpenAssumptions (hlClassifyAssumptions bound d) = hlOpenAssumptions d
  | .mk f r => by simp only [hlClassifyAssumptions, hlOpenAssumptions, hlClassifyRule_open bound f r]
theorem hlClassifyRule_open (bound : List Int) (f : HlFormula) : ∀ r : HlDRule,
    hlRuleOpen f (hlClassifyRule bound r) = hlRuleOpen f r
  | .assume i | .premise i => by simp only [hlClassifyRule]; split <;> rfl
  | .cp a _ d | .raa a _ d => by simp only [hlClassifyRule, hlRuleOpen, hlClassifyAssumptions_open _ d]
  | .orE d a _ e b _ h => by
      simp only [hlClassifyRule, hlRuleOpen, hlClassifyAssumptions_open _ d, hlClassifyAssumptions_open _ e,
        hlClassifyAssumptions_open _ h]
  | .existsE d a _ e => by
      simp only [hlClassifyRule, hlRuleOpen, hlClassifyAssumptions_open _ d, hlClassifyAssumptions_open _ e]
  | .eqI | .lem => rfl
  | .mp d e | .mt d e | .andI d e | .eqE d e | .iffI d e | .iffE d e => by
      simp only [hlClassifyRule, hlRuleOpen, hlClassifyAssumptions_open _ d, hlClassifyAssumptions_open _ e]
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => by
      simp only [hlClassifyRule, hlRuleOpen, hlClassifyAssumptions_open _ d]
  | .propTaut ds => by simp only [hlClassifyRule, hlRuleOpen, hlClassifyList_open bound ds]
theorem hlClassifyList_open (bound : List Int) : ∀ ds : List HlDerivation,
    hlListOpen (hlClassifyList bound ds) = hlListOpen ds
  | [] => rfl
  | d :: ds => by simp only [hlClassifyList, hlListOpen, hlClassifyAssumptions_open _ d, hlClassifyList_open _ ds]
end

@[simp] theorem hlClassifyAssumptions_discharge (a : Int) (f : HlFormula) (bound : List Int) (d : HlDerivation) :
    hlDischargeOK a f (hlClassifyAssumptions bound d) = hlDischargeOK a f d := by
  simp [hlDischargeOK]

@[simp] theorem hlClassifyAssumptions_openFormulas (bound : List Int) (d : HlDerivation) :
    hlOpenFormulas (hlClassifyAssumptions bound d) = hlOpenFormulas d := by simp [hlOpenFormulas]

mutual
@[simp] theorem hlClassifyAssumptions_OK (bound : List Int) : ∀ d : HlDerivation,
    hlDerivationOK (hlClassifyAssumptions bound d) = hlDerivationOK d
  | .mk f r => by simp only [hlClassifyAssumptions, hlDerivationOK, hlClassifyRule_OK bound f r]
theorem hlClassifyRule_OK (bound : List Int) (f : HlFormula) : ∀ r : HlDRule,
    hlRuleOK' f (hlClassifyRule bound r) = hlRuleOK' f r
  | .assume i | .premise i => by simp only [hlClassifyRule]; split <;> rfl
  | .cp a _ d | .raa a _ d => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyAssumptions_OK _ d, hlClassifyAssumptions_discharge,
        hlClassifyAssumptions_root]
  | .orE d a _ e b _ h => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyAssumptions_OK _ d, hlClassifyAssumptions_OK _ e,
        hlClassifyAssumptions_OK _ h, hlClassifyAssumptions_discharge, hlClassifyAssumptions_root]
  | .existsE d a _ e => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyAssumptions_OK _ d, hlClassifyAssumptions_OK _ e,
        hlClassifyAssumptions_discharge, hlClassifyAssumptions_root, hlClassifyAssumptions_open]
  | .eqI | .lem => rfl
  | .mp d e | .mt d e | .andI d e | .eqE d e | .iffI d e | .iffE d e => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyAssumptions_OK _ d, hlClassifyAssumptions_OK _ e,
        hlClassifyAssumptions_root]
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyAssumptions_OK _ d, hlClassifyAssumptions_root,
        hlClassifyAssumptions_openFormulas]
  | .propTaut ds => by
      simp only [hlClassifyRule, hlRuleOK', hlClassifyList_OK bound ds, hlClassifyList_formulas]
theorem hlClassifyList_OK (bound : List Int) : ∀ ds : List HlDerivation,
    hlListOK (hlClassifyList bound ds) = hlListOK ds
  | [] => rfl
  | d :: ds => by simp only [hlClassifyList, hlListOK, hlClassifyAssumptions_OK _ d, hlClassifyList_OK _ ds]
end

mutual
theorem hlClassifyAssumptions_premises (bound : List Int) : ∀ (d : HlDerivation) (nf : Int × HlFormula),
    nf ∈ hlPremisesOf (hlClassifyAssumptions bound d) ↔ nf ∈ hlOpenAssumptions d ∧ nf.1 ∉ bound
  | .mk f r, nf => by
      simp only [hlClassifyAssumptions, hlPremisesOf, hlOpenAssumptions]
      exact hlClassifyRule_premises bound f r nf
theorem hlClassifyRule_premises (bound : List Int) (f : HlFormula) : ∀ (r : HlDRule) (nf : Int × HlFormula),
    nf ∈ hlRulePremises f (hlClassifyRule bound r) ↔ nf ∈ hlRuleOpen f r ∧ nf.1 ∉ bound
  | .assume i, nf | .premise i, nf => by
      simp only [hlClassifyRule]
      split
      · rename_i hi; simp only [hlRulePremises, hlRuleOpen, List.not_mem_nil, false_iff, List.mem_singleton]
        rintro ⟨rfl, h⟩; exact h hi
      · rename_i hi; simp only [hlRulePremises, hlRuleOpen, List.mem_singleton]
        constructor
        · rintro rfl; exact ⟨rfl, hi⟩
        · exact fun h => h.1
  | .cp a _ d, nf | .raa a _ d, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen, hlDropAssumption, List.mem_filter,
        hlClassifyAssumptions_premises _ d nf, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun e => h2 (.inl e)⟩, fun e => h2 (.inr e)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun e => e.elim h2 h3⟩
  | .orE d a _ e b _ h, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen, hlDropAssumption, List.mem_append, List.mem_filter,
        hlClassifyAssumptions_premises _ d nf, hlClassifyAssumptions_premises _ e nf,
        hlClassifyAssumptions_premises _ h nf, List.mem_cons, decide_eq_true_eq]
      constructor
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨.inl (.inl h1), h2⟩
        · exact ⟨.inl (.inr ⟨h1, fun e => h2 (.inl e)⟩), fun e => h2 (.inr e)⟩
        · exact ⟨.inr ⟨h1, fun e => h2 (.inl e)⟩, fun e => h2 (.inr e)⟩
      · rintro ⟨(h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩, h3⟩
        · exact .inl (.inl ⟨h1, h3⟩)
        · exact .inl (.inr ⟨h1, fun e => e.elim h2 h3⟩)
        · exact .inr ⟨h1, fun e => e.elim h2 h3⟩
  | .existsE d a _ e, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen, hlDropAssumption, List.mem_append, List.mem_filter,
        hlClassifyAssumptions_premises _ d nf, hlClassifyAssumptions_premises _ e nf, List.mem_cons,
        decide_eq_true_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨.inl h1, h2⟩
        · exact ⟨.inr ⟨h1, fun e => h2 (.inl e)⟩, fun e => h2 (.inr e)⟩
      · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
        · exact .inl ⟨h1, h3⟩
        · exact .inr ⟨h1, fun e => e.elim h2 h3⟩
  | .eqI, nf | .lem, nf => by simp [hlClassifyRule, hlRulePremises, hlRuleOpen]
  | .mp d e, nf | .mt d e, nf | .andI d e, nf | .eqE d e, nf | .iffI d e, nf | .iffE d e, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen, List.mem_append,
        hlClassifyAssumptions_premises _ d nf, hlClassifyAssumptions_premises _ e nf, or_and_right]
  | .dn d, nf | .andE d, nf | .orI d, nf | .forallE d, nf | .forallI d, nf | .existsI d, nf | .qn d, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen, hlClassifyAssumptions_premises _ d nf]
  | .propTaut ds, nf => by
      simp only [hlClassifyRule, hlRulePremises, hlRuleOpen]; exact hlClassifyList_premises bound ds nf
theorem hlClassifyList_premises (bound : List Int) : ∀ (ds : List HlDerivation) (nf : Int × HlFormula),
    nf ∈ hlListPremises (hlClassifyList bound ds) ↔ nf ∈ hlListOpen ds ∧ nf.1 ∉ bound
  | [], nf => by simp [hlClassifyList, hlListPremises, hlListOpen]
  | d :: ds, nf => by
      simp only [hlClassifyList, hlListPremises, hlListOpen, List.mem_append,
        hlClassifyAssumptions_premises _ d nf, hlClassifyList_premises _ ds nf, or_and_right]
end

theorem hlClassifyAssumptions_root_premises (d : HlDerivation) (nf : Int × HlFormula) :
    nf ∈ hlPremisesOf (hlClassifyAssumptions [] d) ↔ nf ∈ hlOpenAssumptions d := by
  simp [hlClassifyAssumptions_premises]

end LF
