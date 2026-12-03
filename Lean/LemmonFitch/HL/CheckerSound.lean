/-
Port of LF_HLW_Checker_Sound.thy: semantic soundness of the supplied checker `hlCorrect`, with
neither added invariant (canonical order, dependency closure).

The Isabelle proof first erases dependencies that name no assumption (`hlCleanDependencies`)
and then reuses the closed-proof argument.  Here the dependency invariant itself is weakened:
`hlDependenciesTrueW` only constrains numbers that name assumption lines, so no closure is
needed.  The cleaning operation and its verdict-preservation are ported below as well.
-/
import LemmonFitch.HL.Semantics

namespace LF
open HlFormula HlTerm

/-- Every assumption line named in `G` is true. -/
def hlDependenciesTrueW (P : HlProof) (M : HlInterp α) (asg : HlName → α) (G : ISet) : Prop :=
  ∀ n ∈ G, ∀ l, hlLookupLine P n = some l → l.hlJustification = .assumption → hlSatisfies M asg l.hlFormula

theorem hlDependenciesTrueW_mono {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G H : ISet}
    (sub : G ⊆ H) (h : hlDependenciesTrueW P M asg H) : hlDependenciesTrueW P M asg G :=
  fun n hn => h n (sub n hn)

theorem hlDependenciesTrueW_union {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G H : ISet}
    (h : hlDependenciesTrueW P M asg (G ∪ H)) :
    hlDependenciesTrueW P M asg G ∧ hlDependenciesTrueW P M asg H :=
  ⟨fun n hn => h n (ISet.mem_union.2 (.inl hn)), fun n hn => h n (ISet.mem_union.2 (.inr hn))⟩

theorem hlDependenciesTrueW_restore {P : HlProof} {M : HlInterp α} {asg : HlName → α} {G : ISet}
    {a : Int} {la : HlLine} (remainder : hlDependenciesTrueW P M asg (G.erase a))
    (lookup : hlLookupLine P a = some la) (_asm : la.hlJustification = .assumption)
    (asm_true : hlSatisfies M asg la.hlFormula) : hlDependenciesTrueW P M asg G := by
  intro n hn l hl hj
  by_cases e : n = a
  · subst e; rw [lookup] at hl; cases hl; exact asm_true
  · exact remainder n (ISet.mem_erase.2 ⟨hn, e⟩) l hl hj

theorem hlDependenciesTrueW_assumption_formulas {P : HlProof} {M : HlInterp α} {asg : HlName → α}
    {G : ISet} (correct : hlCorrect P = true) :
    hlDependenciesTrueW P M asg G ↔ ∀ p ∈ hlAssumptionFormulas P G, hlSatisfies M asg p := by
  constructor
  · intro deps p hp
    simp only [hlAssumptionFormulas, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨l, ⟨m, num, asm⟩, rfl⟩ := hp
    exact deps _ num l (hlCorrect_lookup_self correct m) asm
  · intro fs n hn l hl asm
    have m := hlLookupLine_in_set hl
    have num := hlLookupLine_number hl
    apply fs
    simp only [hlAssumptionFormulas, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨l, ⟨m, num ▸ hn, asm⟩, rfl⟩

theorem hlRuleOK_soundW {P : HlProof} {l : HlLine} {M : HlInterp α} {asg : HlName → α}
    (correct : hlCorrect P = true)
    (standard : hlStandardInterpretation M)
    (current_lookup : hlLookupLine P l.hlLineNumber = some l) (rule_ok : hlRuleOK P l = true)
    (deps : hlDependenciesTrueW P M asg l.hlReferences)
    (cited : ∀ (m : Int) (lm : HlLine) (N : HlInterp α), m ∈ hlCitedLines l.hlJustification →
      hlLookupLine P m = some lm → hlStandardInterpretation N →
      hlDependenciesTrueW P N asg lm.hlReferences → hlSatisfies N asg lm.hlFormula) :
    hlSatisfies M asg l.hlFormula := by
  cases hj : l.hlJustification with
  | assumption =>
      simp only [hlRuleOK, hj, decide_eq_true_eq] at rule_ok
      exact deps l.hlLineNumber (by rw [rule_ok]; simp) l current_lookup hj
  | mp m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true] at rule_ok
      rename_i lm ln
      generalize hf : lm.hlFormula = f at rule_ok
      cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      obtain ⟨e1, e2, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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
      have dl := hlDependenciesTrueW_restore deps (by rw [← hlLookupLine_number ha] at ha; exact ha) asm hA
      exact cited c lc M (by simp [hj, hlCitedLines]) hc standard dl
  | andIntro m n =>
      simp only [hlRuleOK, hj] at rule_ok
      cases hm : hlLookupLine P m <;> cases hn : hlLookupLine P n <;>
        simp only [hm, hn, Bool.false_eq_true, decide_eq_true_eq] at rule_ok
      rename_i lm ln
      obtain ⟨e, hG⟩ := rule_ok
      rw [hG] at deps
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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
      obtain ⟨d12, dc2⟩ := hlDependenciesTrueW_union deps
      obtain ⟨dd, dc1⟩ := hlDependenciesTrueW_union d12
      have td := cited d ld M (by simp [hj, hlCitedLines]) hd standard dd
      rw [hf] at td
      have br1 : hlSatisfies M asg la1.hlFormula → hlSatisfies M asg l.hlFormula := fun hA => by
        have dl := hlDependenciesTrueW_restore dc1 (by rw [← hlLookupLine_number ha1] at ha1; exact ha1) asm1 hA
        rw [← e1]; exact cited c1 lc1 M (by simp [hj, hlCitedLines]) hc1 standard dl
      have br2 : hlSatisfies M asg la2.hlFormula → hlSatisfies M asg l.hlFormula := fun hA => by
        have dl := hlDependenciesTrueW_restore dc2 (by rw [← hlLookupLine_number ha2] at ha2; exact ha2) asm2 hA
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
      have dl := hlDependenciesTrueW_restore deps (by rw [← hlLookupLine_number ha] at ha; exact ha) asm hA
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
      obtain ⟨-, rest⟩ := rule_ok
      cases hinf : hlInferWitnessConstsK (hlCollectForalls l.hlFormula).1 (hlCollectForalls l.hlFormula).2
          (hlCollectForalls l.hlFormula).1.length lm.hlFormula <;>
        simp only [hinf, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at rest
      rename_i cs
      obtain ⟨⟨abs, fr⟩, hG⟩ := rest
      have fiff := fun (N : HlInterp α) => hlDependenciesTrueW_assumption_formulas (M := N) (asg := asg) (G := lm.hlReferences) correct
      refine hlForallIntroduction_sound standard rfl hinf rfl abs ?_ ?_ ((fiff M).1 (hG ▸ deps))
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
      obtain ⟨dm, ddelta⟩ := hlDependenciesTrueW_union deps
      have src := cited m lm M (by simp [hj, hlCitedLines]) hm standard dm
      have fiff := fun (N : HlInterp α) => hlDependenciesTrueW_assumption_formulas (M := N) (asg := asg) (G := lc.hlReferences.erase la.hlLineNumber) correct
      rw [e]
      refine hlExistentialElimination_sound standard rfl hk hinf rfl abs ?_ ?_ src ?_ ((fiff M).1 ddelta)
      · intro xc hxc; exact (fr xc hxc).1
      · intro xc hxc p hp hcp
        exact (fr xc hxc).2 (hlAssumptionConstants_subset_referenced P _ _
          ((hlAssumptionFormulas_constants P _ xc.2).1 ⟨p, hp, hcp⟩))
      · intro N Nstd Nf hA
        have dl := hlDependenciesTrueW_restore ((fiff N).2 Nf)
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
        have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
        have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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
        (hlDependenciesTrueW_mono sub (hG ▸ deps))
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
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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
      have t1 := cited m lm M (by simp [hj, hlCitedLines]) hm standard (hlDependenciesTrueW_union deps).1
      have t2 := cited n ln M (by simp [hj, hlCitedLines]) hn standard (hlDependenciesTrueW_union deps).2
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

/-! ## Line soundness without the ordering invariant -/

/-- The number of line numbers of `P` below `n`; citations decrease it. -/
def hlBelowCount (P : HlProof) (n : Int) : Nat := (P.filter fun l => l.hlLineNumber < n).length

theorem hlBelowCount_lt {P : HlProof} {m n : Int} {lm : HlLine} (mem : lm ∈ P) (num : lm.hlLineNumber = m)
    (lt : m < n) : hlBelowCount P m < hlBelowCount P n := by
  unfold hlBelowCount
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

theorem hlCorrect_line_soundW {P : HlProof} (correct : hlCorrect P = true) :
    ∀ (k : Nat) (n : Int) (l : HlLine) (N : HlInterp α) (val : HlName → α), hlBelowCount P n = k →
      hlLookupLine P n = some l → hlStandardInterpretation N →
      hlDependenciesTrueW P N val l.hlReferences → hlSatisfies N val l.hlFormula := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n l N val hk lookup Nstd deps
    have m := hlLookupLine_in_set lookup
    have ok := List.all_eq_true.1 correct l m
    simp only [hlLineOK, Bool.and_eq_true] at ok
    obtain ⟨st, rule_ok⟩ := ok
    have num := hlLookupLine_number lookup
    refine hlRuleOK_soundW correct Nstd (num ▸ lookup) rule_ok deps ?_
    intro c lc N' hc hlc N'std cdeps
    simp only [hlStructureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at st
    have lt := hlBelowCount_lt (hlLookupLine_in_set hlc) (hlLookupLine_number hlc) (num ▸ st.2 c hc)
    exact ih _ (hk ▸ lt) c lc N' val rfl hlc N'std cdeps

/-- The supplied checker is sound: no ordering or closure invariant is needed. -/
theorem hlCorrect_sound {P : HlProof} {M : HlInterp α} {asg : HlName → α} {goal : HlFormula}
    (correct : hlCorrect P = true) (standard : hlStandardInterpretation M)
    (conclusion : hlConclusion P = some goal)
    (premises_true : ∀ p ∈ hlOpenPremises P, hlSatisfies M asg p) : hlSatisfies M asg goal := by
  have ne : P ≠ [] := by rintro rfl; simp [hlConclusion] at conclusion
  have lm := List.getLast_mem ne
  have lookup := hlCorrect_lookup_self correct lm
  rw [hlOpenPremises_as_assumption_formulas ne] at premises_true
  have ldeps := (hlDependenciesTrueW_assumption_formulas (M := M) (asg := asg) correct).2 premises_true
  have := hlCorrect_line_soundW correct _ _ _ M asg rfl lookup standard ldeps
  simp only [hlConclusion, List.getLast?_eq_some_getLast ne, Option.map_some, Option.some.injEq] at conclusion
  rw [← conclusion]; exact this

/-! ## Dependencies that name no assumption can be erased

The checker lets an excluded-middle line carry any dependency set, so a dependency may name a
non-assumption line, or no line.  Intersecting every dependency set with the assumption numbers
changes neither the reported sequent nor the checker's verdict. -/

def ISet.inter (s t : ISet) : ISet := ⟨s.toList.filter (· ∈ t), s.sorted.filter _⟩

@[simp] theorem ISet.mem_inter {z : Int} {s t : ISet} : z ∈ s.inter t ↔ z ∈ s ∧ z ∈ t := by
  simp [ISet.inter, ISet.mem_def]

def hlAssumptionNumbers (P : HlProof) : ISet :=
  ISet.ofList ((P.filter fun a => a.hlJustification = .assumption).map HlLine.hlLineNumber)

theorem mem_hlAssumptionNumbers {P : HlProof} {n : Int} :
    n ∈ hlAssumptionNumbers P ↔ ∃ a ∈ P, a.hlJustification = .assumption ∧ a.hlLineNumber = n := by
  simp only [hlAssumptionNumbers, ISet.mem_ofList, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

def hlCleanLine (A : ISet) (l : HlLine) : HlLine := { l with hlReferences := l.hlReferences.inter A }

def hlCleanDependencies (P : HlProof) : HlProof := P.map (hlCleanLine (hlAssumptionNumbers P))

@[simp] theorem hlCleanLine_number (A : ISet) (l : HlLine) : (hlCleanLine A l).hlLineNumber = l.hlLineNumber := rfl
@[simp] theorem hlCleanLine_formula (A : ISet) (l : HlLine) : (hlCleanLine A l).hlFormula = l.hlFormula := rfl
@[simp] theorem hlCleanLine_just (A : ISet) (l : HlLine) :
    (hlCleanLine A l).hlJustification = l.hlJustification := rfl
@[simp] theorem hlCleanLine_refs (A : ISet) (l : HlLine) :
    (hlCleanLine A l).hlReferences = l.hlReferences.inter A := rfl

theorem hlLookupLine_clean (A : ISet) (n : Int) :
    ∀ P : HlProof, hlLookupLine (P.map (hlCleanLine A)) n = (hlLookupLine P n).map (hlCleanLine A)
  | [] => rfl
  | l :: P => by
      simp only [List.map_cons, hlLookupLine, hlCleanLine_number]
      by_cases h : l.hlLineNumber = n
      · simp [h]
      · simp only [h, ite_false]; exact hlLookupLine_clean A n P

theorem hlFormulaAt_clean (A : ISet) (P : HlProof) : hlFormulaAt (P.map (hlCleanLine A)) = hlFormulaAt P := by
  funext n; simp only [hlFormulaAt, hlLookupLine_clean, Option.map_map]; rfl

theorem hlReferenceUnion_clean (A : ISet) (P : HlProof) (ms : List Int) :
    hlReferenceUnion (P.map (hlCleanLine A)) ms = (hlReferenceUnion P ms).inter A := by
  ext z
  simp only [hlReferenceUnion, ISet.mem_sUnion, ISet.mem_inter]
  induction ms with
  | nil => simp [hlMapFilter]
  | cons m ms ih =>
      unfold hlMapFilter
      simp only [hlReferencesAt, hlLookupLine_clean]
      cases hlLookupLine P m with
      | none => simpa [hlReferencesAt] using ih
      | some lm =>
          simp only [Option.map_some, List.mem_cons, exists_eq_or_imp, hlCleanLine_refs, ISet.mem_inter]
          rw [ih]; constructor
          · rintro (⟨h, hA⟩ | ⟨⟨s, hs, hz⟩, hA⟩)
            · exact ⟨.inl h, hA⟩
            · exact ⟨.inr ⟨s, hs, hz⟩, hA⟩
          · rintro ⟨h | h, hA⟩
            · exact .inl ⟨h, hA⟩
            · exact .inr ⟨h, hA⟩

theorem hlReferencedConstants_clean (A : ISet) (P : HlProof) (G : ISet) :
    hlReferencedConstants (P.map (hlCleanLine A)) G = hlReferencedConstants P G := by
  simp only [hlReferencedConstants, List.filter_map]
  rw [List.flatMap_map]; rfl

theorem hlReferencedConstants_subset {P : HlProof} {G H : ISet} (sub : G ⊆ H) {c : HlName}
    (h : c ∈ hlReferencedConstants P G) : c ∈ hlReferencedConstants P H := by
  simp only [hlReferencedConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at h ⊢
  obtain ⟨l, ⟨m, n⟩, hc⟩ := h
  exact ⟨l, ⟨m, sub _ n⟩, hc⟩

theorem hlAssumptionConstants_clean (P : HlProof) (G : ISet) :
    hlAssumptionConstants (P.map (hlCleanLine (hlAssumptionNumbers P))) (G.inter (hlAssumptionNumbers P)) =
      hlAssumptionConstants P G := by
  simp only [hlAssumptionConstants, List.filter_map, List.flatMap_map]
  congr 1
  apply List.filter_congr
  intro a ha
  simp only [Function.comp, hlCleanLine_number, hlCleanLine_just, ISet.mem_inter, mem_hlAssumptionNumbers]
  apply decide_eq_decide.2
  exact ⟨fun ⟨⟨g, _⟩, j⟩ => ⟨g, j⟩, fun ⟨g, j⟩ => ⟨⟨g, a, ha, j, rfl⟩, j⟩⟩

theorem hlAssumptionNumbers_clean (A : ISet) (P : HlProof) :
    hlAssumptionNumbers (P.map (hlCleanLine A)) = hlAssumptionNumbers P := by
  ext n; simp only [mem_hlAssumptionNumbers, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, j, e⟩; exact ⟨a, ha, j, e⟩
  · rintro ⟨a, ha, j, e⟩; exact ⟨_, ⟨a, ha, rfl⟩, j, e⟩

theorem hlStructureOK_clean (A : ISet) (P : HlProof) (l : HlLine) :
    hlStructureOK (P.map (hlCleanLine A)) (hlCleanLine A l) = hlStructureOK P l := by
  simp only [hlStructureOK, List.filter_map, List.length_map, hlCleanLine_number, hlCleanLine_just]
  rfl

theorem ISet.inter_union (s t A : ISet) : (s ∪ t).inter A = s.inter A ∪ t.inter A := by
  ext z; simp only [ISet.mem_inter, ISet.mem_union, or_and_right]

theorem ISet.erase_inter (s A : ISet) (x : Int) : (s.erase x).inter A = (s.inter A).erase x := by
  ext z; simp only [ISet.mem_inter, ISet.mem_erase]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem hlRuleOK_clean {P : HlProof} {l : HlLine} (ok : hlRuleOK P l = true) (mem : l ∈ P) :
    hlRuleOK (P.map (hlCleanLine (hlAssumptionNumbers P))) (hlCleanLine (hlAssumptionNumbers P) l) = true := by
  cases hj : l.hlJustification <;>
    simp only [hlRuleOK, hj, hlCleanLine_just, hlCleanLine_formula, hlCleanLine_refs, hlLookupLine_clean,
      hlFormulaAt_clean, hlReferenceUnion_clean, hlReferencedConstants_clean] at ok ⊢
  all_goals (repeat' split at ok)
  all_goals (try simp only [Bool.false_eq_true] at ok)
  all_goals (try simp_all [ISet.inter_union, ISet.erase_inter, hlAssumptionConstants_clean])
  · ext z; simp only [ISet.mem_inter, ISet.mem_single]
    exact ⟨And.left, fun e => ⟨e, mem_hlAssumptionNumbers.2 ⟨l, mem, hj, e.symm⟩⟩⟩
  · intro a b hab; exact ok.2.1.2 a b hab
  · intro a b hab
    rcases ok.2.1.2 a b hab with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr (decide_eq_true ⟨h1, fun hc => h2 (hlReferencedConstants_subset ?_ hc)⟩)
      intro z hz; simp only [ISet.mem_erase, ISet.mem_inter] at hz ⊢; exact ⟨hz.1.1, hz.2⟩
  · ext z; simp
  · obtain ⟨rfl, rfl, h, -⟩ := ok; exact h

theorem hlCleanDependencies_correct {P : HlProof} (correct : hlCorrect P = true) :
    hlCorrect (hlCleanDependencies P) = true ∧ hlDependencyClosed (hlCleanDependencies P) = true := by
  constructor
  · unfold hlCorrect hlCleanDependencies
    rw [List.all_map, List.all_eq_true]
    intro l m
    have ok := List.all_eq_true.1 correct l m
    simp only [hlLineOK, Bool.and_eq_true] at ok
    simp only [Function.comp, hlLineOK, hlStructureOK_clean, ok.1, hlRuleOK_clean ok.2 m, Bool.and_self]
  · unfold hlDependencyClosed hlCleanDependencies
    rw [List.all_map, List.all_eq_true]
    intro l _
    simp only [Function.comp, List.all_eq_true, hlCleanLine_refs]
    intro n hn
    have hn' : n ∈ l.hlReferences.inter (hlAssumptionNumbers P) := hn
    obtain ⟨a, ha, j, e⟩ := mem_hlAssumptionNumbers.1 (ISet.mem_inter.1 hn').2
    simp only [List.any_map, List.any_eq_true, Function.comp, hlCleanLine_just, hlCleanLine_number]
    exact ⟨a, ha, by simp [j, e]⟩

theorem hlConclusion_clean (P : HlProof) : hlConclusion (hlCleanDependencies P) = hlConclusion P := by
  simp only [hlConclusion, hlCleanDependencies, List.getLast?_map, Option.map_map]; rfl

theorem hlOpenPremises_clean (P : HlProof) : hlOpenPremises (hlCleanDependencies P) = hlOpenPremises P := by
  unfold hlOpenPremises hlCleanDependencies
  rw [List.getLast?_map]
  cases P.getLast? with
  | none => rfl
  | some last =>
      simp only [Option.map_some, List.filter_map, List.map_map]
      congr 1
      apply List.filter_congr
      intro a ha
      simp only [Function.comp, hlCleanLine_number, hlCleanLine_just, hlCleanLine_refs, ISet.mem_inter,
        mem_hlAssumptionNumbers]
      apply decide_eq_decide.2
      exact ⟨fun ⟨⟨g, _⟩, j⟩ => ⟨g, j⟩, fun ⟨g, j⟩ => ⟨⟨g, a, ha, j, rfl⟩, j⟩⟩

end LF
