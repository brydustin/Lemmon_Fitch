/-
Port of LF_HLW_Faithful.thy: every successful checked unfolding of a correct HL proof is a
correct derivation tree whose open assumptions are labelled assumptions of the source.
Isabelle's set `hlSourceAssumptions P G` is the predicate `hlSourceAsm P G`.
-/
import LemmonFitch.HL.Derivation
import LemmonFitch.HL.Canonical
import LemmonFitch.HL.TranslationProofs
import LemmonFitch.HL.RuleTransfer

namespace LF
open HlFormula HlTerm HlLine

/-! ## Labelled assumptions read from the source proof -/

def hlSourceAsm (P : HlProof) (G : ISet) (nf : Int × HlFormula) : Prop :=
  nf.1 ∈ G ∧ ∃ l, hlLookupLine P nf.1 = some l ∧ l.hlJustification = .assumption ∧ l.hlFormula = nf.2

theorem hlSourceAsm_mono {P : HlProof} {G H : ISet} (sub : ∀ x ∈ G, x ∈ H) {nf : Int × HlFormula}
    (h : hlSourceAsm P G nf) : hlSourceAsm P H nf := ⟨sub _ h.1, h.2⟩

theorem hlSourceAsm_erase {P : HlProof} {G : ISet} {a : Int} {nf : Int × HlFormula}
    (h : hlSourceAsm P G nf) (ne : nf.1 ≠ a) : hlSourceAsm P (G.erase a) nf :=
  ⟨ISet.mem_erase.2 ⟨h.1, ne⟩, h.2⟩

theorem hlSourceAsm_discharge {P : HlProof} {G : ISet} {d : HlDerivation} {a : Int} {f : HlFormula}
    (h : ∀ nf ∈ hlOpenAssumptions d, hlSourceAsm P G nf) (fa : hlFormulaAt P a = some f) :
    hlDischargeOK a f d = true := by
  simp only [hlDischargeOK, List.all_eq_true, decide_eq_true_eq]
  intro nf hnf e
  obtain ⟨-, l, hl, -, hf⟩ := h nf hnf
  rw [e] at hl
  simp only [hlFormulaAt, hl, Option.map_some, Option.some.injEq] at fa
  rw [← hf, fa]

theorem hlSourceAsm_formulas {P : HlProof} {G : ISet} {nf : Int × HlFormula} (h : hlSourceAsm P G nf) :
    nf.2 ∈ hlAssumptionFormulas P G := by
  obtain ⟨hG, l, hl, hj, hf⟩ := h
  simp only [hlAssumptionFormulas, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨l, ⟨hlLookupLine_in_set hl, by rw [hlLookupLine_number hl]; exact hG, hj⟩, hf⟩

theorem hlSourceAsm_constants {P : HlProof} {G : ISet} {d : HlDerivation}
    (h : ∀ nf ∈ hlOpenAssumptions d, hlSourceAsm P G nf) {c : HlName}
    (hc : c ∈ hlConstantsInScope (hlOpenFormulas d)) : c ∈ hlAssumptionConstants P G := by
  simp only [hlConstantsInScope, hlOpenFormulas, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, ⟨nf, hnf, rfl⟩, hc⟩ := hc
  exact (hlAssumptionFormulas_constants P G c).1 ⟨_, hlSourceAsm_formulas (h nf hnf), hc⟩

theorem hlSourceAsm_referenced_constants {P : HlProof} {G : ISet} {d : HlDerivation} {a : Int}
    (h : ∀ nf ∈ hlOpenAssumptions d, hlSourceAsm P G nf) {c : HlName}
    (hc : c ∈ hlConstantsInScope ((hlDropAssumption a (hlOpenAssumptions d)).map (·.2))) :
    c ∈ hlReferencedConstants P (G.erase a) := by
  simp only [hlConstantsInScope, hlDropAssumption, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hc
  obtain ⟨_, ⟨nf, ⟨hnf, ne⟩, rfl⟩, hc⟩ := hc
  obtain ⟨hG, l, hl, -, hf⟩ := h nf hnf
  simp only [hlReferencedConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Function.comp]
  refine ⟨l, ⟨hlLookupLine_in_set hl, ?_⟩, by rw [hf]; exact hc⟩
  rw [hlLookupLine_number hl]; exact ISet.mem_erase.2 ⟨hG, ne⟩

def hlTreeRepresents (P : HlProof) (n : Int) (d : HlDerivation) : Prop :=
  hlDerivationOK d = true ∧ hlFormulaAt P n = some d.formula ∧
    ∀ nf ∈ hlOpenAssumptions d, hlSourceAsm P (hlPaperDependencyAt P n) nf

/-! ## Every successful checked unfolding is a correct derivation -/

theorem hlPaperDependencyAt_lookup {P : HlProof} {n : Int} {l : HlLine} (h : hlLookupLine P n = some l) :
    hlPaperDependencyAt P n = l.hlReferences := by
  simp [hlPaperDependencyAt, hlReferencesAt, h]

/-- Isabelle's `list_all2` step: the sequenced children each represent their cited line. -/
theorem hlTreeRepresents_list {P : HlProof} {g : Int → Option HlDerivation}
    (rep : ∀ m e, g m = some e → hlTreeRepresents P m e) : ∀ (ns : List Int) (ds : List HlDerivation),
    hlSequenceOptions (ns.map g) = some ds →
    hlListOK ds = true ∧ ds.map HlDerivation.formula = hlMapFilter (hlFormulaAt P) ns ∧
      ∀ nf ∈ hlListOpen ds, hlSourceAsm P (hlReferenceUnion P ns) nf
  | [], ds, h => by
      simp only [List.map_nil, hlSequenceOptions, Option.some.injEq] at h; subst h
      exact ⟨rfl, rfl, fun _ h => by simp [hlListOpen] at h⟩
  | n :: ns, ds, h => by
      simp only [List.map_cons] at h
      cases hx : g n with
      | none => rw [hx] at h; cases h
      | some d =>
          rw [hx] at h
          cases hs : hlSequenceOptions (ns.map g) with
          | none => rw [hlSequenceOptions, hs] at h; cases h
          | some es =>
              rw [hlSequenceOptions, hs] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨ok, fa, op⟩ := rep n d hx
              obtain ⟨ok', fa', op'⟩ := hlTreeRepresents_list rep ns es hs
              obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.1 fa
              rw [hlPaperDependencyAt_lookup hl] at op
              refine ⟨by simp [hlListOK, ok, ok'], by simp [hlMapFilter, fa, fa'], fun nf hnf => ?_⟩
              rw [hlReferenceUnion_cons, hlRefsF_lookup hl]
              simp only [hlListOpen, List.mem_append] at hnf
              rcases hnf with h | h
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inl hx)) (op nf h)
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inr hx)) (op' nf h)

theorem hlRepresents_node {P : HlProof} {n : Int} {l : HlLine} {r : HlDRule} (hl : hlLookupLine P n = some l)
    (ok : hlRuleOK' l.hlFormula r = true) (op : ∀ nf ∈ hlRuleOpen l.hlFormula r, hlSourceAsm P l.hlReferences nf) :
    hlTreeRepresents P n (.mk l.hlFormula r) :=
  ⟨ok, by simp [hlFormulaAt, hl, HlDerivation.formula], by
    rw [hlPaperDependencyAt_lookup hl]; exact op⟩

set_option linter.unusedSimpArgs false in
theorem hlUnfoldDerivation_represents {P : HlProof} (correct : hlCorrect P = true) :
    ∀ (fuel : Nat) (n : Int) (d : HlDerivation), hlUnfoldDerivation fuel P n = some d → hlTreeRepresents P n d
  | 0, _, _, h => by simp [hlUnfoldDerivation] at h
  | fuel + 1, n, d, hu => by
      have IH := hlUnfoldDerivation_represents correct fuel
      have child : ∀ m e lm, hlUnfoldDerivation fuel P m = some e → hlLookupLine P m = some lm →
          hlDerivationOK e = true ∧ e.formula = lm.hlFormula ∧
            ∀ nf ∈ hlOpenAssumptions e, hlSourceAsm P lm.hlReferences nf := fun m e lm he hlm => by
        obtain ⟨ok, fa, op⟩ := IH m e he
        simp only [hlFormulaAt, hlm, Option.map_some, Option.some.injEq] at fa
        rw [hlPaperDependencyAt_lookup hlm] at op
        exact ⟨ok, fa.symm, op⟩
      have lk : ∀ m, (hlLookupLine P m).isSome = true → ∃ lm, hlLookupLine P m = some lm :=
        fun m h => Option.isSome_iff_exists.1 h
      simp only [hlUnfoldDerivation] at hu
      cases hl : hlLookupLine P n with
      | none => simp [hl] at hu
      | some l =>
        simp only [hl] at hu
        have rule : hlRuleOK P l = true := by
          have := List.all_eq_true.1 correct l (hlLookupLine_in_set hl)
          simp only [hlLineOK, Bool.and_eq_true] at this; exact this.2
        have num := hlLookupLine_number hl
        have deps := hlRuleOK_expectedReferences rule
        have ex := fun m (hm : m ∈ hlCitedLines l.hlJustification) => lk m (hlRuleOK_cited_exists rule hm)
        have inU : ∀ {m : Int} {lm : HlLine} {ns : List Int}, hlLookupLine P m = some lm → m ∈ ns →
            ∀ x ∈ lm.hlReferences, x ∈ hlReferenceUnion P ns := fun hlm hm x hx =>
          hlReferenceUnion_mem.2 ⟨_, hm, by rw [hlRefsF_lookup hlm]; exact hx⟩
        cases hj : l.hlJustification with
        | assumption =>
            simp only [hj] at hu
            have refs := deps (by rw [hj]; nofun)
            simp only [hj, hlExpectedReferences, num] at refs
            have src : hlSourceAsm P l.hlReferences (n, l.hlFormula) :=
              ⟨by rw [refs]; exact ISet.mem_single.2 rfl, l, hl, hj, rfl⟩
            simp only [Option.some.injEq] at hu; subst hu
            split <;> exact hlRepresents_node hl rfl (fun nf h => by
              simp only [hlRuleOpen, List.mem_singleton] at h; subst h; exact src)
        | dn m | andElim m | orIntro m | forallElim m | existsIntro m | forallIntro m | qn m =>
            simp only [hj] at hu
            have cm : m ∈ hlCitedLines l.hlJustification := by simp [hj, hlCitedLines]
            obtain ⟨lm, hlm⟩ := ex m cm
            obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hu
            obtain ⟨oke, fe, ope⟩ := child m e lm he hlm
            have refs := deps (by rw [hj]; nofun)
            have r := rule
            simp only [hlRuleOK, hj, hlm] at r
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [hlRuleOK', oke, fe, Bool.true_and]
              first
                | (unfold hlExistsIntroStep; dsimp only; simp only [Bool.and_eq_true] at r ⊢; exact r.1)
                | (simp only [Bool.and_eq_true, decide_eq_true_eq] at r; simp only [decide_eq_true_eq]; exact r.1)
                | (simp only [Bool.and_eq_true] at r; exact r.1)
                | (split at r <;> split <;> simp_all)
                | (unfold hlForallElimStep; split at r <;> simp_all)
                | (unfold hlExistsIntroStep; split at r <;> simp_all)
                | (unfold hlForallIntroStep
                   simp only [Bool.and_eq_true] at r ⊢
                   refine ⟨r.1, ?_⟩
                   have r2 := r.2
                   split
                   · rename_i cs hcs
                     simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at r2 ⊢
                     refine ⟨r2.1.1, fun xc hx hc => r2.1.2 xc hx ?_⟩
                     exact hlSourceAsm_constants ope hc
                   · rename_i hcs; simp [hcs] at r2)
            · simp only [hlRuleOpen] at h
              rw [refs, hj] at *
              exact hlSourceAsm_mono (inU hlm (by simp [hlCitedLines])) (ope nf h)
        | mp m k | mt m k | andIntro m k | eqElim m k | iffIntro m k | iffElim m k =>
            simp only [hj] at hu
            have cm : m ∈ hlCitedLines l.hlJustification := by simp [hj, hlCitedLines]
            have ck : k ∈ hlCitedLines l.hlJustification := by simp [hj, hlCitedLines]
            obtain ⟨lm, hlm⟩ := ex m cm
            obtain ⟨lk, hlk⟩ := ex k ck
            cases h1 : hlUnfoldDerivation fuel P m <;> cases h2 : hlUnfoldDerivation fuel P k <;>
              simp only [h1, h2, reduceCtorEq, Option.some.injEq] at hu
            rename_i e1 e2
            subst hu
            obtain ⟨ok1, f1, op1⟩ := child m e1 lm h1 hlm
            obtain ⟨ok2, f2, op2⟩ := child k e2 lk h2 hlk
            have refs := deps (by rw [hj]; nofun)
            have r := rule
            simp only [hlRuleOK, hj, hlm, hlk] at r
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [hlRuleOK', ok1, ok2, f1, f2, Bool.true_and]
              first
                | (simp only [decide_eq_true_eq] at r ⊢; exact r.1)
                | (split at r <;> simp_all; done)
                | (generalize l.hlFormula = C at r ⊢
                   cases C <;> simp only at r ⊢ <;> (try simp at r; done) <;>
                   generalize lm.hlFormula = A at r ⊢ <;> generalize lk.hlFormula = B at r ⊢ <;>
                   cases A <;> (try simp at r; done) <;> cases B <;>
                   simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at r ⊢ <;>
                   (try simp at r; done) <;>
                   first | exact ⟨r.1, r.2.1, r.2.2.1⟩ | exact ⟨r.1, r.2.1⟩ | simp_all)
            · simp only [hlRuleOpen, List.mem_append] at h
              rw [refs, hj] at *
              rcases h with h | h
              · exact hlSourceAsm_mono (inU hlm (by simp [hlCitedLines])) (op1 nf h)
              · exact hlSourceAsm_mono (inU hlk (by simp [hlCitedLines])) (op2 nf h)
        | cp a c | raa a c =>
            simp only [hj] at hu
            obtain ⟨la, hla⟩ := ex a (by simp [hj, hlCitedLines])
            obtain ⟨lc, hlc⟩ := ex c (by simp [hj, hlCitedLines])
            cases h1 : hlFormulaAt P a <;> cases h2 : hlUnfoldDerivation fuel P c <;>
              simp only [h1, h2, reduceCtorEq, Option.some.injEq] at hu
            rename_i asm body
            subst hu
            have fa : la.hlFormula = asm := by simpa [hlFormulaAt, hla] using h1
            have na := hlLookupLine_number hla
            obtain ⟨okb, fb, opb⟩ := child c body lc h2 hlc
            have refs := deps (by rw [hj]; nofun)
            have r := rule
            simp only [hlRuleOK, hj, hla, hlc, Bool.and_eq_true, decide_eq_true_eq] at r
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [hlRuleOK', okb, fb, hlSourceAsm_discharge opb h1, Bool.true_and, Bool.and_eq_true,
                decide_eq_true_eq]
              rw [← fa]
              first | exact r.2.1 | exact ⟨r.1.1.2, r.1.2⟩
            · simp only [hlRuleOpen, hlDropAssumption, List.mem_filter, decide_eq_true_eq] at h
              rw [refs, hj]
              simp only [hlExpectedReferences, hlRefsF_lookup hlc]
              exact hlSourceAsm_erase (opb nf h.1) h.2
        | orElim d0 a1 c1 a2 c2 =>
            simp only [hj] at hu
            obtain ⟨ld, hld⟩ := ex d0 (by simp [hj, hlCitedLines])
            obtain ⟨la1, hla1⟩ := ex a1 (by simp [hj, hlCitedLines])
            obtain ⟨lc1, hlc1⟩ := ex c1 (by simp [hj, hlCitedLines])
            obtain ⟨la2, hla2⟩ := ex a2 (by simp [hj, hlCitedLines])
            obtain ⟨lc2, hlc2⟩ := ex c2 (by simp [hj, hlCitedLines])
            cases h0 : hlUnfoldDerivation fuel P d0 <;> cases h1 : hlFormulaAt P a1 <;>
              cases h2 : hlUnfoldDerivation fuel P c1 <;> cases h3 : hlFormulaAt P a2 <;>
              cases h4 : hlUnfoldDerivation fuel P c2 <;>
              simp only [h0, h1, h2, h3, h4, reduceCtorEq, Option.some.injEq] at hu
            rename_i dd f1 b1 f2 b2
            subst hu
            have fa1 : la1.hlFormula = f1 := by simpa [hlFormulaAt, hla1] using h1
            have fa2 : la2.hlFormula = f2 := by simpa [hlFormulaAt, hla2] using h3
            obtain ⟨okd, fd, opd⟩ := child d0 dd ld h0 hld
            obtain ⟨ok1, fb1, op1⟩ := child c1 b1 lc1 h2 hlc1
            obtain ⟨ok2, fb2, op2⟩ := child c2 b2 lc2 h4 hlc2
            have refs := deps (by rw [hj]; nofun)
            have r := rule
            simp only [hlRuleOK, hj, hld, hla1, hlc1, hla2, hlc2, Bool.and_eq_true, decide_eq_true_eq] at r
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [hlRuleOK', okd, ok1, ok2, fd, fb1, fb2, hlSourceAsm_discharge op1 h1,
                hlSourceAsm_discharge op2 h3, Bool.true_and, decide_eq_true_eq]
              rw [← fa1, ← fa2]
              obtain ⟨⟨⟨-, -, e1, e2⟩, m⟩, -⟩ := r
              refine ⟨e1, e2, ?_⟩
              split at m
              · rename_i p q hpq
                simp only [decide_eq_true_eq] at m
                rw [hpq]
                rcases m with ⟨x, y⟩ | ⟨x, y⟩ <;> subst x y <;> simp
              · cases m
            · simp only [hlRuleOpen, hlDropAssumption, List.mem_filter, List.mem_append,
                decide_eq_true_eq] at h
              rw [refs, hj]
              simp only [hlExpectedReferences, hlRefsF_lookup hld, hlRefsF_lookup hlc1,
                hlRefsF_lookup hlc2]
              rcases h with (h | h) | h
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inl (ISet.mem_union.2 (.inl hx)))) (opd nf h)
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inl (ISet.mem_union.2 (.inr hx))))
                  (hlSourceAsm_erase (op1 nf h.1) h.2)
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inr hx)) (hlSourceAsm_erase (op2 nf h.1) h.2)
        | existsElim m a c =>
            simp only [hj] at hu
            obtain ⟨lm, hlm⟩ := ex m (by simp [hj, hlCitedLines])
            obtain ⟨la, hla⟩ := ex a (by simp [hj, hlCitedLines])
            obtain ⟨lc, hlc⟩ := ex c (by simp [hj, hlCitedLines])
            cases h0 : hlUnfoldDerivation fuel P m <;> cases h1 : hlFormulaAt P a <;>
              cases h2 : hlUnfoldDerivation fuel P c <;>
              simp only [h0, h1, h2, reduceCtorEq, Option.some.injEq] at hu
            rename_i sd asm body
            subst hu
            have fa : la.hlFormula = asm := by simpa [hlFormulaAt, hla] using h1
            have na := hlLookupLine_number hla
            obtain ⟨oks, fs, ops⟩ := child m sd lm h0 hlm
            obtain ⟨okb, fb, opb⟩ := child c body lc h2 hlc
            have refs := deps (by rw [hj]; nofun)
            have r := rule
            simp only [hlRuleOK, hj, hlm, hla, hlc, Bool.and_eq_true, decide_eq_true_eq] at r
            obtain ⟨⟨hs, -⟩, r2⟩ := r
            -- the last conjunct of the rule, read through both matches
            have fin : l.hlFormula = lc.hlFormula := by
              split at r2
              · split at r2
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at r2; exact r2.2.1
                · cases r2
              · cases r2
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [hlRuleOK', oks, okb, fs, fb, fin, hlSourceAsm_discharge opb h1, Bool.true_and,
                decide_true]
              rw [← fa]
              unfold hlExistsElimStep
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨hs, ?_⟩
              split
              · rename_i k hk
                simp only [hk] at r2
                split
                · rename_i cs hcs
                  simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at r2 ⊢
                  refine ⟨r2.1.1, fun w hw => ⟨(r2.1.2 w hw).1, fun hc => (r2.1.2 w hw).2 ?_⟩⟩
                  rw [na]; exact hlSourceAsm_referenced_constants opb hc
                · rename_i hcs; simp [hcs] at r2
              · rename_i hk; simp [hk] at r2
            · simp only [hlRuleOpen, hlDropAssumption, List.mem_filter, List.mem_append,
                decide_eq_true_eq] at h
              rw [refs, hj]
              simp only [hlExpectedReferences, hlRefsF_lookup hlm, hlRefsF_lookup hlc]
              rcases h with h | h
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inl hx)) (ops nf h)
              · exact hlSourceAsm_mono (fun x hx => ISet.mem_union.2 (.inr hx)) (hlSourceAsm_erase (opb nf h.1) h.2)
        | eqIntro | lem =>
            simp only [hj, Option.some.injEq] at hu
            subst hu
            have r := rule
            simp only [hlRuleOK, hj] at r
            refine hlRepresents_node hl ?_ (fun nf h => by simp [hlRuleOpen] at h)
            simp only [hlRuleOK']
            first
              | exact r
              | (split at r <;> simp_all)
        | propTaut ms =>
            simp only [hj] at hu
            obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 hu
            obtain ⟨okl, fl, opl⟩ := hlTreeRepresents_list IH ms ds hds
            have r := rule
            simp only [hlRuleOK, hj, Bool.and_eq_true, decide_eq_true_eq] at r
            refine hlRepresents_node hl ?_ (fun nf h => ?_)
            · simp only [Function.comp, hlRuleOK', okl, fl, Bool.true_and]; exact r.1.2
            · simp only [hlRuleOpen] at h; rw [r.2]; exact opl nf h

/-! ## The complete source-to-tree guarantee -/

theorem hlToDerivation_correct {P : HlProof} {d : HlDerivation} (h : hlToDerivation P = some d) :
    hlDerivationOK d = true ∧ hlConclusion P = some d.formula ∧
      ∀ f ∈ (hlPremisesOf d).map (·.2), f ∈ hlOpenPremises P := by
  have conc := hlToDerivation_conclusion h
  unfold hlToDerivation at h
  split at h; · cases h
  rename_i hc
  have ne : P ≠ [] := fun e => hc (.inl e)
  have correct : hlCorrect P = true := (Classical.not_not.1 (not_or.1 hc).2).1
  rw [List.getLast?_eq_some_getLast ne] at h
  simp only [Option.map_some, Option.getD_some, Option.map_eq_some_iff] at h
  obtain ⟨raw, hraw, rfl⟩ := h
  have lookup := hlCorrect_lookup_self correct (List.getLast_mem ne)
  obtain ⟨ok, -, op⟩ := hlUnfoldDerivation_represents correct _ _ _ hraw
  rw [hlPaperDependencyAt_lookup lookup] at op
  refine ⟨by simpa using ok, conc, fun f hf => ?_⟩
  obtain ⟨nf, hnf, rfl⟩ := List.mem_map.1 hf
  rw [hlClassifyAssumptions_root_premises] at hnf
  rw [hlOpenPremises_as_assumption_formulas ne]
  exact hlSourceAsm_formulas (op nf hnf)

theorem hlVerifiedCorrect_toDerivation {P : HlProof} (v : hlVerifiedCorrect P) (ne : P ≠ []) :
    ∃ d, hlToDerivation P = some d ∧ hlDerivationOK d = true ∧ hlConclusion P = some d.formula ∧
      ∀ f ∈ (hlPremisesOf d).map (·.2), f ∈ hlOpenPremises P := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hlToDerivation_total v ne)
  exact ⟨d, hd, hlToDerivation_correct hd⟩

theorem hlPaperCorrect_toDerivation {P : HlProof} (pc : hlPaperCorrect P) (ne : P ≠ []) :
    ∃ d, hlToDerivation P = some d ∧ hlDerivationOK d = true ∧ hlConclusion P = some d.formula ∧
      ∀ f ∈ (hlPremisesOf d).map (·.2), f ∈ hlOpenPremises P :=
  hlVerifiedCorrect_toDerivation (hlPaperCorrect_verified pc) ne

end LF
