/-
Port of LF_HLW_Construct.thy, part 2: the scope-based check on the emitted proof
(`hlEmitDerivationFuel_scopeOK`).  A line whose rule is neither ∀I nor ∃E passes the scope-based
check because it passes the dependency-based one; boxes, ∀I, and ∃E are the work here.
-/
import LemmonFitch.HL.Construct

namespace LF
open HlFormula HlTerm HlLine

/-! ## Lines that do not read the assumption source -/

theorem hlItemsOKG_line {F : HlFitchProof} {Q : HlProof} {m : Int} {p : HlFormula} {r : HlFRule}
    (hc : hlItemsCtx Q [.line m p r]) (ho : hlItemsOK Q [.line m p r])
    (nf : ∀ k, r ≠ .forallI k) (ne : ∀ k s, r ≠ .existsE k s) : hlItemsOKG F Q [.line m p r] := by
  intro t ht l hl
  simp only [hlFlattenFitch_line, show hlFlattenFitch [] = [] from rfl, List.mem_singleton] at ht
  subst ht
  obtain ⟨-, jl, -⟩ := hlItemsCtx_line hc hl
  refine hlRuleOKG_of_hlRuleOK (ho _ (by simp) l hl) (fun k e => nf k ?_) (fun k a c e => ne k (a, c) ?_)
  · exact hlToLemmonRule_ForallIntro (jl ▸ e)
  · exact hlToLemmonRule_ExistsElim (jl ▸ e)

theorem hlItemsOKG_sub {F : HlFitchProof} {Q : HlProof} {a : Int} {p : HlFormula} {B : HlFitchProof}
    (hc : hlItemsCtx Q [.sub a p B]) (ho : hlItemsOK Q [.sub a p B]) (hb : hlItemsOKG F Q B) :
    hlItemsOKG F Q [.sub a p B] := by
  intro t ht l hl
  simp only [hlFlattenFitch_sub, show hlFlattenFitch [] = [] from rfl, List.append_nil, List.mem_cons] at ht
  rcases ht with rfl | ht
  · obtain ⟨⟨la, hla, -, jla, -, -⟩, -⟩ := hlItemsCtx_sub hc
    rw [hla] at hl; cases hl
    exact hlRuleOKG_of_hlRuleOK (ho (a, p, .assume) (by simp) _ hla) (by rw [jla]; nofun) (by rw [jla]; nofun)
  · exact hb t ht l hl

theorem hlCloseBox_okG {F : HlFitchProof} {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (hc : hlItemsCtx Q (hlCloseBox a bf bi bl n1).1) (ho : hlItemsOK Q (hlCloseBox a bf bi bl n1).1)
    (inner : hlItemsOKG F Q bi) : hlItemsOKG F Q (hlCloseBox a bf bi bl n1).1 := by
  unfold hlCloseBox at hc ho ⊢
  split at hc
  · rename_i c
    rw [ite_pos' c] at ho ⊢
    exact hlItemsOKG_line hc ho nofun nofun
  · rename_i c
    rw [ite_neg' c]; exact inner

/-! ## Scope records of boxes -/

theorem hlScopeRecOK_sub {F : HlFitchProof} {S : ISet} {k : Int} {p : HlFormula} {B : HlFitchProof}
    (h : hlScopeRecOK F S [.sub k p B]) :
    hlFitchScopeOf F k = S.insert k ∧ hlScopeRecOK F (S.insert k) B := by
  simp only [hlScopeRecOK, hlFitchScopeRecord, hlFitchScopeRecordItem, List.append_nil, List.mem_cons,
    forall_eq_or_imp] at h
  exact h

theorem hlCloseBox_rec {F : HlFitchProof} {S : ISet} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlScopeRecOK F S (hlCloseBox a bf bi bl n1).1) : hlScopeRecOK F S bi := by
  unfold hlCloseBox at h
  split at h
  · rename_i c; rw [c.1]; intro q hq; simp [hlFitchScopeRecord] at hq
  · exact h

theorem hlScopeRecOK_line {F : HlFitchProof} {S : ISet} {m : Int} {p : HlFormula} {r : HlFRule}
    (h : hlScopeRecOK F S [.line m p r]) : hlFitchScopeOf F m = S := by
  simp only [hlScopeRecOK, hlFitchScopeRecord, hlFitchScopeRecordItem, List.append_nil, List.mem_singleton,
    forall_eq] at h
  exact h

/-- The line a box's citation names lies directly in the box, so its scope is the box's. -/
theorem hlCloseBox_lastScope {F : HlFitchProof} {S : ISet} {fs : List Unit} {base : Nat}
    {env : HlLayoutEnvironment} {scope : List HlFormula} {k : Int} {cnt : Nat} {p : HlFormula} {body : HlDerivation}
    (h : hlScopeRecOK F S [.sub k p (hlCloseBox k body.formula
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).1
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).2.1
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).2.2.1).1]) :
    hlFitchScopeOf F (hlCloseBox k body.formula
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).1
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).2.1
      (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).2.2.1).2.1 = S.insert k := by
  obtain ⟨hk, hb⟩ := hlScopeRecOK_sub h
  unfold hlCloseBox at hb ⊢
  split at hb
  · rename_i c; rw [ite_pos' c]; exact hlScopeRecOK_line hb
  · rename_i c
    rw [ite_neg' c]
    rcases hlEmitDerivationFuel_last fs base env scope (k + 1) cnt body with e | ⟨j, hl, -⟩
    · have : (hlEmitDerivationFuel fs base env scope (k + 1) cnt body).2.1 = k := by
        exact Classical.byContradiction fun ne => c ⟨e, ne⟩
      rw [this]; exact hk
    · obtain ⟨init, hi⟩ := List.getLast?_eq_some_iff.1 hl
      rw [hi, hlScopeRecOK, hlFitchScopeRecord_append] at hb
      refine hb (_, _) (List.mem_append_right _ ?_)
      simp [hlFitchScopeRecord, hlFitchScopeRecordItem]
      rfl
/-! ## The scope invariant -/

/-- The constants of the recorded scope's assumptions lie in the emitter's scope formulas. -/
def hlScopeInv (Q : HlProof) (S : ISet) (scope : List HlFormula) : Prop :=
  (∀ c ∈ hlAssumptionConstants Q S, c ∈ hlConstantsInScope scope) ∧
    ∀ c ∈ hlReferencedConstants Q S, c ∈ hlConstantsInScope scope

theorem hlScopeInv_box {Q : HlProof} (nd : (Q.map hlLineNumber).Nodup) {S : ISet} {scope : List HlFormula}
    {k : Int} {la : HlLine} (hla : hlLookupLine Q k = some la) (inv : hlScopeInv Q S scope) :
    hlScopeInv Q (S.insert k) (la.hlFormula :: scope) := by
  have up : ∀ c, c ∈ hlConstantsInScope scope ∨ c ∈ hlConstantsInFormula la.hlFormula →
      c ∈ hlConstantsInScope (la.hlFormula :: scope) := fun c h => by
    simp only [hlConstantsInScope, List.flatMap_cons, List.mem_append] at h ⊢
    exact h.elim .inr .inl
  refine ⟨fun c hc => up c ?_, fun c hc => up c ?_⟩
  · exact (hlAssumptionConstants_insert nd hla hc).imp_left (inv.1 c)
  · exact (hlReferencedConstants_insert nd hla hc).imp_left (inv.2 c)

theorem hlItemsOK_sub_body {Q : HlProof} {a : Int} {p : HlFormula} {B : HlFitchProof}
    (h : hlItemsOK Q [.sub a p B]) : hlItemsOK Q B := fun t ht => h t (by simp [ht])

theorem hlCloseBox_ok_inner {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlItemsOK Q (hlCloseBox a bf bi bl n1).1) : hlItemsOK Q bi := by
  unfold hlCloseBox at h
  split at h
  · rename_i c; rw [c.1]; intro t ht; simp [hlFlattenFitch] at ht
  · exact h

/-- The scope-based check for a box, given it for the box's body. -/
theorem hlBox_okG {F : HlFitchProof} {Q : HlProof} (nd : (Q.map hlLineNumber).Nodup) {fs : List Unit} {base : Nat}
    (IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count S, hlDerivationOK e = true →
      hlEmitCtx Q env first e → hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
      hlItemsOK Q (hlEmitDerivationFuel fs base env scope first count e).1 → HlNamesBelow base count e →
      hlScopeBelow base count scope → hlScopeRecOK F S (hlEmitDerivationFuel fs base env scope first count e).1 →
      hlScopeInv Q S scope → hlItemsOKG F Q (hlEmitDerivationFuel fs base env scope first count e).1)
    {env : HlLayoutEnvironment} {scope : List HlFormula} {S : ISet} {k : Int} {cnt : Nat} {a : Int}
    {af : HlFormula} {body : HlDerivation} (sb : hlDerivationSize body < fs.length)
    (okb : hlDerivationOK body = true) (disc : hlDischargeOK a af body = true) (below : hlEnvBelow env k)
    (cov : hlBoxCov Q env a body) (nbb : HlNamesBelow base cnt body) (sbs : hlScopeBelow base cnt scope)
    (pform : ∀ c ∈ hlConstantsInFormula af, c.length < base + cnt) (inv : hlScopeInv Q S scope) :
    let r := hlEmitDerivationFuel fs base ((a, k, af) :: env) (af :: scope) (k + 1) cnt body
    let c := hlCloseBox k body.formula r.1 r.2.1 r.2.2.1
    hlItemsCtx Q [.sub k af c.1] → hlItemsOK Q [.sub k af c.1] → hlScopeRecOK F S [.sub k af c.1] →
      hlItemsOKG F Q [.sub k af c.1] ∧ ∃ lc, hlLookupLine Q c.2.1 = some lc ∧ lc.hlFormula = body.formula ∧
        hlRefsF Q c.2.1 = lc.hlReferences := by
  intro r c hsub hok hrec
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
  have obi := hlCloseBox_ok_inner (hlItemsOK_sub_body hok)
  have rbi := hlCloseBox_rec (hlScopeRecOK_sub hrec).2
  have invb : hlScopeInv Q (S.insert k) (af :: scope) := fla ▸ hlScopeInv_box nd hla inv
  have IHb := IH body sb _ _ (k + 1) cnt _ okb ctxb hbi obi nbb (hlScopeBelow_cons sbs pform) rbi invb
  have blf : hlLookF Q r.2.1 = some body.formula := hlEmitDerivationFuel_returns_formula sb ctxb.2 hbi.1
  exact ⟨hlItemsOKG_sub hsub hok (hlCloseBox_okG hcb (hlItemsOK_sub_body hok) IHb),
    hlLookF_some (hlCloseBox_form hcb blf)⟩

/-! ## The scope-based check on the emitted proof -/

theorem hlEmitDerivationFuel_scopeOK (Q : HlProof) (F : HlFitchProof) (nd : (Q.map hlLineNumber).Nodup)
    {base : Nat} (pos : 0 < base) :
    ∀ (fuel : List Unit) (d : HlDerivation), hlDerivationSize d < fuel.length →
    ∀ (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int) (count : Nat) (S : ISet),
    hlDerivationOK d = true → hlEmitCtx Q env first d →
    hlItemsCtx Q (hlEmitDerivationFuel fuel base env scope first count d).1 →
    hlItemsOK Q (hlEmitDerivationFuel fuel base env scope first count d).1 →
    HlNamesBelow base count d → hlScopeBelow base count scope →
    hlScopeRecOK F S (hlEmitDerivationFuel fuel base env scope first count d).1 → hlScopeInv Q S scope →
      hlItemsOKG F Q (hlEmitDerivationFuel fuel base env scope first count d).1
  | [], _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: fs, .mk phi rule, hsz, env, scope, first, count, S, ok, ctx, hi, ho, nb, sbs, hr, inv => by
      have hsz' : hlRuleSize rule < fs.length := by
        simp only [hlDerivationSize, List.length_cons] at hsz; omega
      have IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count S, hlDerivationOK e = true →
          hlEmitCtx Q env first e → hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
          hlItemsOK Q (hlEmitDerivationFuel fs base env scope first count e).1 → HlNamesBelow base count e →
          hlScopeBelow base count scope →
          hlScopeRecOK F S (hlEmitDerivationFuel fs base env scope first count e).1 → hlScopeInv Q S scope →
          hlItemsOKG F Q (hlEmitDerivationFuel fs base env scope first count e).1 :=
        fun e he => hlEmitDerivationFuel_scopeOK Q F nd pos fs e he
      have RV : ∀ env scope first count e, hlDerivationSize e < fs.length → hlFormCtx Q env e →
          hlItemsCtx Q (hlEmitDerivationFuel fs base env scope first count e).1 →
          ∃ lk, hlLookupLine Q (hlEmitDerivationFuel fs base env scope first count e).2.1 = some lk ∧
            lk.hlFormula = e.formula ∧
            hlRefsF Q (hlEmitDerivationFuel fs base env scope first count e).2.1 = lk.hlReferences :=
        fun env scope first count e se fc h => hlLookF_some (hlEmitDerivationFuel_returns_formula se fc h.1)
      have NB : ∀ e ∈ hlSubDerivations rule, ∀ ct, count ≤ ct → HlNamesBelow base ct e :=
        fun e he ct le => hlNamesBelow_mono (hlNamesBelow_sub nb (hlDerivationConstants_sub he)) le
      have NF : ∀ p ∈ hlRuleFormulas rule, ∀ c ∈ hlConstantsInFormula p, c.length < base + count :=
        fun p hp c hc => nb c (by
          simp only [hlDerivationConstants, hlDerivationFormulas, List.flatMap_cons, List.mem_append,
            List.mem_flatMap]
          exact .inr ⟨p, hp, hc⟩)
      have CL := hlEmitDerivationFuel_count_le fs base
      have SL := hlEmitDerivationFuel_start_le fs base
      have ok' : hlRuleOK' phi rule = true := by simpa only [hlDerivationOK] using ok
      have opn : ∀ nf ∈ hlRuleOpen phi rule, nf ∈ hlOpenAssumptions (.mk phi rule) := fun nf h => by
        simpa [hlOpenAssumptions] using h
      cases rule with
      | assume i | premise i => simp [hlEmitDerivationFuel, hlItemsOKG, hlFlattenFitch]
      | eqI | lem =>
          simp only [hlEmitDerivationFuel] at hi ho ⊢
          exact hlItemsOKG_line hi ho nofun nofun
      | dn e | andE e | orI e | forallE e | existsI e | qn e =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append] at ho
          rw [hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append]
          have se : hlDerivationSize e < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have oke : hlDerivationOK e = true := by
            have h := ok'; simp only [hlRuleOK', Bool.and_eq_true] at h; exact h.1
          have ce : hlEmitCtx Q env first e :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simpa [hlRuleOpen] using h)) (Int.le_refl _)
          exact ⟨IH e se env scope first count S oke ce hi.1 ho.1
            (NB e (by simp [hlSubDerivations]) count (Nat.le_refl _)) sbs hr.1 inv,
            hlItemsOKG_line hi.2 ho.2 nofun nofun⟩
      | mp e1 e2 | mt e1 e2 | andI e1 e2 | eqE e1 e2 | iffI e1 e2 | iffE e1 e2 =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [hlItemsOK_append, hlItemsOK_append] at ho
          rw [hlScopeRecOK_append, hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append, hlItemsOKG_append]
          have s1 : hlDerivationSize e1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize e2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have ok12 : hlDerivationOK e1 = true ∧ hlDerivationOK e2 = true := by
            have h := ok'; simp only [hlRuleOK', Bool.and_eq_true] at h; exact h.1
          have c1 : hlEmitCtx Q env first e1 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (Int.le_refl _)
          have c2 : hlEmitCtx Q env _ e2 :=
            hlEmitCtx_sub ctx (fun nf h => opn nf (by simp [hlRuleOpen, h])) (SL env scope first count e1)
          have le1 := CL env scope first count e1
          exact ⟨⟨IH e1 s1 env scope first count S ok12.1 c1 hi.1.1 ho.1.1
              (NB e1 (by simp [hlSubDerivations]) count (Nat.le_refl _)) sbs hr.1.1 inv,
            IH e2 s2 env scope _ _ S ok12.2 c2 hi.1.2 ho.1.2 (NB e2 (by simp [hlSubDerivations]) _ le1)
              (hlScopeBelow_mono sbs le1) hr.1.2 inv⟩,
            hlItemsOKG_line hi.2 ho.2 nofun nofun⟩
      | cp a af body | raa a af body =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [show ∀ (x y : HlFItem), [x, y] = [x] ++ [y] from fun _ _ => rfl] at hi ho hr ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append] at ho
          rw [hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append]
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at h
          have sb : hlDerivationSize body < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have cov : hlBoxCov Q env a body := fun nf hnf hne =>
            have m := opn nf (by simp [hlRuleOpen, hlDropAssumption, hnf, hne])
            ⟨ctx.1.2.1 nf m, ctx.1.2.2 nf m, ctx.2 nf m⟩
          exact ⟨hlBox_okG nd IH sb (by first | exact h.1.1.1 | exact h.1.1) (by first | exact h.1.1.2 | exact h.1.2)
              ctx.1.1 cov (NB body (by simp [hlSubDerivations]) count (Nat.le_refl _)) sbs
              (NF af (by simp [hlRuleFormulas])) inv hi.1 ho.1 hr.1 |>.1,
            hlItemsOKG_line hi.2 ho.2 nofun nofun⟩
      | forallI e =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append] at ho
          rw [hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append]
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
          have nbe := NB e (by simp [hlSubDerivations]) count (Nat.le_refl _)
          have nbrep := hlNamesBelow_repair base count (hlForallRepairConstants scope phi e) e nbe
          have lec := hlRepairDerivation_count_le base count (hlForallRepairConstants scope phi e) e
          refine ⟨IH _ se env scope first _ S okD.1 ce hi.1 ho.1 nbrep (hlScopeBelow_mono sbs lec) hr.1 inv,
            fun t ht l hl => ?_⟩
          simp only [hlFlattenFitch_line, show hlFlattenFitch [] = [] from rfl, List.mem_singleton] at ht
          subst ht
          obtain ⟨lk, hk, fk, rk⟩ := RV env scope first _ _ se ce.2 hi.1
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          have okl := ho.2 _ (by simp) l hl
          have rl' := hlRefs_one rl (by simp [hlFitchCitedSubs]) (by simp) (by simp) (by simp [hlFitchCitedLines]) rk
          have jl' : l.hlJustification = .forallIntro (hlEmitDerivationFuel fs base env scope first (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).1 (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2).2.1 := by simpa [hlToLemmonRule] using jl
          have step := hlRuleOK_ForallIntro_scope okl jl' hk (H := scope) (by
            rw [fk, fl]; exact hlForallRepair_disjoint sbs nbe)
          have scopeat := hlScopeRecOK_line hr.2
          refine hlRuleOKG_ForallIntro jl' hk step (fun c hc => inv.1 c ?_) rl'
          simpa [hlScopeSrc, hlLookupLine_number hl, scopeat] using hc
      | existsE src a af body =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [show ∀ (F : HlFitchProof) (x y : HlFItem), F ++ [x, y] = F ++ [x] ++ [y] from
            fun _ _ _ => by simp] at hi ho hr ⊢
          rw [hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [hlItemsOK_append, hlItemsOK_append] at ho
          rw [hlScopeRecOK_append, hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append, hlItemsOKG_append]
          have fresh := hlExistsRepair_fresh scope ok
          have nophi : ∀ old ∈ hlExistsRepairConstants scope af src phi, old ∉ hlConstantsInFormula phi :=
            fun old h => (mem_hlExistsRepairConstants.1 h).2.2.1
          have le0 := CL env scope first count src
          have okD := hlDerivationOK_repair pos _ _ _ ok (hlNamesBelow_mono nb le0) (fun o h => (fresh o h).2)
          rw [hlRepairDerivation_ExistsE base _ _ src body af nophi] at okD
          simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true, decide_eq_true_eq] at okD
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true] at h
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
          have afb : ∀ c ∈ hlConstantsInFormula af, c.length < base +
              (hlEmitDerivationFuel fs base env scope first count src).2.2.2 := fun c hc => by
            have := NF af (by simp [hlRuleFormulas]) c hc; omega
          have lecR := hlRepairDerivation_count_le base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
            (hlExistsRepairConstants scope af src phi) body
          have sbs0 := hlScopeBelow_mono sbs le0
          have okbox := hlBox_okG nd IH sb okD.1.1.1.2 okD.1.1.2 below0 cov nbrb (hlScopeBelow_mono sbs0 lecR)
            (hlRenamePairsFormula_below afb) inv hi.1.2 ho.1.2 hr.1.2
          obtain ⟨okbox, lc, hlc, flc, rlc⟩ := okbox
          have IH0 := IH src ss env scope first count S h.1.1.1.1 cs hi.1.1 ho.1.1
            (NB src (by simp [hlSubDerivations]) count (Nat.le_refl _)) sbs hr.1.1 inv
          refine ⟨⟨IH0, okbox⟩, fun t ht l hl => ?_⟩
          simp only [hlFlattenFitch_line, show hlFlattenFitch [] = [] from rfl, List.mem_singleton] at ht
          subst ht
          obtain ⟨⟨la, hla, fla, jla, nla, -⟩, -⟩ := hlItemsCtx_sub hi.1.2
          obtain ⟨lm, hm, fm, rm⟩ := RV env scope first count src ss cs.2 hi.1.1
          obtain ⟨fl, jl, rl⟩ := hlItemsCtx_line hi.2 hl
          have okl := ho.2 _ (by simp) l hl
          simp only [hlToLemmonRule] at jl
          simp only [hlFitchDependenciesOf] at rl
          rw [rm, rlc, ← nla] at rl
          have step := hlRuleOK_ExistsElim_scope okl jl hm hla hlc (H := scope) (by
            rw [fla, fm, flc, okD.1.2]; exact hlExistsRepair_disjoint sbs0 afb)
          have scopeat := hlCloseBox_lastScope hr.1.2
          refine hlRuleOKG_ExistsElim jl hm hla hlc jla step (fun w hw => inv.2 w ?_) (by rw [fl, flc, okD.1.2]) rl
          simp only [hlScopeSrc, hlLookupLine_number hlc, scopeat] at hw
          refine hlReferencedConstants_mono (fun x hx => ?_) w hw
          rw [ISet.mem_erase, ISet.mem_insert, nla] at hx
          exact hx.1.resolve_left hx.2
      | orE d0 a1 f1 b1 a2 f2 b2 =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [show ∀ (F : HlFitchProof) (x y z : HlFItem), F ++ [x, y, z] = F ++ [x] ++ [y] ++ [z] from
            fun _ _ _ _ => by simp] at hi ho hr ⊢
          rw [hlItemsCtx_append, hlItemsCtx_append, hlItemsCtx_append] at hi
          rw [hlItemsOK_append, hlItemsOK_append, hlItemsOK_append] at ho
          rw [hlScopeRecOK_append, hlScopeRecOK_append, hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append, hlItemsOKG_append, hlItemsOKG_append]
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
          have nf1 : ∀ c ∈ hlConstantsInFormula f1, c.length < base + (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 :=
            fun c hc => by have := NF f1 (by simp [hlRuleFormulas]) c hc; omega
          have box1 := hlBox_okG nd IH s1 h.1.1.1.1.2 h.1.1.2 below1 cov1
            (NB b1 (by simp [hlSubDerivations]) _ le0) (hlScopeBelow_mono sbs le0) nf1 inv hi.1.1.2 ho.1.1.2 hr.1.1.2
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
          have nf2 : ∀ c ∈ hlConstantsInFormula f2, c.length < base + _ :=
            fun c hc => by have := NF f2 (by simp [hlRuleFormulas]) c hc; exact Nat.lt_of_lt_of_le this (Nat.add_le_add_left le1 _)
          have box2 := hlBox_okG nd IH s2 h.1.1.1.2 h.1.2 below2 cov2
            (NB b2 (by simp [hlSubDerivations]) _ le1) (hlScopeBelow_mono sbs le1) nf2 inv hi.1.2 ho.1.2 hr.1.2
          have IH0 := IH d0 s0 env scope first count S h.1.1.1.1.1 c0 hi.1.1.1 ho.1.1.1
            (NB d0 (by simp [hlSubDerivations]) count (Nat.le_refl _)) sbs hr.1.1.1 inv
          exact ⟨⟨⟨IH0, box1.1⟩, box2.1⟩, hlItemsOKG_line hi.2 ho.2 nofun nofun⟩
      | propTaut ds =>
          simp only [hlEmitDerivationFuel] at hi ho hr ⊢
          rw [hlItemsCtx_append] at hi
          rw [hlItemsOK_append] at ho
          rw [hlScopeRecOK_append] at hr
          rw [hlItemsOKG_append]
          have h := ok'
          simp only [hlRuleOK', Bool.and_eq_true] at h
          refine ⟨hlScopeOK_emit_list (fun nx ct d => hlEmitDerivationFuel fs base env scope nx ct d)
            (fun fi ct e => SL env scope fi ct e) (fun fi ct e => CL env scope fi ct e) ds first count
            (fun e he fi ct l1 l2 hd hk hq => ?_) hi.1 ho.1 hr.1, hlItemsOKG_line hi.2 ho.2 nofun nofun⟩
          have se : hlDerivationSize e < fs.length := by
            have := hlListSize_mem he; simp only [hlRuleSize] at hsz'; omega
          have ce : hlEmitCtx Q env fi e := hlEmitCtx_sub ctx (fun nf h => opn nf (by
            simp only [hlRuleOpen]; exact hlListOpen_mem he h)) l1
          exact IH e se env scope fi ct S (hlListOK_mem h.1 he) ce hd hk
            (NB e (by simpa [hlSubDerivations] using he) ct l2) (hlScopeBelow_mono sbs l2) hq inv

end LF
