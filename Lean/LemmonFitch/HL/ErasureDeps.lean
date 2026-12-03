/-
Port of LF_HLW_Erasure.thy, part 2: the dependency set of every emitted line is the set of
environment lines of its subderivation's open assumptions.  This is what the two eigenconstant
rules need: `hlForallIntroStep` states freshness against the derivation's open assumptions,
`hlRuleOK` against the assumption lines named in the dependency set.
-/
import LemmonFitch.HL.Erasure

namespace LF
open HlLine

def hlLookF (Q : HlProof) (m : Int) : Option HlFormula := (hlLookupLine Q m).map hlFormula

/-- The environment lines of a derivation's open assumptions. -/
def hlEnvImage (env : HlLayoutEnvironment) (d : HlDerivation) : ISet :=
  ISet.ofList ((hlOpenAssumptions d).map fun nf => hlEnvironmentLine env nf.1)

@[simp] theorem mem_hlEnvImage {env : HlLayoutEnvironment} {d : HlDerivation} {x : Int} :
    x ∈ hlEnvImage env d ↔ ∃ nf ∈ hlOpenAssumptions d, hlEnvironmentLine env nf.1 = x := by
  simp [hlEnvImage]

def hlEnvBelow (env : HlLayoutEnvironment) (k : Int) : Prop := ∀ q ∈ env, q.2.1 < k

theorem hlEnvBelow_mono {env : HlLayoutEnvironment} {k j : Int} (h : hlEnvBelow env k) (le : k ≤ j) :
    hlEnvBelow env j := fun q hq => Int.lt_of_lt_of_le (h q hq) le

theorem hlEnvBelow_cons {env : HlLayoutEnvironment} {k j m i : Int} {p : HlFormula} (h : hlEnvBelow env k)
    (hm : m < j) (le : k ≤ j) : hlEnvBelow ((i, m, p) :: env) j := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hm
  · exact hlEnvBelow_mono h le q hq

theorem hlEnvironmentLine_below {k i : Int} : ∀ {env : HlLayoutEnvironment}, hlEnvBelow env k →
    i ∈ env.map (·.1) → hlEnvironmentLine env i < k
  | (a, m, q) :: env, h, hi => by
      simp only [hlEnvironmentLine]
      split
      · exact h (a, m, q) List.mem_cons_self
      · rename_i hne
        have : i ∈ env.map (·.1) := by
          rcases List.mem_cons.1 hi with e | e
          · exact absurd e.symm hne
          · exact e
        exact hlEnvironmentLine_below (fun q hq => h q (List.mem_cons_of_mem _ hq)) this

/-- The bundled hypothesis carried through the emitter induction. -/
def hlDepsCtx (Q : HlProof) (env : HlLayoutEnvironment) (k : Int) (d : HlDerivation) : Prop :=
  hlEnvBelow env k ∧ (∀ nf ∈ hlOpenAssumptions d, nf.1 ∈ env.map (·.1)) ∧
    ∀ nf ∈ hlOpenAssumptions d,
      hlRefsF Q (hlEnvironmentLine env nf.1) = ISet.single (hlEnvironmentLine env nf.1)

theorem hlDepsCtx_sub {Q : HlProof} {env : HlLayoutEnvironment} {k j : Int} {d e : HlDerivation}
    (h : hlDepsCtx Q env k d) (s : ∀ nf ∈ hlOpenAssumptions e, nf ∈ hlOpenAssumptions d) (le : k ≤ j) :
    hlDepsCtx Q env j e :=
  ⟨hlEnvBelow_mono h.1 le, fun nf hnf => h.2.1 nf (s nf hnf), fun nf hnf => h.2.2 nf (s nf hnf)⟩

def hlItemsDeps (Q : HlProof) (items : HlFitchProof) : Prop :=
  ∀ t ∈ hlFlattenFitch items, hlRefsF Q t.1 = hlFitchDependenciesOf (hlRefsF Q) t.2.2 t.1

theorem hlItemsDeps_append {Q : HlProof} {F G : HlFitchProof} :
    hlItemsDeps Q (F ++ G) ↔ hlItemsDeps Q F ∧ hlItemsDeps Q G := by
  simp only [hlItemsDeps, hlFlattenFitch_append, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

theorem hlItemsDeps_line {Q : HlProof} {m : Int} {p : HlFormula} {r : HlFRule} :
    hlItemsDeps Q [.line m p r] ↔ hlRefsF Q m = hlFitchDependenciesOf (hlRefsF Q) r m := by
  simp [hlItemsDeps, hlFlattenFitch, hlFlattenFitchItem]

theorem hlItemsDeps_sub {Q : HlProof} {a : Int} {p : HlFormula} {body : HlFitchProof} :
    hlItemsDeps Q [.sub a p body] ↔ hlRefsF Q a = ISet.single a ∧ hlItemsDeps Q body := by
  simp only [hlItemsDeps, hlFlattenFitch_sub, show hlFlattenFitch [] = [] from rfl, List.append_nil,
    List.mem_cons, forall_eq_or_imp]
  simp [hlFitchDependenciesOf]

theorem hlEmitDerivationFuel_start_le (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation) :
    first ≤ (hlEmitDerivationFuel fuel base env scope first count d).2.2.1 :=
  (hlEmitDerivationFuel_allocated fuel base env scope first count d).1

theorem hlCloseBox_deps {Q : HlProof} {a bl n1 : Int} {bf : HlFormula} {bi : HlFitchProof}
    (h : hlItemsDeps Q (hlCloseBox a bf bi bl n1).1) :
    hlItemsDeps Q bi ∧ hlRefsF Q (hlCloseBox a bf bi bl n1).2.1 = hlRefsF Q bl := by
  unfold hlCloseBox at h ⊢
  split
  · rename_i c
    rw [ite_pos' c, hlItemsDeps_line] at h
    refine ⟨by rw [c.1]; simp [hlItemsDeps, hlFlattenFitch], ?_⟩
    rw [h]; ext x; simp [hlFitchDependenciesOf, hlFitchCitedLines]
  · rename_i c
    rw [ite_neg' c] at h
    exact ⟨h, rfl⟩

theorem hlCloseBox_after {a after bl : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : hlAllocated (a + 1) items after) : a + 1 ≤ (hlCloseBox a bf items bl after).2.2 :=
  (hlAllocated_closeBox h).1

/-- A plain rule cites no box, and its dependency set is the union over its cited lines. -/
theorem hlFitchDependenciesOf_plain {look : Int → ISet} {r : HlFRule} {m : Int}
    (hs : hlFitchCitedSubs r = []) (hp : r ≠ .premise) (ha : r ≠ .assume) :
    hlFitchDependenciesOf look r m = ISet.sUnion ((hlFitchCitedLines r).map look) := by
  cases r <;> simp_all [hlFitchDependenciesOf, hlFitchCitedSubs]

theorem hlOpenAssumptions_repair_fst (base count : Nat) (bad : List HlName) (e : HlDerivation) :
    (hlOpenAssumptions (hlRepairDerivation base count bad e).2.2).map (·.1) = (hlOpenAssumptions e).map (·.1) := by
  rw [hlOpenAssumptions_repair, List.map_map]; rfl

theorem hlEnvImage_of_fst {env : HlLayoutEnvironment} {d e : HlDerivation}
    (h : (hlOpenAssumptions d).map (·.1) = (hlOpenAssumptions e).map (·.1)) : hlEnvImage env d = hlEnvImage env e := by
  ext x
  have : ((hlOpenAssumptions d).map (·.1)).map (hlEnvironmentLine env) =
      ((hlOpenAssumptions e).map (·.1)).map (hlEnvironmentLine env) := by rw [h]
  simp only [List.map_map, Function.comp_def] at this
  simp only [hlEnvImage, ISet.mem_ofList, this]

theorem hlDepsCtx_of_fst {Q : HlProof} {env : HlLayoutEnvironment} {k : Int} {d e : HlDerivation}
    (h : hlDepsCtx Q env k e) (eq : (hlOpenAssumptions d).map (·.1) = (hlOpenAssumptions e).map (·.1)) :
    hlDepsCtx Q env k d := by
  have mem : ∀ nf ∈ hlOpenAssumptions d, ∃ mf ∈ hlOpenAssumptions e, mf.1 = nf.1 := by
    intro nf hnf
    have : nf.1 ∈ (hlOpenAssumptions e).map (·.1) := eq ▸ List.mem_map_of_mem hnf
    exact List.mem_map.1 this
  refine ⟨h.1, fun nf hnf => ?_, fun nf hnf => ?_⟩
  · obtain ⟨mf, hm, e⟩ := mem nf hnf; rw [← e]; exact h.2.1 mf hm
  · obtain ⟨mf, hm, e⟩ := mem nf hnf; rw [← e]; exact h.2.2 mf hm

/-- The context for a box body: the environment gains the box's assumption line. -/
theorem hlDepsCtx_box {Q : HlProof} {env : HlLayoutEnvironment} {first k : Int} {a : Int} {p : HlFormula}
    {body : HlDerivation} (below : hlEnvBelow env first) (le : first ≤ k)
    (covered : ∀ nf ∈ hlOpenAssumptions body, nf.1 ≠ a → nf.1 ∈ env.map (·.1))
    (single : ∀ nf ∈ hlOpenAssumptions body, nf.1 ≠ a →
      hlRefsF Q (hlEnvironmentLine env nf.1) = ISet.single (hlEnvironmentLine env nf.1))
    (head : hlRefsF Q k = ISet.single k) :
    hlDepsCtx Q ((a, k, p) :: env) (k + 1) body := by
  refine ⟨hlEnvBelow_cons below (by omega) (by omega), fun nf hnf => ?_, fun nf hnf => ?_⟩
  · by_cases e : nf.1 = a
    · simp [e]
    · exact List.mem_cons_of_mem _ (covered nf hnf e)
  · simp only [hlEnvironmentLine]
    split
    · exact head
    · rename_i hne; exact single nf hnf (Ne.symm hne)

/-- Extending the environment with a freshly allocated line only adds that line to the image. -/
theorem hlEnvImage_drop {env : HlLayoutEnvironment} {k : Int} {a : Int} {p : HlFormula} {e : HlDerivation}
    (below : hlEnvBelow env k) (covered : ∀ nf ∈ hlOpenAssumptions e, nf.1 ≠ a → nf.1 ∈ env.map (·.1))
    (x : Int) : x ∈ (hlEnvImage ((a, k, p) :: env) e).erase k ↔
      ∃ nf ∈ hlDropAssumption a (hlOpenAssumptions e), hlEnvironmentLine env nf.1 = x := by
  simp only [ISet.mem_erase, mem_hlEnvImage, hlDropAssumption, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨nf, hnf, rfl⟩, ne⟩
    simp only [hlEnvironmentLine] at ne ⊢
    split at ne
    · exact absurd rfl ne
    · rename_i hne; rw [ite_neg' hne]; exact ⟨nf, ⟨hnf, Ne.symm hne⟩, rfl⟩
  · rintro ⟨nf, ⟨hnf, hne⟩, rfl⟩
    have lt := hlEnvironmentLine_below below (covered nf hnf hne)
    refine ⟨⟨nf, hnf, ?_⟩, by omega⟩
    simp only [hlEnvironmentLine]; rw [ite_neg' (Ne.symm hne)]

theorem hlDeps_emit_list {Q : HlProof} {env : HlLayoutEnvironment} (emit : Int → Nat → HlDerivation → HlEmitResult)
    (mono : ∀ fi ct e, fi ≤ (emit fi ct e).2.2.1) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
    (∀ e ∈ ds, ∀ fi ct, first ≤ fi → hlItemsDeps Q (emit fi ct e).1 →
      hlRefsF Q (emit fi ct e).2.1 = hlEnvImage env e) →
    hlItemsDeps Q (hlEmitDerivationsUsing emit first count ds).1 →
    ∀ x, (∃ m ∈ (hlEmitDerivationsUsing emit first count ds).2.1, x ∈ hlRefsF Q m) ↔
      ∃ e ∈ ds, x ∈ hlEnvImage env e
  | [], _, _, _, _, x => by simp [hlEmitDerivationsUsing]
  | e :: ds, first, count, each, hi, x => by
      simp only [hlEmitDerivationsUsing] at hi ⊢
      rw [hlItemsDeps_append] at hi
      have h1 := each e List.mem_cons_self first count (Int.le_refl _) hi.1
      have h2 := hlDeps_emit_list emit mono ds (emit first count e).2.2.1 (emit first count e).2.2.2
        (fun e' he' fi ct le => each e' (List.mem_cons_of_mem _ he') fi ct
          (Int.le_trans (mono first count e) le)) hi.2 x
      simp only [List.mem_cons, exists_eq_or_imp, h1, h2]

theorem hlListOpen_exists {nf : Int × HlFormula} : ∀ {ds : List HlDerivation},
    nf ∈ hlListOpen ds → ∃ e ∈ ds, nf ∈ hlOpenAssumptions e
  | d :: ds, h => by
      simp only [hlListOpen, List.mem_append] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨e, he, h⟩ := hlListOpen_exists h; exact ⟨e, List.mem_cons_of_mem _ he, h⟩

/-! ## The dependency correspondence -/

theorem hlEmitDerivationFuel_deps (Q : HlProof) : ∀ (fuel : List Unit) (base : Nat) (d : HlDerivation),
    hlDerivationSize d < fuel.length → ∀ (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int)
    (count : Nat), hlDepsCtx Q env first d →
    hlItemsDeps Q (hlEmitDerivationFuel fuel base env scope first count d).1 →
      hlRefsF Q (hlEmitDerivationFuel fuel base env scope first count d).2.1 = hlEnvImage env d
  | [], _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: fs, base, .mk phi rule, hsz, env, scope, first, count, ctx, hi => by
      have hsz' : hlRuleSize rule < fs.length := by
        simp only [hlDerivationSize, List.length_cons] at hsz; omega
      have IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count, hlDepsCtx Q env first e →
          hlItemsDeps Q (hlEmitDerivationFuel fs base env scope first count e).1 →
            hlRefsF Q (hlEmitDerivationFuel fs base env scope first count e).2.1 = hlEnvImage env e :=
        fun e he => hlEmitDerivationFuel_deps Q fs base e he
      have SL := hlEmitDerivationFuel_start_le fs base
      cases rule with
      | assume i | premise i =>
          simp only [hlEmitDerivationFuel]
          rw [ctx.2.2 (i, phi) (by simp [hlOpenAssumptions, hlRuleOpen])]
          ext x; simp [hlOpenAssumptions, hlRuleOpen, eq_comm]
      | eqI | lem =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsDeps_line] at hi
          rw [hi]; ext x
          simp [hlFitchDependenciesOf, hlFitchCitedLines, hlOpenAssumptions, hlRuleOpen]
      | dn e | andE e | orI e | forallE e | existsI e | qn e =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsDeps_append, hlItemsDeps_line] at hi
          have se : hlDerivationSize e < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have ce : hlDepsCtx Q env first e :=
            hlDepsCtx_sub ctx (fun nf h => by simpa [hlOpenAssumptions, hlRuleOpen] using h) (Int.le_refl _)
          have ih := IH e se env scope first count ce hi.1
          rw [hi.2, hlFitchDependenciesOf_plain (by simp [hlFitchCitedSubs]) (by simp) (by simp)]
          ext x; simp [hlFitchCitedLines, ih, hlOpenAssumptions, hlRuleOpen]
      | forallI e =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsDeps_append, hlItemsDeps_line] at hi
          have fst := hlOpenAssumptions_repair_fst base count (hlForallRepairConstants scope phi e) e
          have se : hlDerivationSize (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2
              < fs.length := by simp only [hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          have ce : hlDepsCtx Q env first e :=
            hlDepsCtx_sub ctx (fun nf h => by simpa [hlOpenAssumptions, hlRuleOpen] using h) (Int.le_refl _)
          have ih := IH _ se env scope first _ (hlDepsCtx_of_fst ce fst) hi.1
          rw [hlEnvImage_of_fst fst] at ih
          rw [hi.2, hlFitchDependenciesOf_plain (by simp [hlFitchCitedSubs]) (by simp) (by simp)]
          ext x; simp [hlFitchCitedLines, ih, hlOpenAssumptions, hlRuleOpen]
      | mp e1 e2 | mt e1 e2 | andI e1 e2 | eqE e1 e2 | iffI e1 e2 | iffE e1 e2 =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsDeps_append, hlItemsDeps_append, hlItemsDeps_line] at hi
          have s1 : hlDerivationSize e1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize e2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have c1 : hlDepsCtx Q env first e1 :=
            hlDepsCtx_sub ctx (fun nf h => by simp [hlOpenAssumptions, hlRuleOpen, h]) (Int.le_refl _)
          have c2 : hlDepsCtx Q env _ e2 :=
            hlDepsCtx_sub ctx (fun nf h => by simp [hlOpenAssumptions, hlRuleOpen, h]) (SL env scope first count e1)
          have ih1 := IH e1 s1 env scope first count c1 hi.1.1
          have ih2 := IH e2 s2 env scope _ _ c2 hi.1.2
          rw [hi.2, hlFitchDependenciesOf_plain (by simp [hlFitchCitedSubs]) (by simp) (by simp)]
          ext x; simp [hlFitchCitedLines, ih1, ih2, hlOpenAssumptions, hlRuleOpen, or_and_right, exists_or]
      | cp a af body | raa a af body =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (x y : HlFItem), [x, y] = [x] ++ [y] from fun _ _ => rfl, hlItemsDeps_append,
            hlItemsDeps_sub, hlItemsDeps_line] at hi
          obtain ⟨⟨head, hb⟩, hl⟩ := hi
          have cb := hlCloseBox_deps hb
          have sb : hlDerivationSize body < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have open_d : ∀ nf ∈ hlOpenAssumptions body, nf.1 ≠ a → nf ∈ hlOpenAssumptions (.mk phi (.cp a af body)) ∧
              nf ∈ hlOpenAssumptions (.mk phi (.raa a af body)) := fun nf h hne => by
            simp [hlOpenAssumptions, hlRuleOpen, hlDropAssumption, h, hne]
          have covered := fun nf h hne => ctx.2.1 nf (by first | exact (open_d nf h hne).1 | exact (open_d nf h hne).2)
          have ctxb := hlDepsCtx_box (p := af) ctx.1 (Int.le_refl first) covered
            (fun nf h hne => ctx.2.2 nf (by first | exact (open_d nf h hne).1 | exact (open_d nf h hne).2)) head
          have ih := IH body sb _ (af :: scope) (first + 1) count ctxb cb.1
          rw [hl]
          ext x
          simp only [hlFitchDependenciesOf]
          rw [cb.2, ih, hlEnvImage_drop ctx.1 covered]
          simp [hlOpenAssumptions, hlRuleOpen]
      | existsE src a af body =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (F : HlFitchProof) (x y : HlFItem), F ++ [x, y] = F ++ [x] ++ [y] from
            fun _ _ _ => by simp, hlItemsDeps_append, hlItemsDeps_append, hlItemsDeps_sub, hlItemsDeps_line] at hi
          obtain ⟨⟨hs, head, hb⟩, hl⟩ := hi
          have cb := hlCloseBox_deps hb
          have ss : hlDerivationSize src < fs.length := by simp only [hlRuleSize] at hsz'; omega
          let rep := hlRepairDerivation base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
            (hlExistsRepairConstants scope af src phi) body
          have fst := hlOpenAssumptions_repair_fst base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
            (hlExistsRepairConstants scope af src phi) body
          have sb : hlDerivationSize rep.2.2 < fs.length := by
            simp only [rep, hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          have cs : hlDepsCtx Q env first src :=
            hlDepsCtx_sub ctx (fun nf h => by simp [hlOpenAssumptions, hlRuleOpen, h]) (Int.le_refl _)
          have ih0 := IH src ss env scope first count cs hs
          have open_d : ∀ nf ∈ hlOpenAssumptions body, nf.1 ≠ a →
              nf ∈ hlOpenAssumptions (.mk phi (.existsE src a af body)) := fun nf h hne => by
            simp [hlOpenAssumptions, hlRuleOpen, hlDropAssumption, h, hne]
          have below := hlEnvBelow_mono ctx.1 (SL env scope first count src)
          have covered := fun nf h hne => ctx.2.1 nf (open_d nf h hne)
          have ctxb := hlDepsCtx_box (p := hlRenamePairsFormula rep.2.1 af) below (Int.le_refl _) covered
            (fun nf h hne => ctx.2.2 nf (open_d nf h hne)) head
          have ih := IH _ sb _ _ _ _ (hlDepsCtx_of_fst ctxb fst) cb.1
          rw [hlEnvImage_of_fst fst] at ih
          rw [hl]
          ext x
          simp only [hlFitchDependenciesOf, ISet.mem_union]
          rw [cb.2, ih, hlEnvImage_drop below covered, ih0]
          simp [hlOpenAssumptions, hlRuleOpen, or_and_right, exists_or]
      | orE d0 a1 f1 b1 a2 f2 b2 =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [show ∀ (F : HlFitchProof) (x y z : HlFItem), F ++ [x, y, z] = F ++ [x] ++ [y] ++ [z] from
            fun _ _ _ _ => by simp, hlItemsDeps_append, hlItemsDeps_append, hlItemsDeps_append,
            hlItemsDeps_sub, hlItemsDeps_sub, hlItemsDeps_line] at hi
          obtain ⟨⟨⟨hs, head1, hb1⟩, head2, hb2⟩, hl⟩ := hi
          have cb1 := hlCloseBox_deps hb1
          have cb2 := hlCloseBox_deps hb2
          have s0 : hlDerivationSize d0 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s1 : hlDerivationSize b1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize b2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have c0 : hlDepsCtx Q env first d0 :=
            hlDepsCtx_sub ctx (fun nf h => by simp [hlOpenAssumptions, hlRuleOpen, h]) (Int.le_refl _)
          have ih0 := IH d0 s0 env scope first count c0 hs
          have od1 : ∀ nf ∈ hlOpenAssumptions b1, nf.1 ≠ a1 →
              nf ∈ hlOpenAssumptions (.mk phi (.orE d0 a1 f1 b1 a2 f2 b2)) := fun nf h hne => by
            simp [hlOpenAssumptions, hlRuleOpen, hlDropAssumption, h, hne]
          have od2 : ∀ nf ∈ hlOpenAssumptions b2, nf.1 ≠ a2 →
              nf ∈ hlOpenAssumptions (.mk phi (.orE d0 a1 f1 b1 a2 f2 b2)) := fun nf h hne => by
            simp [hlOpenAssumptions, hlRuleOpen, hlDropAssumption, h, hne]
          have below1 := hlEnvBelow_mono ctx.1 (SL env scope first count d0)
          have cov1 := fun nf h hne => ctx.2.1 nf (od1 nf h hne)
          have cov2 := fun nf h hne => ctx.2.1 nf (od2 nf h hne)
          have ctx1 := hlDepsCtx_box (p := f1) below1 (Int.le_refl _) cov1 (fun nf h hne => ctx.2.2 nf (od1 nf h hne)) head1
          have ih1 := IH b1 s1 _ _ _ _ ctx1 cb1.1
          have le2 := hlCloseBox_after (bf := b1.formula) (bl :=
            (hlEmitDerivationFuel fs base ((a1, (hlEmitDerivationFuel fs base env scope first count d0).2.2.1, f1) :: env)
              (f1 :: scope) ((hlEmitDerivationFuel fs base env scope first count d0).2.2.1 + 1)
              (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 b1).2.1)
            (hlEmitDerivationFuel_allocated fs base
              ((a1, (hlEmitDerivationFuel fs base env scope first count d0).2.2.1, f1) :: env) (f1 :: scope)
              ((hlEmitDerivationFuel fs base env scope first count d0).2.2.1 + 1)
              (hlEmitDerivationFuel fs base env scope first count d0).2.2.2 b1)
          have below2 := hlEnvBelow_mono below1 (Int.le_trans (Int.le_add_of_nonneg_right (by decide)) le2)
          have ctx2 := hlDepsCtx_box (p := f2) below2 (Int.le_refl _) cov2 (fun nf h hne => ctx.2.2 nf (od2 nf h hne)) head2
          have ih2 := IH b2 s2 _ _ _ _ ctx2 cb2.1
          rw [hl]
          ext x
          simp only [hlFitchDependenciesOf, ISet.mem_union]
          rw [cb1.2, cb2.2, ih1, ih2, hlEnvImage_drop below1 cov1, hlEnvImage_drop below2 cov2, ih0]
          simp [hlOpenAssumptions, hlRuleOpen, or_and_right, exists_or, or_assoc]
      | propTaut ds =>
          simp only [hlEmitDerivationFuel] at hi ⊢
          rw [hlItemsDeps_append, hlItemsDeps_line] at hi
          have L := hlDeps_emit_list (Q := Q) (env := env) (fun nx ct d => hlEmitDerivationFuel fs base env scope nx ct d)
            (fun fi ct e => SL env scope fi ct e) ds first count
            (fun e he fi ct le hd => IH e (by have := hlListSize_mem he; simp only [hlRuleSize] at hsz'; omega)
              env scope fi ct (hlDepsCtx_sub ctx (fun nf h => by
                simp only [hlOpenAssumptions, hlRuleOpen]; exact hlListOpen_mem he h) le) hd) hi.1
          rw [hi.2, hlFitchDependenciesOf_plain (by simp [hlFitchCitedSubs]) (by simp) (by simp)]
          ext x
          simp only [hlFitchCitedLines, ISet.mem_sUnion, List.mem_map, mem_hlEnvImage]
          constructor
          · rintro ⟨s, ⟨m, hm, rfl⟩, hx⟩
            obtain ⟨e, he, hx'⟩ := (L x).1 ⟨m, hm, hx⟩
            obtain ⟨nf, hnf, rfl⟩ := mem_hlEnvImage.1 hx'
            exact ⟨nf, by simp only [hlOpenAssumptions, hlRuleOpen]; exact hlListOpen_mem he hnf, rfl⟩
          · rintro ⟨nf, hnf, rfl⟩
            simp only [hlOpenAssumptions, hlRuleOpen] at hnf
            obtain ⟨e, he, hnf⟩ := hlListOpen_exists hnf
            obtain ⟨m, hm, hx⟩ := (L _).2 ⟨e, he, by simp only [mem_hlEnvImage]; exact ⟨nf, hnf, rfl⟩⟩
            exact ⟨_, ⟨m, hm, rfl⟩, hx⟩

end LF
