/-
Port of LF_Closed_Form_Builders.thy: what each builder may cite, and that its
lines check.
-/
import LemmonFitch.ClosedFormNumbering

namespace LF
set_option linter.unusedSimpArgs false

theorem lookup_cons_self {α β : Type _} [DecidableEq α] (a : α) (x : β) (l : List (α × β)) :
    List.lookup a ((a, x) :: l) = some x := by
  simp [List.lookup]

theorem lookup_cons_ne {α β : Type _} [DecidableEq α] {b a : α} (x : β) (l : List (α × β))
    (h : b ≠ a) : List.lookup b ((a, x) :: l) = List.lookup b l := by
  have : (b == a) = false := by simp [h]
  simp [List.lookup, this]

/-! ## What a builder may cite -/

/-- The line that stands for assumption `a`, renamed by `τ`. -/
def provOK (F : FitchProof) (p : List Nat) (C : CFCtx) (τ : Nm → Nm) (pv : Prov)
    (cnt a : Nat) : Prop :=
  ∃ n, pv.lookup a = some (n, (C.cfFm a).mapn τ) ∧ n < cnt ∧ avail F p n ((C.cfFm a).mapn τ)

/-- The generalised closed form of line `k`, at the outermost level. -/
def bankOK (F : FitchProof) (C : CFCtx) (bk : Bank) (cnt k : Nat) : Prop :=
  ∃ u r, bk.lookup k = some u ∧ u < cnt ∧ (⟨u, C.closedGen k, r, []⟩ : FLine) ∈ flatten F

theorem provOK_mono {F : FitchProof} {p q : List Nat} {C : CFCtx} {τ : Nm → Nm} {pv : Prov}
    {cnt cnt' a : Nat} (h : provOK F p C τ pv cnt a) (le : cnt ≤ cnt') :
    provOK F (p ++ q) C τ pv cnt' a := by
  obtain ⟨n, h1, h2, h3⟩ := h
  exact ⟨n, h1, by omega, avail_mono h3⟩

theorem provOK_cnt {F : FitchProof} {p : List Nat} {C : CFCtx} {τ : Nm → Nm} {pv : Prov}
    {cnt cnt' a : Nat} (h : provOK F p C τ pv cnt a) (le : cnt ≤ cnt') :
    provOK F p C τ pv cnt' a := by
  have := provOK_mono (q := []) h le
  simpa using this

theorem bankOK_mono {F : FitchProof} {C : CFCtx} {bk : Bank} {cnt cnt' k : Nat}
    (h : bankOK F C bk cnt k) (le : cnt ≤ cnt') : bankOK F C bk cnt' k := by
  obtain ⟨u, r, h1, h2, h3⟩ := h
  exact ⟨u, r, h1, by omega, h3⟩

/-! ## Chains -/

theorem chainMP_good {F : FitchProof} (d : distinctNums F) {p : List Nat} {B : Fm} :
    ∀ {ps : List Nat} {As : List Fm} {s cnt : Nat} {f : Fm} {its : List FItem} {e c : Nat}
      {h : Fm}, chainMP s f ps cnt = (its, e, h, c) → within F its p → s < cnt →
      avail F p s f → f = imps As B → ps.length = As.length →
      (∀ qa ∈ ps.zip As, qa.1 < cnt ∧ avail F p qa.1 qa.2) →
      allGood F its p ∧ e < c ∧ avail F p e B ∧ h = B
  | [], As, s, cnt, f, its, e, c, h, run, _, hs, av, hf, hl, _ => by
      simp only [chainMP, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      cases As with
      | nil =>
          simp only [imps, List.foldr_nil] at hf
          subst hf
          exact ⟨allGood_nil F p, hs, av, rfl⟩
      | cons _ _ => simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, hl, _ => by simp at hl
  | q :: ps, A :: As, s, cnt, f, its, e, c, h, run, w, hs, av, hf, hl, hq => by
      have cf : consq f = imps As B := by simp [hf, imps, consq]
      rcases hr : chainMP cnt (consq f) ps (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [chainMP, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      have w1 := (within_cons.1 w).1
      have w2 := (within_cons.1 w).2
      obtain ⟨q1, q2⟩ := hq (q, A) (by simp)
      have g1 : allGood F [.line cnt (consq f) (.mp s q)] p := by
        apply goodLine_intro d
        · intro m hm
          simp only [FRule.citedLines, List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with rfl | rfl
          · exact ⟨hs, f, av⟩
          · exact ⟨q1, A, q2⟩
        · intro s' hs'; simp [FRule.citedSubs] at hs'
        · intro _ _
          have hfa := avail_fmAt d av
          rw [hf] at hfa
          simp [FRule.toLemmon, ruleOK, hfa, avail_fmAt d q2, imps, cf]
      have av' : avail F p cnt (consq f) := avail_line (within_line w1)
      have ih := chainMP_good d hr w2 (Nat.lt_succ_self _) av' cf (by simpa using hl)
        (fun qa hqa => by
          obtain ⟨a1, a2⟩ := hq qa (by simp [hqa])
          exact ⟨by omega, a2⟩)
      exact ⟨allGood_cons.2 ⟨g1, ih.1⟩, ih.2⟩

theorem chainAE_good {F : FitchProof} (d : distinctNums F) {p : List Nat} :
    ∀ {ts : List Nm} {s cnt : Nat} {f : Fm} {its : List FItem} {e c : Nat} {h : Fm},
      chainAE s f ts cnt = (its, e, h, c) → within F its p → s < cnt → avail F p s f →
      ts.length ≤ uniDepth f →
      allGood F its p ∧ e < c ∧ avail F p e (instAll f ts) ∧ h = instAll f ts
  | [], s, cnt, f, its, e, c, h, run, _, hs, av, _ => by
      simp only [chainAE, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨allGood_nil F p, hs, av, rfl⟩
  | t :: ts, s, cnt, f, its, e, c, h, run, w, hs, av, dep => by
      obtain ⟨x, q, rfl⟩ : ∃ x q, f = .uni x q := by
        cases f <;> simp [uniDepth] at dep
        exact ⟨_, _, rfl⟩
      rcases hr : chainAE cnt (instTop (.uni x q) t) ts (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [chainAE, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      have w1 := (within_cons.1 w).1
      have w2 := (within_cons.1 w).2
      have g1 : allGood F [.line cnt (instTop (.uni x q) t) (.forallElim s)] p := by
        apply goodLine_intro d
        · intro m hm
          simp only [FRule.citedLines, List.mem_singleton] at hm
          subst hm; exact ⟨hs, _, av⟩
        · intro s' hs'; simp [FRule.citedSubs] at hs'
        · intro _ _
          simp [FRule.toLemmon, ruleOK, avail_fmAt d av, instTop, instOK_inst]
      have av' := avail_line (within_line w1)
      have ih := chainAE_good d hr w2 (Nat.lt_succ_self _) av'
        (by simp only [instTop, uniDepth_inst]; simp [uniDepth] at dep; omega)
      exact ⟨allGood_cons.2 ⟨g1, ih.1⟩, ih.2⟩

theorem genLines_good (C : CFCtx) {F : FitchProof} (d : distinctNums F) :
    ∀ {L : List (Nat × Nm)} {s cnt : Nat} {f : Fm} {its : List FItem} {e c : Nat} {h : Fm},
      C.genLines s f L cnt = (its, e, h, c) → within F its [] → s < cnt → avail F [] s f →
      (∀ ie ∈ L, C.zv ie.1 ∉ f.allVars) → (L.map Prod.fst).Nodup →
      (∀ ie ∈ L, ∀ fl' ∈ flatten F, fl'.flRule = .premise → ¬ fl'.flFm.occurs (C.sig ie.2)) →
      allGood F its [] ∧ e < c ∧ avail F [] e h ∧ h = L.foldl (fun g ie => C.genStep ie g) f
  | [], s, cnt, f, its, e, c, h, run, _, hs, av, _, _, _ => by
      simp only [CFCtx.genLines, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨allGood_nil F [], hs, av, rfl⟩
  | (i, x) :: L, s, cnt, f, its, e, c, h, run, w, hs, av, zf, dist, fresh => by
      rcases hr : C.genLines cnt (C.genStep (i, x) f) L (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [CFCtx.genLines, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      have w1 := (within_cons.1 w).1
      have w2 := (within_cons.1 w).2
      have z : C.zv i ∉ f.allVars := zf (i, x) List.mem_cons_self
      have g1 : allGood F [.line cnt (C.genStep (i, x) f) (.forallIntro s)] [] := by
        apply goodLine_intro d
        · intro m hm
          simp only [FRule.citedLines, List.mem_singleton] at hm
          subst hm; exact ⟨hs, _, av⟩
        · intro s' hs'; simp [FRule.citedSubs] at hs'
        · intro _ _
          have frsh : arbitraryIn (C.sig x) (depFms (δ F) (scopeOf F cnt)) = true := by
            simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            intro g hg
            obtain ⟨fl', hfl', rfl, hk⟩ := depFms_scope d (within_line w1) hg
            rcases hk with hk | hk
            · exact fresh (i, x) List.mem_cons_self fl' hfl' hk
            · simp at hk
          simp only [FRule.toLemmon, ruleOK, avail_fmAt d av, CFCtx.genStep]
          exact genOK_abst z frsh
      have av' := avail_line (within_line w1)
      have zf' : ∀ ie ∈ L, C.zv ie.1 ∉ (C.genStep (i, x) f).allVars := by
        intro ie hie hv
        have ne : ie.1 ≠ i := by
          intro he
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at dist
          exact dist.1 ⟨ie, hie, he⟩
        simp only [CFCtx.genStep, Fm.allVars, List.mem_cons] at hv
        rcases hv with hv | hv
        · exact ne (zv_inj C hv)
        · rcases Fm.allVars_abst hv with hv | hv
          · exact ne (zv_inj C hv)
          · exact zf ie (List.mem_cons_of_mem _ hie) hv
      have ih := genLines_good C d hr w2 (Nat.lt_succ_self _) av' zf' (List.nodup_cons.1 dist).2
        (fun ie hie => fresh ie (List.mem_cons_of_mem _ hie))
      exact ⟨allGood_cons.2 ⟨g1, ih.1⟩, ih.2.1, ih.2.2.1, by simpa using ih.2.2.2⟩

/-! ## Citations -/

theorem asm_depsAt {P : LemmonProof} (cor : lemmonCorrect P) {k : Nat}
    (kl : (lookupLine P k).isSome) (ha : (mkCtx P).isAsm k = true) :
    depsAt P k = NSet.single k := by
  obtain ⟨lk, hlk⟩ := Option.isSome_iff_exists.1 kl
  obtain ⟨rfl, lP⟩ := lookupLine_some hlk
  have hj := (src_isAsm cor lP).1 ha
  rw [src_depsAt cor lP, src_refs cor lP, hj]
  rfl

theorem cite_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {τ : Nm → Nm} {k : Nat}
    {pv : Prov} {cnt : Nat} {p : List Nat} {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
    (run : (mkCtx P).cite bk τ k pv cnt = (its, e, f, c)) (cor : lemmonCorrect P)
    (d : distinctNums F) (w : within F its p) (wo : worldOK (mkCtx P) τ)
    (hpv : ∀ a ∈ depsAt P k, provOK F p (mkCtx P) τ pv cnt a)
    (hbk : ¬ (mkCtx P).isAsm k = true → bankOK F (mkCtx P) bk cnt k)
    (kl : (lookupLine P k).isSome) :
    allGood F its p ∧ e < c ∧ avail F p e (((mkCtx P).cfFm k).mapn τ) ∧
      f = ((mkCtx P).cfFm k).mapn τ := by
  by_cases ha : (mkCtx P).isAsm k = true
  · simp only [CFCtx.cite, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    obtain ⟨n, hn, lt, av⟩ := hpv k (by rw [asm_depsAt cor kl ha]; simp)
    simp only [provLine, hn, Option.getD_some]
    exact ⟨allGood_nil F p, lt, av, trivial⟩
  · obtain ⟨u, r, hu, ult, hmem⟩ := hbk ha
    rcases r1 : chainAE (bankLine bk k) ((mkCtx P).closedGen k)
        ((mkCtx P).cfE.reverse.map τ) cnt with ⟨its1, e1, f1, c1⟩
    rcases r2 : chainMP e1 f1 (((mkCtx P).cfDeps k).map (fun a => (provLine pv a).1)) c1 with
      ⟨its2, e2, f2, c2⟩
    simp only [CFCtx.cite, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    have w1 := (within_append.1 w).1
    have w2 := (within_append.1 w).2
    have bl : bankLine bk k = u := by simp [bankLine, hu]
    have a1 := chainAE_good d r1 w1 (by rw [bl]; exact ult) (by rw [bl]; exact avail_top hmem)
      (by simpa using closedGen_uniDepth (mkCtx P) k)
    have cnt1 : cnt ≤ c1 := by have := (chainAE_shape r1).1; omega
    have f1e : f1 = imps (((mkCtx P).cfDeps k).map (fun a => ((mkCtx P).cfFm a).mapn τ))
        (((mkCtx P).cfFm k).mapn τ) := by
      rw [a1.2.2.2, closedGen_inst wo]
    have av1 : avail F p e1 f1 := by rw [a1.2.2.2]; exact a1.2.2.1
    have prov : ∀ qa ∈ (((mkCtx P).cfDeps k).map (fun a => (provLine pv a).1)).zip
        (((mkCtx P).cfDeps k).map (fun a => ((mkCtx P).cfFm a).mapn τ)),
        qa.1 < c1 ∧ avail F p qa.1 qa.2 := by
      intro qa hqa
      rw [List.zip_map', List.mem_map] at hqa
      obtain ⟨a, ha', rfl⟩ := hqa
      obtain ⟨n, hn, lt, av⟩ := hpv a (mem_cfDeps.1 ha')
      simp only [provLine, hn, Option.getD_some]
      exact ⟨by omega, av⟩
    have m := chainMP_good d r2 w2 a1.2.1 av1 f1e (by simp) prov
    exact ⟨allGood_append.2 ⟨a1.1, m.1⟩, m.2⟩

/-! ## Subproofs and parts -/

theorem dsub_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {τ : Nm → Nm} {a k : Nat}
    {pv : Prov} {cnt : Nat} {p : List Nat} {s : FItem} {h e c : Nat}
    (run : (mkCtx P).dsub bk τ a k pv cnt = (s, h, e, c)) (cor : lemmonCorrect P)
    (d : distinctNums F) (w : within F [s] p) (wo : worldOK (mkCtx P) τ)
    (hpv : ∀ b ∈ depsAt P k, b ≠ a → provOK F p (mkCtx P) τ pv cnt b)
    (hbk : ¬ (mkCtx P).isAsm k = true → bankOK F (mkCtx P) bk cnt k)
    (kl : (lookupLine P k).isSome) :
    allGood F [s] p ∧ ((h, e), p) ∈ subrefs F ∧ isAssumptionLine (δ F) h = true ∧
      fmAt (δ F) h = some (((mkCtx P).cfFm a).mapn τ) ∧
      fmAt (δ F) e = some (((mkCtx P).cfFm k).mapn τ) ∧ e < c ∧ h < c := by
  rcases r : (mkCtx P).cite bk τ k ((a, cnt, ((mkCtx P).cfFm a).mapn τ) :: pv) (cnt + 1) with
    ⟨its, e1, f1, c1⟩
  simp only [CFCtx.dsub, r, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := run
  obtain ⟨wb, hd, sr⟩ := within_sub w
  have w1 := (within_append.1 wb).1
  have w2 := (within_append.1 wb).2
  have pv' : ∀ b ∈ depsAt P k, provOK F (p ++ [cnt]) (mkCtx P) τ
      ((a, cnt, ((mkCtx P).cfFm a).mapn τ) :: pv) (cnt + 1) b := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      exact ⟨cnt, lookup_cons_self _ _ _, Nat.lt_succ_self _, avail_line hd⟩
    · obtain ⟨n, hn, lt, av⟩ := hpv b hb hba
      exact ⟨n, by rw [lookup_cons_ne _ _ hba, hn], by omega, avail_mono av⟩
  have bk' : ¬ (mkCtx P).isAsm k = true → bankOK F (mkCtx P) bk (cnt + 1) k :=
    fun hk => bankOK_mono (hbk hk) (Nat.le_succ _)
  obtain ⟨cg, clt, cav, cf⟩ := cite_good r cor d w1 wo pv' bk' kl
  have g2 : allGood F [.line c1 f1 (.reit e1)] (p ++ [cnt]) := by
    apply goodLine_intro d
    · intro m hm
      simp only [FRule.citedLines, List.mem_singleton] at hm
      subst hm; exact ⟨clt, _, cav⟩
    · intro s' hs'; simp [FRule.citedSubs] at hs'
    · intro _ _
      simp [FRule.toLemmon, ruleOK, avail_fmAt d cav, cf]
  have sl : subLastLine cnt (((mkCtx P).cfFm a).mapn τ) (its ++ [.line c1 f1 (.reit e1)]) = c1 :=
    subLastLine_end (g := f1) (r := .reit e1) (by simp)
  have le := (cite_shape r).1
  refine ⟨allGood_sub (allGood_append.2 ⟨cg, g2⟩), by rw [← sl]; exact sr,
    head_isAssumptionLine d hd, (delta_lookup_distinct d hd).1, ?_, Nat.lt_succ_self _, by omega⟩
  rw [← cf]
  exact (delta_lookup_distinct d (within_line w2)).1

/-- What the parts of a rule deliver, position by position. -/
def partsRel (F : FitchProof) (p : List Nat) (τ : Nm → Nm) (C : CFCtx) (c : Nat) :
    List Part → List Nat → Prop
  | [], rs => rs = []
  | .cite i :: ps, rs => ∃ e rs', rs = e :: rs' ∧ e < c ∧ avail F p e ((C.cfFm i).mapn τ) ∧
      partsRel F p τ C c ps rs'
  | .sub a k :: ps, rs => ∃ h e rs', rs = h :: e :: rs' ∧ e < c ∧ h < c ∧
      ((h, e), p) ∈ subrefs F ∧ isAssumptionLine (δ F) h = true ∧
      fmAt (δ F) h = some ((C.cfFm a).mapn τ) ∧ fmAt (δ F) e = some ((C.cfFm k).mapn τ) ∧
      partsRel F p τ C c ps rs'

def partOK (F : FitchProof) (p : List Nat) (P : LemmonProof) (bk : Bank) (τ : Nm → Nm)
    (pv : Prov) (cnt : Nat) : Part → Prop
  | .cite i => (lookupLine P i).isSome ∧ (∀ a ∈ depsAt P i, provOK F p (mkCtx P) τ pv cnt a) ∧
      (¬ (mkCtx P).isAsm i = true → bankOK F (mkCtx P) bk cnt i)
  | .sub a k => (lookupLine P k).isSome ∧
      (∀ b ∈ depsAt P k, b ≠ a → provOK F p (mkCtx P) τ pv cnt b) ∧
      (¬ (mkCtx P).isAsm k = true → bankOK F (mkCtx P) bk cnt k)

theorem partOK_mono {F : FitchProof} {p : List Nat} {P : LemmonProof} {bk : Bank} {τ : Nm → Nm}
    {pv : Prov} {cnt cnt' : Nat} (le : cnt ≤ cnt') :
    ∀ {pt : Part}, partOK F p P bk τ pv cnt pt → partOK F p P bk τ pv cnt' pt
  | .cite _, ⟨h1, h2, h3⟩ =>
      ⟨h1, fun a ha => provOK_cnt (h2 a ha) le, fun hk => bankOK_mono (h3 hk) le⟩
  | .sub _ _, ⟨h1, h2, h3⟩ =>
      ⟨h1, fun b hb hne => provOK_cnt (h2 b hb hne) le, fun hk => bankOK_mono (h3 hk) le⟩

theorem parts_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {τ : Nm → Nm} {pv : Prov}
    {p : List Nat} (cor : lemmonCorrect P) (d : distinctNums F) (wo : worldOK (mkCtx P) τ) :
    ∀ {ps : List Part} {cnt : Nat} {its : List FItem} {rs : List Nat} {c : Nat},
      (mkCtx P).parts bk τ ps pv cnt = (its, rs, c) → within F its p →
      (∀ pt ∈ ps, partOK F p P bk τ pv cnt pt) →
      allGood F its p ∧ partsRel F p τ (mkCtx P) c ps rs
  | [], cnt, its, rs, c, run, _, _ => by
      simp only [CFCtx.parts, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨allGood_nil F p, rfl⟩
  | .cite i :: ps, cnt, its, rs, c, run, w, ok => by
      rcases r : (mkCtx P).cite bk τ i pv cnt with ⟨a, e, f, c1⟩
      rcases r2 : (mkCtx P).parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      have wa := (within_append.1 w).1
      have wb := (within_append.1 w).2
      obtain ⟨o1, o2, o3⟩ := ok (.cite i) List.mem_cons_self
      obtain ⟨ca, clt, cav, _⟩ := cite_good r cor d wa wo o2 o3 o1
      have le1 := (cite_shape r).1
      have ok' : ∀ pt ∈ ps, partOK F p P bk τ pv c1 pt :=
        fun pt hpt => partOK_mono le1 (ok pt (List.mem_cons_of_mem _ hpt))
      obtain ⟨gb, rel⟩ := parts_good cor d wo r2 wb ok'
      have c2 := (parts_shape r2).1
      exact ⟨allGood_append.2 ⟨ca, gb⟩, e, rs', rfl, by omega, cav, rel⟩
  | .sub a k :: ps, cnt, its, rs, c, run, w, ok => by
      rcases r : (mkCtx P).dsub bk τ a k pv cnt with ⟨s, h, e, c1⟩
      rcases r2 : (mkCtx P).parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      have ws := (within_cons.1 w).1
      have wb := (within_cons.1 w).2
      obtain ⟨o1, o2, o3⟩ := ok (.sub a k) List.mem_cons_self
      obtain ⟨gs, sr, ha, fh, fe, elt, hlt⟩ := dsub_good r cor d ws wo o2 o3 o1
      have le1 := (dsub_shape r).2.2.2.1.1
      have ok' : ∀ pt ∈ ps, partOK F p P bk τ pv c1 pt :=
        fun pt hpt => partOK_mono le1 (ok pt (List.mem_cons_of_mem _ hpt))
      obtain ⟨gb, rel⟩ := parts_good cor d wo r2 wb ok'
      have c2 := (parts_shape r2).1
      exact ⟨allGood_cons.2 ⟨gs, gb⟩, h, e, rs', rfl, by omega, by omega, sr, ha, fh, fe, rel⟩

end LF
