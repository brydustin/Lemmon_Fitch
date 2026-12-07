/-
Port of LF_Closed_Form_Steps.thy: the steps of the construction, their shapes,
and that they check.
-/
import LemmonFitch.ClosedFormLines

namespace LF
set_option linter.unusedSimpArgs false

/-! ## Shapes of the steps -/

theorem snd_mem_enumerate {α : Type _} {n : Nat} {xs : List α} {ie : Nat × α}
    (h : ie ∈ enumerate n xs) : ie.2 ∈ xs := by
  rw [← map_snd_enumerate n xs]
  exact List.mem_map_of_mem h

theorem bankStep_shape {C : CFCtx} {bk : Bank} {m cnt : Nat} {its : List FItem} {bk' : Bank}
    {c : Nat} (run : C.bankStep bk m cnt = (its, bk', c)) :
    numbered its cnt c ∧ (C.isAsm m = true → bk' = bk) ∧
      (¬ C.isAsm m = true → ∃ u, bk' = (m, u) :: bk) := by
  by_cases ha : C.isAsm m = true
  · simp only [CFCtx.bankStep, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨numbered_nil_iff.2 rfl, fun _ => rfl, fun h => absurd ha h⟩
  · rcases r1 : C.nest bk C.sig m (C.cfDeps m) [] cnt with ⟨b, e, f, c1⟩
    rcases r2 : C.genLines e f (enumerate 0 C.cfE) c1 with ⟨g, u, h, c2⟩
    simp only [CFCtx.bankStep, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨numbered_append (nest_shape r1).1 (genLines_shape C r2).2.1, fun h => absurd h ha,
      fun _ => ⟨u, rfl⟩⟩

theorem srcStep_shape {C : CFCtx} {pv0 : Prov} {bk : Bank} {m cnt : Nat} {its : List FItem}
    {c : Nat} (run : C.srcStep pv0 bk m cnt = (its, c)) : numbered its cnt c := by
  by_cases hm : m ∈ C.cfPrem
  · simp only [CFCtx.srcStep, hm, ↓reduceIte, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact numbered_nil_iff.2 rfl
  · rcases r : C.nest bk id m ((C.cfDeps m).filter (fun a => a ∉ C.cfPrem)) pv0 cnt with
      ⟨s, e, f, c'⟩
    simp only [CFCtx.srcStep, hm, ↓reduceIte, r, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact (nest_shape r).1

theorem cfSteps_shape {C : CFCtx} {pv0 : Prov} :
    ∀ {ls : LemmonProof} {bk : Bank} {cnt : Nat} {its : List FItem} {c : Nat},
      C.cfSteps pv0 bk cnt ls = (its, c) → numbered its cnt c
  | [], bk, cnt, its, c, run => by
      simp only [CFCtx.cfSteps, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact numbered_nil_iff.2 rfl
  | l :: ls, bk, cnt, its, c, run => by
      rcases r1 : C.bankStep bk l.lineNumber cnt with ⟨b, bk1, c1⟩
      rcases r2 : C.srcStep pv0 bk1 l.lineNumber c1 with ⟨s, c2⟩
      rcases r3 : C.cfSteps pv0 bk1 c2 ls with ⟨rest, c3⟩
      simp only [CFCtx.cfSteps, r1, r2, r3, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact numbered_append (numbered_append (bankStep_shape r1).1 (srcStep_shape r2))
        (cfSteps_shape r3)

/-! ## The steps check -/

theorem cfDeps_refs {P : LemmonProof} (cor : lemmonCorrect P) {l : PLine} (hl : l ∈ P) {x : Nat} :
    x ∈ (mkCtx P).cfDeps l.lineNumber ↔ x ∈ l.references := by
  rw [mem_cfDeps]
  show x ∈ depsAt P l.lineNumber ↔ _
  rw [src_depsAt cor hl]

theorem bankStep_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {l : PLine} {cnt : Nat}
    {its : List FItem} {bk' : Bank} {c : Nat}
    (run : (mkCtx P).bankStep bk l.lineNumber cnt = (its, bk', c)) (cor : lemmonCorrect P)
    (hl : l ∈ P) (d : distinctNums F) (w : within F its [])
    (hbk : banked F P bk cnt l.lineNumber) (pr : premsOK F P) :
    allGood F its [] ∧
      (¬ (mkCtx P).isAsm l.lineNumber = true → bankOK F (mkCtx P) bk' c l.lineNumber) := by
  by_cases ha : (mkCtx P).isAsm l.lineNumber = true
  · simp only [CFCtx.bankStep, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨allGood_nil F [], fun h => absurd ha h⟩
  · rcases r1 : (mkCtx P).nest bk (mkCtx P).sig l.lineNumber ((mkCtx P).cfDeps l.lineNumber)
        [] cnt with ⟨b, e, f, c1⟩
    rcases r2 : (mkCtx P).genLines e f (enumerate 0 (mkCtx P).cfE) c1 with ⟨g, u, h, c2⟩
    simp only [CFCtx.bankStep, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    have wb := (within_append.1 w).1
    have wg := (within_append.1 w).2
    obtain ⟨gb, fb⟩ := nest_good cor hl d (worldOK_sig _) pr r1 wb
      (fun a ha => (cfDeps_refs cor hl).1 ha)
      (fun a ha hna => absurd ((cfDeps_refs cor hl).2 ha) hna) hbk
      (fun _ _ hn => absurd hn (List.not_mem_nil))
    have fc : f = (mkCtx P).closedCopy l.lineNumber := by
      rw [fb, CFCtx.closedCopy, src_cfFm cor hl]
    obtain ⟨_, _, _, hc1, rr, lst⟩ := nest_shape r1
    have eav : avail F [] e f := by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 lst
      rw [hys] at wb
      exact avail_line (within_line (within_append.1 wb).2)
    have zf : ∀ ie ∈ enumerate 0 (mkCtx P).cfE, (mkCtx P).zv ie.1 ∉ f.allVars := by
      intro ie _ hv
      rw [fc, CFCtx.closedCopy, allVars_imps] at hv
      rcases hv with ⟨A, hA, hv⟩ | hv
      · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hA
        rw [Fm.allVars_mapn] at hv
        exact zv_fresh (allVars_cfFm hv) ie.1 rfl
      · rw [Fm.allVars_mapn] at hv
        exact zv_fresh (allVars_cfFm hv) ie.1 rfl
    have dist : ((enumerate 0 (mkCtx P).cfE).map Prod.fst).Nodup := by
      rw [map_fst_enumerate]; exact List.nodup_range'
    have fresh : ∀ ie ∈ enumerate 0 (mkCtx P).cfE, ∀ fl' ∈ flatten F, fl'.flRule = .premise →
        ¬ fl'.flFm.occurs ((mkCtx P).sig ie.2) :=
      fun ie hie fl' hfl' hp ho => sig_fresh (snd_mem_enumerate hie) (pr fl' hfl' hp _ ho)
    obtain ⟨gg, ult, hav, hh⟩ := genLines_good (mkCtx P) d r2 wg (by omega) eav zf dist fresh
    have hc : h = (mkCtx P).closedGen l.lineNumber := by rw [hh, fc]; rfl
    obtain ⟨r', sc, hm, hpre⟩ := hav
    rw [List.prefix_nil] at hpre
    subst hpre
    refine ⟨allGood_append.2 ⟨gb, gg⟩, fun _ => ⟨u, r', lookup_cons_self _ _ _, ult, ?_⟩⟩
    rw [← hc]; exact hm

theorem srcStep_good {P : LemmonProof} {F : FitchProof} {pv0 : Prov} {bk : Bank} {l : PLine}
    {cnt : Nat} {its : List FItem} {c : Nat}
    (run : (mkCtx P).srcStep pv0 bk l.lineNumber cnt = (its, c)) (cor : lemmonCorrect P)
    (hl : l ∈ P) (d : distinctNums F) (w : within F its [])
    (hbk : banked F P bk cnt l.lineNumber) (pr : premsOK F P)
    (pv0ok : ∀ a ∈ (mkCtx P).cfPrem, provOK F [] (mkCtx P) id pv0 cnt a) :
    allGood F its [] := by
  by_cases hm : l.lineNumber ∈ (mkCtx P).cfPrem
  · simp only [CFCtx.srcStep, hm, ↓reduceIte, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact allGood_nil F []
  · rcases r : (mkCtx P).nest bk id l.lineNumber
        (((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem)) pv0 cnt with
      ⟨s, e, f, c'⟩
    simp only [CFCtx.srcStep, hm, ↓reduceIte, r, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    refine (nest_good cor hl d (worldOK_id _) pr r w ?_ ?_ hbk
      (fun _ _ hn => absurd hn (List.not_mem_nil))).1
    · intro a ha
      exact (cfDeps_refs cor hl).1 (List.mem_filter.1 ha).1
    · intro a ha hna
      by_cases hp : a ∈ (mkCtx P).cfPrem
      · exact pv0ok a hp
      · exact absurd (List.mem_filter.2 ⟨(cfDeps_refs cor hl).2 ha, by simpa using hp⟩) hna

theorem src_sorted_before {P pre ls : LemmonProof} {l : PLine} (cor : lemmonCorrect P)
    (hP : P = pre ++ l :: ls) {k : Nat} (hk : (lookupLine P k).isSome) (lt : k < l.lineNumber) :
    k ∈ pre.map PLine.lineNumber := by
  obtain ⟨lk, hlk⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨rfl, lkP⟩ := lookupLine_some hlk
  have s := cor.1
  rw [hP, List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at s
  rw [hP, List.mem_append, List.mem_cons] at lkP
  rcases lkP with h | rfl | h
  · exact List.mem_map_of_mem h
  · omega
  · have := s.2.1.1 _ (List.mem_map_of_mem h)
    omega

theorem cfSteps_good {P : LemmonProof} {F : FitchProof} {pv0 : Prov} (cor : lemmonCorrect P)
    (d : distinctNums F) (pr : premsOK F P) :
    ∀ {ls pre : LemmonProof} {bk : Bank} {cnt : Nat} {its : List FItem} {c : Nat},
      (mkCtx P).cfSteps pv0 bk cnt ls = (its, c) → P = pre ++ ls → within F its [] →
      (∀ k ∈ pre.map PLine.lineNumber, ¬ (mkCtx P).isAsm k = true →
        bankOK F (mkCtx P) bk cnt k) →
      (∀ a ∈ (mkCtx P).cfPrem, provOK F [] (mkCtx P) id pv0 cnt a) →
      allGood F its []
  | [], _, bk, cnt, its, c, run, _, _, _, _ => by
      simp only [CFCtx.cfSteps, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      exact allGood_nil F []
  | l :: ls, pre, bk, cnt, its, c, run, hP, w, prior, pv0ok => by
      rcases r1 : (mkCtx P).bankStep bk l.lineNumber cnt with ⟨b, bk1, c1⟩
      rcases r2 : (mkCtx P).srcStep pv0 bk1 l.lineNumber c1 with ⟨s, c2⟩
      rcases r3 : (mkCtx P).cfSteps pv0 bk1 c2 ls with ⟨rest, c3⟩
      simp only [CFCtx.cfSteps, r1, r2, r3, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have wb := (within_append.1 (within_append.1 w).1).1
      have ws := (within_append.1 (within_append.1 w).1).2
      have wr := (within_append.1 w).2
      have hl : l ∈ P := by rw [hP]; simp
      have bkd : banked F P bk cnt l.lineNumber :=
        fun k hk lt na => prior k (src_sorted_before cor hP hk lt) na
      obtain ⟨gb, new⟩ := bankStep_good r1 cor hl d wb bkd pr
      obtain ⟨nb, s1, s2⟩ := bankStep_shape r1
      have c1le := nb.1
      have before : ∀ k ∈ pre.map PLine.lineNumber, k < l.lineNumber := by
        intro k hk
        have s := cor.1
        rw [hP, List.map_append, List.map_cons, List.pairwise_append] at s
        exact s.2.2 k hk _ List.mem_cons_self
      have keep : ∀ k ∈ pre.map PLine.lineNumber, ¬ (mkCtx P).isAsm k = true →
          bankOK F (mkCtx P) bk1 c1 k := by
        intro k hk na
        obtain ⟨u', r', h1, h2, h3⟩ := prior k hk na
        have ne : k ≠ l.lineNumber := Nat.ne_of_lt (before k hk)
        have lk : bk1.lookup k = bk.lookup k := by
          by_cases ha : (mkCtx P).isAsm l.lineNumber = true
          · rw [s1 ha]
          · obtain ⟨u, hu⟩ := s2 ha
            rw [hu, lookup_cons_ne _ _ ne]
        exact ⟨u', r', by rw [lk]; exact h1, by omega, h3⟩
      have bkd1 : banked F P bk1 c1 l.lineNumber :=
        fun k hk lt na => keep k (src_sorted_before cor hP hk lt) na
      have pv1 : ∀ a ∈ (mkCtx P).cfPrem, provOK F [] (mkCtx P) id pv0 c1 a :=
        fun a ha => provOK_cnt (pv0ok a ha) c1le
      have gs := srcStep_good r2 cor hl d ws bkd1 pr pv1
      have c2le := (srcStep_shape r2).1
      have prior' : ∀ k ∈ (pre ++ [l]).map PLine.lineNumber, ¬ (mkCtx P).isAsm k = true →
          bankOK F (mkCtx P) bk1 c2 k := by
        intro k hk na
        rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact bankOK_mono (keep k hk na) c2le
        · exact bankOK_mono (new na) c2le
      have pv2 : ∀ a ∈ (mkCtx P).cfPrem, provOK F [] (mkCtx P) id pv0 c2 a :=
        fun a ha => provOK_cnt (pv1 a ha) c2le
      have hP' : P = (pre ++ [l]) ++ ls := by simp [hP]
      have gr := cfSteps_good cor d pr r3 hP' wr prior' pv2
      exact allGood_append.2 ⟨allGood_append.2 ⟨gb, gs⟩, gr⟩

end LF
