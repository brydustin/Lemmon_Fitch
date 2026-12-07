/-
Port of LF_Closed_Form_Lines.thy: the rule line of a source line, and nested
assumptions.
-/
import LemmonFitch.ClosedFormBuilders

namespace LF
set_option linter.unusedSimpArgs false

/-! ## The rule line of a source line -/

theorem partsRel_cites {F : FitchProof} {p : List Nat} {τ : Nm → Nm} {C : CFCtx} {c : Nat} :
    ∀ {is rs : List Nat}, partsRel F p τ C c (is.map .cite) rs →
      ∀ k < is.length, rs.getD k 0 < c ∧ avail F p (rs.getD k 0) ((C.cfFm (is.getD k 0)).mapn τ)
  | [], _, _ => fun k hk => absurd hk (Nat.not_lt_zero _)
  | i :: is, rs, h => by
      simp only [List.map_cons, partsRel] at h
      obtain ⟨e, rs', rfl, h1, h2, h3⟩ := h
      intro k hk
      cases k with
      | zero => exact ⟨h1, h2⟩
      | succ k =>
          simp only [List.getD_cons_succ]
          exact partsRel_cites h3 k (by simpa using hk)

theorem reJ_cites {j : Just} (h : partsOf j = j.citedLines.map .cite) (rs : List Nat) :
    (reJ j rs).toFitch.citedLines = (List.range j.citedLines.length).map (rs.getD · 0) ∧
      (reJ j rs).toFitch.citedSubs = [] ∧ headPos j = [] := by
  cases j <;> simp_all [partsOf, reJ, Just.toFitch, FRule.citedLines, FRule.citedSubs,
    Just.citedLines, headPos, List.range_succ]

theorem partsRel_rule {F : FitchProof} {p : List Nat} {τ : Nm → Nm} {C : CFCtx} {c : Nat}
    {P : LemmonProof} {j : Just} {rs : List Nat} (d : distinctNums F)
    (pr : partsRel F p τ C c (partsOf j) rs)
    (fm : ∀ i ∈ j.citedLines, fmAt P i = some (C.cfFm i)) :
    (∀ k < j.citedLines.length,
      fmAt (δ F) (rs.getD k 0) = (fmAt P (j.citedLines.getD k 0)).map (Fm.mapn τ)) ∧
    (∀ k ∈ headPos j, isAssumptionLine (δ F) (rs.getD k 0) = true) ∧
    (∀ m ∈ (reJ j rs).toFitch.citedLines, m < c ∧ ∃ g, avail F p m g) ∧
    (∀ s ∈ (reJ j rs).toFitch.citedSubs, s.2 < c ∧ (s, p) ∈ subrefs F) := by
  have fm' : ∀ i ∈ j.citedLines, (fmAt P i).map (Fm.mapn τ) = some ((C.cfFm i).mapn τ) :=
    fun i hi => by rw [fm i hi]; rfl
  by_cases gen : partsOf j = j.citedLines.map .cite
  · rw [gen] at pr
    have pc := partsRel_cites pr
    obtain ⟨cl, cs, hp⟩ := reJ_cites gen rs
    refine ⟨fun k hk => ?_, by simp [hp], fun m hm => ?_, by simp [cs]⟩
    · have hm : j.citedLines.getD k 0 ∈ j.citedLines := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      rw [fm' _ hm, avail_fmAt d (pc k hk).2]
    · rw [cl, List.mem_map] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      have hk' := List.mem_range.1 hk
      exact ⟨(pc k hk').1, _, (pc k hk').2⟩
  · cases j with
    | cp a k | raa a k =>
        simp only [partsOf, partsRel] at pr
        obtain ⟨h, e, _, rfl, elt, hlt, sr, ha, fh, fe, rfl⟩ := pr
        have fa := fm' a (by simp [Just.citedLines])
        have fk := fm' k (by simp [Just.citedLines])
        refine ⟨fun n hn => ?_, by simp [headPos, ha], by simp [reJ, Just.toFitch,
          FRule.citedLines], by simp [reJ, Just.toFitch, FRule.citedSubs, elt, sr]⟩
        simp only [Just.citedLines, List.length_cons, List.length_nil] at hn
        rcases n with _ | _ | n
        · simpa [Just.citedLines, fa] using fh
        · simpa [Just.citedLines, fk] using fe
        · omega
    | orElim m a1 k1 a2 k2 =>
        simp only [partsOf, partsRel] at pr
        obtain ⟨e0, _, rfl, l0, av0, h1, e1, _, rfl, l1, hl1, s1, ha1, fh1, fe1,
          h2, e2, _, rfl, l2, hl2, s2, ha2, fh2, fe2, rfl⟩ := pr
        have f0 := fm' m (by simp [Just.citedLines])
        have fa1 := fm' a1 (by simp [Just.citedLines])
        have fk1 := fm' k1 (by simp [Just.citedLines])
        have fa2 := fm' a2 (by simp [Just.citedLines])
        have fk2 := fm' k2 (by simp [Just.citedLines])
        refine ⟨fun n hn => ?_, by simp [headPos, ha1, ha2], ?_, ?_⟩
        · simp only [Just.citedLines, List.length_cons, List.length_nil] at hn
          rcases n with _ | _ | _ | _ | _ | n
          · simpa [Just.citedLines, f0] using avail_fmAt d av0
          · simpa [Just.citedLines, fa1] using fh1
          · simpa [Just.citedLines, fk1] using fe1
          · simpa [Just.citedLines, fa2] using fh2
          · simpa [Just.citedLines, fk2] using fe2
          · omega
        · simp only [reJ, Just.toFitch, FRule.citedLines, List.getD_cons_zero,
            List.mem_singleton]
          rintro _ rfl; exact ⟨l0, _, av0⟩
        · simp only [reJ, Just.toFitch, FRule.citedSubs, List.getD_cons_zero,
            List.getD_cons_succ, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl)
          · exact ⟨l1, s1⟩
          · exact ⟨l2, s2⟩
    | existsElim m a k =>
        simp only [partsOf, partsRel] at pr
        obtain ⟨e0, _, rfl, l0, av0, h, e, _, rfl, elt, hlt, sr, ha, fh, fe, rfl⟩ := pr
        have f0 := fm' m (by simp [Just.citedLines])
        have fa := fm' a (by simp [Just.citedLines])
        have fk := fm' k (by simp [Just.citedLines])
        refine ⟨fun n hn => ?_, by simp [headPos, ha], ?_, ?_⟩
        · simp only [Just.citedLines, List.length_cons, List.length_nil] at hn
          rcases n with _ | _ | _ | n
          · simpa [Just.citedLines, f0] using avail_fmAt d av0
          · simpa [Just.citedLines, fa] using fh
          · simpa [Just.citedLines, fk] using fe
          · omega
        · simp only [reJ, Just.toFitch, FRule.citedLines, List.getD_cons_zero,
            List.mem_singleton]
          rintro _ rfl; exact ⟨l0, _, av0⟩
        · simp only [reJ, Just.toFitch, FRule.citedSubs, List.getD_cons_zero,
            List.getD_cons_succ, List.mem_singleton]
          rintro _ rfl; exact ⟨elt, sr⟩
    | _ => exact absurd rfl gen

/-- The assumptions of the current level are renamed assumptions from `A`. -/
def headsOK (F : FitchProof) (p : List Nat) (C : CFCtx) (τ : Nm → Nm) (A : NSet) : Prop :=
  ∀ fl' ∈ flatten F, fl'.flNum ∈ p → ∃ a ∈ A, fl'.flFm = (C.cfFm a).mapn τ

def premsOK (F : FitchProof) (P : LemmonProof) : Prop :=
  ∀ fl' ∈ flatten F, fl'.flRule = .premise → ∀ a, fl'.flFm.occurs a → srcNames P a

def banked (F : FitchProof) (P : LemmonProof) (bk : Bank) (cnt m : Nat) : Prop :=
  ∀ k, (lookupLine P k).isSome → k < m → ¬ (mkCtx P).isAsm k = true →
    bankOK F (mkCtx P) bk cnt k

theorem banked_mono {F : FitchProof} {P : LemmonProof} {bk : Bank} {cnt cnt' m : Nat}
    (h : banked F P bk cnt m) (le : cnt ≤ cnt') : banked F P bk cnt' m :=
  fun k h1 h2 h3 => bankOK_mono (h k h1 h2 h3) le

theorem eigW_worldOK {P : LemmonProof} {l : PLine} {τ : Nm → Nm} (cor : lemmonCorrect P)
    (hl : l ∈ P) (wo : worldOK (mkCtx P) τ) :
    worldOK (mkCtx P) ((mkCtx P).eigW τ (lineEigen P l.formula l.justification)) := by
  cases h : lineEigen P l.formula l.justification with
  | none => exact wo
  | some x => exact worldOK_upd wo (src_eigen cor hl h).1

/-- The fresh copy of the eigenvariable changes nothing the line rests on, and
nothing it asserts. -/
theorem eigW_agrees {P : LemmonProof} {l : PLine} {τ : Nm → Nm} (cor : lemmonCorrect P)
    (hl : l ∈ P) {f : Fm} (hf : f = l.formula ∨ ∃ a ∈ l.references, f = (mkCtx P).cfFm a) :
    f.mapn ((mkCtx P).eigW τ (lineEigen P l.formula l.justification)) = f.mapn τ := by
  cases h : lineEigen P l.formula l.justification with
  | none => rfl
  | some x =>
      obtain ⟨_, n1, n2⟩ := src_eigen cor hl h
      have nx : ¬ f.occurs x := by
        rcases hf with rfl | ⟨a, ha, rfl⟩
        · exact n1
        · exact n2 a ha
      apply Fm.mapn_cong
      intro b hb
      have : b ≠ x := fun e => nx (e ▸ hb)
      simp [CFCtx.eigW, this]

theorem lineBody_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {τ : Nm → Nm} {l : PLine}
    {pv : Prov} {cnt : Nat} {p : List Nat} {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
    (run : (mkCtx P).lineBody bk τ l.lineNumber pv cnt = (its, e, f, c))
    (cor : lemmonCorrect P) (hl : l ∈ P) (d : distinctNums F) (w : within F its p)
    (wo : worldOK (mkCtx P) τ)
    (hpv : ∀ a ∈ l.references, provOK F p (mkCtx P) τ pv cnt a)
    (hbk : banked F P bk cnt l.lineNumber) (hs : headsOK F p (mkCtx P) τ l.references)
    (pr : premsOK F P) :
    allGood F its p ∧ f = l.formula.mapn τ := by
  have sl := src_srcLine cor hl
  have wo' := eigW_worldOK (τ := τ) cor hl wo
  have phi := eigW_agrees (τ := τ) cor hl (f := l.formula) (Or.inl rfl)
  have pv' : ∀ a ∈ l.references, provOK F p (mkCtx P)
      ((mkCtx P).eigW τ (lineEigen P l.formula l.justification)) pv cnt a := by
    intro a ha
    obtain ⟨n, hn, lt, av⟩ := hpv a ha
    refine ⟨n, ?_, lt, ?_⟩ <;> rw [eigW_agrees cor hl (Or.inr ⟨a, ha, rfl⟩)] <;> assumption
  by_cases hj : l.justification = .assumption
  · have refs : l.references = NSet.single l.lineNumber := by
      rw [src_refs cor hl, hj]; rfl
    obtain ⟨n, hn, lt, av⟩ := hpv l.lineNumber (by rw [refs]; exact NSet.mem_single.2 rfl)
    rw [src_cfFm cor hl] at hn av
    simp only [CFCtx.lineBody, sl, hj, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    have e0 : (mkCtx P).eigW τ (lineEigen (mkCtx P).cfP l.formula .assumption) = τ := rfl
    rw [e0]
    refine ⟨?_, rfl⟩
    apply goodLine_intro d
    · intro m hm
      simp only [provLine, hn, Option.getD_some, FRule.citedLines, List.mem_singleton] at hm
      subst hm; exact ⟨lt, _, av⟩
    · intro s hs; simp [FRule.citedSubs] at hs
    · intro _ _
      simp [provLine, hn, FRule.toLemmon, ruleOK, avail_fmAt d av]
  · let τ' := (mkCtx P).eigW τ (lineEigen P l.formula l.justification)
    rcases r : (mkCtx P).parts bk τ' (partsOf l.justification) pv cnt with ⟨pits, rs, c1⟩
    have run' := run
    simp only [CFCtx.lineBody, sl, hj, ite_false] at run'
    change (match (mkCtx P).parts bk τ' (partsOf l.justification) pv cnt with
      | (its, rs, c1) => (its ++ [.line c1 (l.formula.mapn τ') (reJ l.justification rs).toFitch],
          c1, l.formula.mapn τ', c1 + 1)) = (its, e, f, c) at run'
    rw [r] at run'
    simp only [Prod.mk.injEq] at run'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run'
    have wp := (within_append.1 w).1
    have wl := (within_append.1 w).2
    have ok : ∀ pt ∈ partsOf l.justification, partOK F p P bk τ' pv cnt pt := by
      intro pt hpt
      cases pt with
      | cite i =>
          obtain ⟨hi, hd⟩ := partsOf_cite hpt hj (look := depsAt P) (n := l.lineNumber)
          obtain ⟨lt, ex⟩ := src_cited cor hl hi
          refine ⟨ex, fun a ha => pv' a ?_, fun hk => hbk i ex lt hk⟩
          rw [src_refs cor hl]; exact hd a ha
      | sub a k =>
          obtain ⟨hk, hd, _⟩ := partsOf_sub hpt (look := depsAt P) (n := l.lineNumber)
            (src_ruleOK cor hl)
          obtain ⟨lt, ex⟩ := src_cited cor hl hk
          refine ⟨ex, fun b hb hne => pv' b ?_, fun hk' => hbk k ex lt hk'⟩
          rw [src_refs cor hl]; exact hd b hb hne
    obtain ⟨gp, rel⟩ := parts_good cor d wo' r wp ok
    have fm : ∀ i ∈ l.justification.citedLines, fmAt P i = some ((mkCtx P).cfFm i) := by
      intro i hi
      obtain ⟨li, hli⟩ := Option.isSome_iff_exists.1 (src_cited cor hl hi).2
      simp [CFCtx.cfFm, mkCtx, fmAt, hli]
    obtain ⟨r1, r2, r3, r4⟩ := partsRel_rule (P := P) d rel fm
    have rule : ruleOK (δ F) (l.formula.mapn τ) (depFms (δ F) (scopeOf F c1))
        (reJ l.justification rs) = true := by
      rw [← phi]
      refine ruleOK_transfer (src_ruleOK cor hl) r1 r2 (worldOK_inj wo')
        (fun a ha => names_fmAt (src_fmAt cor hl) ha)
        (fun _ _ g hg a ha => names_fmAt hg ha) ?_
      intro x hx
      obtain ⟨xE, _, nx⟩ := src_eigen cor hl hx
      have tx : (mkCtx P).eigW τ (lineEigen P l.formula l.justification) x = (mkCtx P).sig x := by
        rw [hx]; simp [CFCtx.eigW]
      rw [tx]
      simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      intro g hg ho
      obtain ⟨fl', hfl', rfl, hk⟩ := depFms_scope d (within_line wl) hg
      rcases hk with hk | hk
      · exact sig_fresh xE (pr fl' hfl' hk _ ho)
      · obtain ⟨a, ha, hga⟩ := hs fl' hfl' hk
        rw [hga, Fm.occurs_mapn] at ho
        obtain ⟨b, hb, tb⟩ := ho
        have := worldOK_sep wo (names_cfFm hb) xE tb
        subst this
        exact nx a ha hb
    have gl : allGood F [.line c1 (l.formula.mapn τ') (reJ l.justification rs).toFitch] p := by
      apply goodLine_intro d r3 r4
      intro _ _
      rw [phi, toLemmon_toFitch]; exact rule
    exact ⟨allGood_append.2 ⟨gp, gl⟩, phi⟩

/-! ## Nested assumptions -/

theorem nest_good {P : LemmonProof} {F : FitchProof} {bk : Bank} {τ : Nm → Nm} {l : PLine}
    (cor : lemmonCorrect P) (hl : l ∈ P) (d : distinctNums F) (wo : worldOK (mkCtx P) τ)
    (pr : premsOK F P) :
    ∀ {as : List Nat} {pv : Prov} {cnt : Nat} {p : List Nat} {its : List FItem} {e : Nat}
      {f : Fm} {c : Nat},
      (mkCtx P).nest bk τ l.lineNumber as pv cnt = (its, e, f, c) → within F its p →
      (∀ a ∈ as, a ∈ l.references) →
      (∀ a ∈ l.references, a ∉ as → provOK F p (mkCtx P) τ pv cnt a) →
      banked F P bk cnt l.lineNumber → headsOK F p (mkCtx P) τ l.references →
      allGood F its p ∧ f = imps (as.map (fun a => ((mkCtx P).cfFm a).mapn τ)) (l.formula.mapn τ)
  | [], pv, cnt, p, its, e, f, c, run, w, _, hpv, hbk, hs => by
      simp only [CFCtx.nest] at run
      have := lineBody_good run cor hl d w wo (fun a ha => hpv a ha (by simp)) hbk hs pr
      simpa [imps] using this
  | a :: as, pv, cnt, p, its, e, f, c, run, w, has, hpv, hbk, hs => by
      rcases r : (mkCtx P).nest bk τ l.lineNumber as
          ((a, cnt, ((mkCtx P).cfFm a).mapn τ) :: pv) (cnt + 1) with ⟨inner, e', f', c1⟩
      simp only [CFCtx.nest, r, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨_, ne, le, hc, rr, lst⟩ := nest_shape r
      have ws := (within_cons.1 w).1
      have wc := (within_cons.1 w).2
      obtain ⟨wi, hd, sr⟩ := within_sub ws
      have sl := subLastLine_end (a := cnt) (f := ((mkCtx P).cfFm a).mapn τ) lst
      have aL := has a List.mem_cons_self
      have pv' : ∀ b ∈ l.references, b ∉ as → provOK F (p ++ [cnt]) (mkCtx P) τ
          ((a, cnt, ((mkCtx P).cfFm a).mapn τ) :: pv) (cnt + 1) b := by
        intro b hb hnb
        by_cases hba : b = a
        · subst hba
          exact ⟨cnt, lookup_cons_self _ _ _, Nat.lt_succ_self _, avail_line hd⟩
        · obtain ⟨n, hn, lt, av⟩ := hpv b hb (by simp [hba, hnb])
          exact ⟨n, by rw [lookup_cons_ne _ _ hba, hn], by omega, avail_mono av⟩
      have hs' : headsOK F (p ++ [cnt]) (mkCtx P) τ l.references := by
        intro fl' hfl' hn
        rcases List.mem_append.1 hn with hn | hn
        · exact hs fl' hfl' hn
        · rw [List.mem_singleton] at hn
          have := flatten_unique d hfl' hd hn
          subst this
          exact ⟨a, aL, rfl⟩
      obtain ⟨gi, fi⟩ := nest_good cor hl d wo pr r wi (fun b hb => has b (List.mem_cons_of_mem _ hb))
        pv' (banked_mono hbk (Nat.le_succ _)) hs'
      have fe : fmAt (δ F) e' = some f' := by
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 lst
        rw [hys] at wi
        exact (delta_lookup_distinct d (within_line (within_append.1 wi).2)).1
      have g2 : allGood F [.line c1 (.impl (((mkCtx P).cfFm a).mapn τ) f') (.cp (cnt, e'))] p := by
        apply goodLine_intro d
        · intro m hm; simp [FRule.citedLines] at hm
        · intro s hs
          simp only [FRule.citedSubs, List.mem_singleton] at hs
          subst hs
          exact ⟨by omega, by rw [← sl]; exact sr⟩
        · intro _ _
          simp [FRule.toLemmon, ruleOK, head_isAssumptionLine d hd,
            (delta_lookup_distinct d hd).1, fe]
      refine ⟨allGood_cons.2 ⟨allGood_sub gi, g2⟩, ?_⟩
      simp [imps, fi]

end LF
