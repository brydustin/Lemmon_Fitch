/-
Port of LF_Closed_Form_Kept.thy: every source line is kept.
-/
import LemmonFitch.ClosedFormSteps

namespace LF
set_option linter.unusedSimpArgs false

/-! ## Every source line is kept

A Fitch line keeps a source line if it has the same formula and the same rule;
only the lines the rule cites may differ. An assumption may become a premise or
the assumption of a subproof. -/

def ruleKept (j : Just) (r : FRule) : Prop :=
  if j = .assumption then r = .premise ∨ r = .assume else ∃ rs, r = (reJ j rs).toFitch

def lineKept (fl : FLine) (l : PLine) : Prop :=
  fl.flFm = l.formula ∧ ruleKept l.justification fl.flRule

theorem numbered_mem {its : List FItem} {a b : Nat} {p : List Nat} {fl : FLine}
    (n : numbered its a b) (h : fl ∈ flatItems its p) : a ≤ fl.flNum ∧ fl.flNum < b := by
  have : fl.flNum ∈ (flatItems its p).map FLine.flNum := List.mem_map_of_mem h
  rw [n.2.1 p, List.mem_range'_1] at this
  omega

theorem nest_rep {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat}
    (hj : (C.srcLine m).justification ≠ .assumption) :
    ∀ {as : List Nat} {pv : Prov} {cnt : Nat} {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
      {p : List Nat}, C.nest bk τ m as pv cnt = (its, e, f, c) →
      ∃ fl ∈ flatItems its p,
        fl.flFm = (C.srcLine m).formula.mapn
          (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula (C.srcLine m).justification)) ∧
        ∃ rs, fl.flRule = (reJ (C.srcLine m).justification rs).toFitch
  | [], pv, cnt, its, e, f, c, p, run => by
      simp only [CFCtx.nest] at run
      rcases r : C.parts bk (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula
          (C.srcLine m).justification)) (partsOf (C.srcLine m).justification) pv cnt with
        ⟨pits, rs, c1⟩
      simp only [CFCtx.lineBody, hj, ↓reduceIte, r, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨⟨c1, (C.srcLine m).formula.mapn (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula
          (C.srcLine m).justification)), (reJ (C.srcLine m).justification rs).toFitch, p⟩,
        by simp [flatItems_append, flatItems, flatItem], rfl, rs, rfl⟩
  | a :: as, pv, cnt, its, e, f, c, p, run => by
      rcases r : C.nest bk τ m as ((a, cnt, (C.cfFm a).mapn τ) :: pv) (cnt + 1) with
        ⟨inner, e', f', c1⟩
      simp only [CFCtx.nest, r, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨fl, hfl, h1, h2⟩ := nest_rep hj (p := p ++ [cnt]) r
      exact ⟨fl, by simp [flatItems, flatItem, hfl], h1, h2⟩

theorem srcStep_rep {P : LemmonProof} {pv0 : Prov} {bk : Bank} {l : PLine} {cnt : Nat}
    {s : List FItem} {c : Nat} (run : (mkCtx P).srcStep pv0 bk l.lineNumber cnt = (s, c))
    (cor : lemmonCorrect P) (hl : l ∈ P) (np : l.lineNumber ∉ (mkCtx P).cfPrem) :
    ∃ fl ∈ flatItems s [], lineKept fl l := by
  rcases r : (mkCtx P).nest bk id l.lineNumber
      (((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem)) pv0 cnt with
    ⟨s', e, f, c'⟩
  simp only [CFCtx.srcStep, np, ↓reduceIte, r, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have sl := src_srcLine cor hl
  by_cases hj : l.justification = .assumption
  · have refs : l.references = NSet.single l.lineNumber := by
      rw [src_refs cor hl, hj]; rfl
    have mm : l.lineNumber ∈
        ((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem) :=
      List.mem_filter.2 ⟨(cfDeps_refs cor hl).2 (by rw [refs]; exact NSet.mem_single.2 rfl),
        by simpa using np⟩
    have mem : ∀ a ∈ ((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem),
        a = l.lineNumber := by
      intro a ha
      have := (cfDeps_refs cor hl).1 (List.mem_filter.1 ha).1
      rw [refs] at this
      exact NSet.mem_single.1 this
    generalize ((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem) = as
      at r mm mem
    cases as with
    | nil => simp at mm
    | cons a as =>
        have ha := mem a List.mem_cons_self
        subst ha
        rcases r1 : (mkCtx P).nest bk id l.lineNumber as
            ((l.lineNumber, cnt, ((mkCtx P).cfFm l.lineNumber).mapn id) :: pv0) (cnt + 1) with
          ⟨inner, e', f', c1⟩
        simp only [CFCtx.nest, r1, Prod.mk.injEq] at r
        obtain ⟨rfl, rfl, rfl, rfl⟩ := r
        refine ⟨⟨cnt, ((mkCtx P).cfFm l.lineNumber).mapn id, .assume, [cnt]⟩,
          by simp [flatItems, flatItem], ?_, ?_⟩
        · simp [src_cfFm cor hl]
        · simp [ruleKept, hj]
  · have hj' : ((mkCtx P).srcLine l.lineNumber).justification ≠ .assumption := by rw [sl]; exact hj
    obtain ⟨fl, hfl, hfm, rs, hr⟩ := nest_rep hj' (p := []) r
    rw [sl] at hfm hr
    have e1 : l.formula.mapn ((mkCtx P).eigW id (lineEigen P l.formula l.justification)) =
        l.formula := by
      rw [eigW_agrees cor hl (Or.inl rfl)]; simp
    refine ⟨fl, hfl, by rw [hfm]; exact e1, ?_⟩
    simp only [ruleKept, hj, ↓reduceIte]
    exact ⟨rs, hr⟩

/-- The kept lines of the source blocks appear in source order. -/
theorem cfSteps_keep {P : LemmonProof} {pv0 : Prov} (cor : lemmonCorrect P) :
    ∀ {ls : LemmonProof} {bk : Bank} {cnt : Nat} {its : List FItem} {c : Nat},
      (mkCtx P).cfSteps pv0 bk cnt ls = (its, c) → (∀ l ∈ ls, l ∈ P) →
      (ls.map PLine.lineNumber).Pairwise (· < ·) →
      ∃ ρ : PLine → FLine,
        (∀ l ∈ ls, l.lineNumber ∉ (mkCtx P).cfPrem →
          ρ l ∈ flatItems its [] ∧ lineKept (ρ l) l) ∧
        (∀ l ∈ ls, ∀ l' ∈ ls, l.lineNumber ∉ (mkCtx P).cfPrem →
          l'.lineNumber ∉ (mkCtx P).cfPrem → l.lineNumber < l'.lineNumber →
          (ρ l).flNum < (ρ l').flNum)
  | [], _, _, _, _, _, _, _ =>
      ⟨fun _ => ⟨0, .bot, .premise, []⟩, fun _ h => absurd h List.not_mem_nil,
        fun _ h => absurd h List.not_mem_nil⟩
  | l :: ls, bk, cnt, its, c, run, sub, srt => by
      rcases r1 : (mkCtx P).bankStep bk l.lineNumber cnt with ⟨b, bk1, c1⟩
      rcases r2 : (mkCtx P).srcStep pv0 bk1 l.lineNumber c1 with ⟨s, c2⟩
      rcases r3 : (mkCtx P).cfSteps pv0 bk1 c2 ls with ⟨rest, c3⟩
      simp only [CFCtx.cfSteps, r1, r2, r3, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have lP := sub l List.mem_cons_self
      rw [List.map_cons, List.pairwise_cons] at srt
      have lt : ∀ l' ∈ ls, l.lineNumber < l'.lineNumber :=
        fun l' h => srt.1 _ (List.mem_map_of_mem h)
      obtain ⟨ρ, k, o⟩ := cfSteps_keep cor r3 (fun l' h => sub l' (List.mem_cons_of_mem _ h)) srt.2
      have nr := cfSteps_shape r3
      have ns := srcStep_shape r2
      have inRest : ∀ fl ∈ flatItems rest [], fl ∈ flatItems (b ++ s ++ rest) [] := by
        intro fl h; simp [flatItems_append, h]
      by_cases hp : l.lineNumber ∈ (mkCtx P).cfPrem
      · refine ⟨ρ, ?_, ?_⟩
        · intro l' hl' np
          rcases List.mem_cons.1 hl' with rfl | hl'
          · exact absurd hp np
          · obtain ⟨h1, h2⟩ := k l' hl' np
            exact ⟨inRest _ h1, h2⟩
        · intro l1 h1 l2 h2 p1 p2 lt12
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact absurd hp p1
          rcases List.mem_cons.1 h2 with rfl | h2
          · exact absurd hp p2
          exact o l1 h1 l2 h2 p1 p2 lt12
      · obtain ⟨fl0, hfl0, kept0⟩ := srcStep_rep r2 cor lP hp
        have n0 := (numbered_mem ns hfl0).2
        have big : ∀ l' ∈ ls, l'.lineNumber ∉ (mkCtx P).cfPrem → c2 ≤ (ρ l').flNum :=
          fun l' h np => (numbered_mem nr (k l' h np).1).1
        have ne : ∀ l' ∈ ls, l' ≠ l := fun l' h e => by
          have := lt l' h; rw [e] at this; omega
        refine ⟨fun l' => if l' = l then fl0 else ρ l', ?_, ?_⟩
        · intro l' hl' np
          rcases List.mem_cons.1 hl' with rfl | hl'
          · simp only [ite_true]
            exact ⟨by simp [flatItems_append, hfl0], kept0⟩
          · simp only [ne l' hl', ite_false]
            obtain ⟨h1, h2⟩ := k l' hl' np
            exact ⟨inRest _ h1, h2⟩
        · intro l1 h1 l2 h2 p1 p2 lt12
          by_cases e1 : l1 = l
          · subst e1
            have l2s : l2 ∈ ls := by
              rcases List.mem_cons.1 h2 with rfl | h2
              · omega
              · exact h2
            simp only [ite_true, ne l2 l2s, ite_false]
            have := big l2 l2s p2
            omega
          · have l1s : l1 ∈ ls := by
              rcases List.mem_cons.1 h1 with rfl | h1
              · exact absurd rfl e1
              · exact h1
            have l2s : l2 ∈ ls := by
              rcases List.mem_cons.1 h2 with rfl | h2
              · have := lt l1 l1s; omega
              · exact h2
            simp only [e1, ne l2 l2s, ite_false]
            exact o l1 l1s l2 l2s p1 p2 lt12

end LF
