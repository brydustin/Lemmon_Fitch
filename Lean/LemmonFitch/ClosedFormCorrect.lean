/-
Port of LF_Closed_Form_Correct.thy: the closed-form translation is correct, keeps
every source line, and has at most 17(n+1)² lines.
-/
import LemmonFitch.ClosedFormSize

namespace LF
set_option linter.unusedSimpArgs false

/-! ## The premise lines -/

theorem enumerate_cons {α : Type _} (n : Nat) (x : α) (xs : List α) :
    enumerate n (x :: xs) = (n, x) :: enumerate (n + 1) xs := by
  simp [enumerate, List.range'_succ]

/-- The premise line for an entry of `enumerate`, and the record of where it stands. -/
def premItem (g : Nat → Fm) (ia : Nat × Nat) : FItem := .line (ia.1 + 1) (g ia.2) .premise

def premEntry (g : Nat → Fm) (ia : Nat × Nat) : Nat × Nat × Fm := (ia.2, ia.1 + 1, g ia.2)

def premLine (g : Nat → Fm) (p : List Nat) (ia : Nat × Nat) : FLine := ⟨ia.1 + 1, g ia.2, .premise, p⟩

theorem flat_prems (g : Nat → Fm) (p : List Nat) : ∀ L : List (Nat × Nat),
    flatItems (L.map (premItem g)) p = L.map (premLine g p)
  | [] => rfl
  | ia :: L => by simp [flatItems, flatItem, premItem, premLine, flat_prems g p L]

theorem prems_nums (g : Nat → Fm) (p : List Nat) : ∀ (n : Nat) (xs : List Nat),
    ((enumerate n xs).map (premLine g p)).map FLine.flNum = List.range' (n + 1) xs.length
  | n, [] => by simp [enumerate]
  | n, x :: xs => by
      rw [enumerate_cons, List.map_cons, List.map_cons, prems_nums g p (n + 1) xs]
      simp [premLine, List.range'_succ]

theorem prems_lookup (g : Nat → Fm) (p : List Nat) : ∀ (n : Nat) (xs : List Nat),
    xs.Pairwise (· < ·) → ∀ a ∈ xs,
      ((enumerate n xs).map (premEntry g)).lookup a = some ((provLine ((enumerate n xs).map
          (premEntry g)) a).1, g a) ∧
        n + 1 ≤ (provLine ((enumerate n xs).map (premEntry g)) a).1 ∧
        (provLine ((enumerate n xs).map (premEntry g)) a).1 < n + 1 + xs.length ∧
        (⟨(provLine ((enumerate n xs).map (premEntry g)) a).1, g a, .premise, p⟩ : FLine) ∈
          (enumerate n xs).map (premLine g p)
  | n, [], _, a, ha => absurd ha List.not_mem_nil
  | n, x :: xs, s, a, ha => by
      rw [enumerate_cons, List.map_cons, List.map_cons]
      by_cases hax : a = x
      · subst hax
        have lk : ((premEntry g (n, a)) :: (enumerate (n + 1) xs).map (premEntry g)).lookup a =
            some (n + 1, g a) := by
          simp only [premEntry]; exact lookup_cons_self _ _ _
        simp only [provLine, lk, Option.getD_some]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [premLine]
      · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left hax
        obtain ⟨h1, h2, h3, h4⟩ := prems_lookup g p (n + 1) xs (List.pairwise_cons.1 s).2 a ha'
        have lk : ((premEntry g (n, x)) :: (enumerate (n + 1) xs).map (premEntry g)).lookup a =
            ((enumerate (n + 1) xs).map (premEntry g)).lookup a := by
          simp only [premEntry]; exact lookup_cons_ne _ _ hax
        simp only [provLine, lk] at h1 h2 h3 h4 ⊢
        exact ⟨h1, by omega, by simp; omega, List.mem_cons_of_mem _ h4⟩

theorem provLine_cons_self (a : Nat) (x : Nat × Fm) (l : Prov) :
    provLine ((a, x) :: l) a = x := by
  simp [provLine, lookup_cons_self]

theorem provLine_cons_ne {a b : Nat} (x : Nat × Fm) (l : Prov) (h : b ≠ a) :
    provLine ((a, x) :: l) b = provLine l b := by
  simp [provLine, lookup_cons_ne _ _ h]

theorem prems_order (g : Nat → Fm) : ∀ (n : Nat) (xs : List Nat), xs.Pairwise (· < ·) →
    ∀ a ∈ xs, ∀ b ∈ xs, a < b →
      (provLine ((enumerate n xs).map (premEntry g)) a).1 <
        (provLine ((enumerate n xs).map (premEntry g)) b).1
  | n, [], _, a, ha, _, _, _ => absurd ha List.not_mem_nil
  | n, x :: xs, s, a, ha, b, hb, lt => by
      have hx : ∀ y ∈ xs, x < y := (List.pairwise_cons.1 s).1
      have s' := (List.pairwise_cons.1 s).2
      have hb' : b ∈ xs := by
        rcases List.mem_cons.1 hb with rfl | hb
        · rcases List.mem_cons.1 ha with rfl | ha
          · omega
          · have := hx a ha; omega
        · exact hb
      have bx : b ≠ x := fun e => by have := hx b hb'; omega
      have pb := (prems_lookup g [] (n + 1) xs s' b hb').2.1
      rw [enumerate_cons, List.map_cons, show premEntry g (n, x) = (x, n + 1, g x) from rfl,
        provLine_cons_ne _ _ bx]
      by_cases hax : a = x
      · subst hax
        rw [provLine_cons_self]
        simp only at pb ⊢
        omega
      · have ha' : a ∈ xs := (List.mem_cons.1 ha).resolve_left hax
        rw [provLine_cons_ne _ _ hax]
        exact prems_order g (n + 1) xs s' a ha' b hb' lt

/-! ## The premises of the source -/

theorem cfPrem_some {P : LemmonProof} {l : PLine} (h : P.getLast? = some l) :
    (mkCtx P).cfPrem = l.references.toList := by
  simp [mkCtx, h]

theorem cfPrem_none {P : LemmonProof} (h : P.getLast? = none) : (mkCtx P).cfPrem = [] := by
  simp [mkCtx, h]

theorem cfPrem_sorted (P : LemmonProof) : (mkCtx P).cfPrem.Pairwise (· < ·) := by
  cases h : P.getLast? with
  | none => rw [cfPrem_none h]; exact List.Pairwise.nil
  | some l => rw [cfPrem_some h]; exact l.references.sorted

theorem depFms_sorted {P : LemmonProof} (cor : lemmonCorrect P) (S : NSet)
    (hS : ∀ x ∈ S, x ∈ P.map PLine.lineNumber) :
    depFms P S = S.toList.map (mkCtx P).cfFm := by
  have q : (P.filter (fun l => decide (l.lineNumber ∈ S))).map PLine.lineNumber = S.toList := by
    apply eq_of_sorted_mem_iff
    · exact cor.1.sublist (List.filter_sublist.map _)
    · exact S.sorted
    · intro x
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨l, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hS x hx)
        exact ⟨l, ⟨hl, hx⟩, rfl⟩
  unfold depFms
  rw [← q, List.map_map]
  apply List.map_congr_left
  intro l hl
  exact (src_cfFm cor (List.mem_filter.1 hl).1).symm

/-! ## The last line -/

theorem lineBody_fm {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat} {pv : Prov} {cnt : Nat}
    {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
    (run : C.lineBody bk τ m pv cnt = (its, e, f, c)) :
    f = (C.srcLine m).formula.mapn
      (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula (C.srcLine m).justification)) := by
  by_cases hj : (C.srcLine m).justification = .assumption
  · simp only [CFCtx.lineBody, hj, ↓reduceIte, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl, _⟩ := run
    rw [hj]
  · rcases r : C.parts bk (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula
        (C.srcLine m).justification)) (partsOf (C.srcLine m).justification) pv cnt with
      ⟨pits, rs, c1⟩
    simp only [CFCtx.lineBody, hj, ↓reduceIte, r, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl, _⟩ := run
    rfl

theorem cfSteps_last {C : CFCtx} {pv0 : Prov} {l : PLine} :
    ∀ {ls : LemmonProof} {bk : Bank} {cnt : Nat} {its : List FItem} {c : Nat},
      C.cfSteps pv0 bk cnt ls = (its, c) → ls.getLast? = some l →
      ∃ pre bk' c' s, its = pre ++ s ∧ C.srcStep pv0 bk' l.lineNumber c' = (s, c)
  | [], _, _, _, _, _, h => by simp at h
  | l0 :: ls, bk, cnt, its, c, run, hl => by
      rcases r1 : C.bankStep bk l0.lineNumber cnt with ⟨b, bk1, c1⟩
      rcases r2 : C.srcStep pv0 bk1 l0.lineNumber c1 with ⟨s, c2⟩
      rcases r3 : C.cfSteps pv0 bk1 c2 ls with ⟨rest, c3⟩
      simp only [CFCtx.cfSteps, r1, r2, r3, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      cases ls with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          simp only [CFCtx.cfSteps, Prod.mk.injEq] at r3
          obtain ⟨rfl, rfl⟩ := r3
          exact ⟨b, bk1, c1, s, by simp, r2⟩
      | cons l1 ls =>
          rw [List.getLast?_cons_cons] at hl
          obtain ⟨pre, bk', c', s', h1, h2⟩ := cfSteps_last r3 hl
          exact ⟨b ++ s ++ pre, bk', c', s', by simp [h1], h2⟩

theorem cfSteps_conclusion {P : LemmonProof} {pv0 : Prov} {bk : Bank} {cnt0 : Nat}
    {body : List FItem} {cnt : Nat} (run : (mkCtx P).cfSteps pv0 bk cnt0 P = (body, cnt))
    (cor : lemmonCorrect P) {l : PLine} (hlast : P.getLast? = some l)
    (na : ¬ (mkCtx P).isAsm l.lineNumber = true) :
    ∃ e r, body.getLast? = some (.line e l.formula r) := by
  have lP := List.mem_of_getLast? hlast
  obtain ⟨pre, bk', c', s, hb, r⟩ := cfSteps_last run hlast
  have j : l.justification ≠ .assumption := fun h => na ((src_isAsm cor lP).2 h)
  have pr : ∀ x, x ∈ (mkCtx P).cfPrem ↔ x ∈ l.references := by
    intro x; rw [cfPrem_some hlast]; rfl
  have np : l.lineNumber ∉ (mkCtx P).cfPrem := by
    intro h
    obtain ⟨_, _, _, _, _, _, lt⟩ :=
      src_refs_asm cor (l.lineNumber + 1) (Nat.lt_succ_self _) lP ((pr _).1 h)
    exact absurd (lt j) (Nat.lt_irrefl _)
  have as : ((mkCtx P).cfDeps l.lineNumber).filter (fun a => a ∉ (mkCtx P).cfPrem) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simpa using (pr a).2 ((cfDeps_refs cor lP).1 ha)
  rcases rn : (mkCtx P).nest bk' id l.lineNumber [] pv0 c' with ⟨s', e, f, c''⟩
  simp only [CFCtx.srcStep, np, ↓reduceIte, as, rn, Prod.mk.injEq] at r
  obtain ⟨rfl, rfl⟩ := r
  obtain ⟨_, _, _, _, rr, ls⟩ := nest_shape rn
  have lb : (mkCtx P).lineBody bk' id l.lineNumber pv0 c' = (s', e, f, c'') := by
    simpa [CFCtx.nest] using rn
  have hf := lineBody_fm lb
  rw [src_srcLine cor lP] at hf
  have e1 : l.formula.mapn ((mkCtx P).eigW id (lineEigen P l.formula l.justification)) =
      l.formula := by
    rw [eigW_agrees cor lP (Or.inl rfl)]; simp
  refine ⟨e, rr, ?_⟩
  rw [hb, List.getLast?_append, ls]
  rw [hf] at ls ⊢
  simp only [Option.some_or]
  rw [show (mkCtx P).cfP = P from rfl, e1]

theorem conclusion_from_last {F : FitchProof} {n : Nat} {f : Fm} {r : FRule}
    (h : F.getLast? = some (.line n f r)) :
    concludesAtTop F = true ∧ fitchConclusion F = some f := by
  obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.1 h
  simp [concludesAtTop, fitchConclusion, flatten, flatItems_append, flatItems, flatItem,
    FItem.isLine]

/-! ## Kept lines

Each source line has a line of the Fitch proof that keeps it, and these lines
come in source order, except that a premise may move above earlier lines. -/

def keepsLines (F : FitchProof) (P : LemmonProof) : Prop :=
  ∃ ρ : PLine → FLine, ∀ l ∈ P, ρ l ∈ flatten F ∧ lineKept (ρ l) l ∧
    ∀ l' ∈ P, l.lineNumber < l'.lineNumber →
      ((ρ l).flRule = .premise ∨ (ρ l').flRule ≠ .premise) → (ρ l).flNum < (ρ l').flNum

theorem eq_of_nodup_map {α β : Type _} {f : α → β} : ∀ {L : List α}, (L.map f).Nodup →
    ∀ {x y : α}, x ∈ L → y ∈ L → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: L, h, x, y, hx, hy, e => by
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem hy') h.1
      · exact absurd (e ▸ List.mem_map_of_mem hx') h.1
      · exact eq_of_nodup_map h.2 hx' hy' e

/-- Distinct source lines are kept by distinct lines. -/
theorem keepsLines_inj {F : FitchProof} {P : LemmonProof} (k : keepsLines F P)
    (d : (P.map PLine.lineNumber).Nodup) :
    ∃ ρ : PLine → FLine, (∀ l ∈ P, ∀ l' ∈ P, ρ l = ρ l' → l = l') ∧
      ∀ l ∈ P, ρ l ∈ flatten F ∧ lineKept (ρ l) l := by
  obtain ⟨ρ, hρ⟩ := k
  have lt : ∀ l ∈ P, ∀ l' ∈ P, l.lineNumber < l'.lineNumber → ρ l ≠ ρ l' := by
    intro l hl l' hl' hlt eq
    have c : (ρ l).flRule = .premise ∨ (ρ l').flRule ≠ .premise := by
      by_cases h : (ρ l).flRule = .premise
      · exact Or.inl h
      · exact Or.inr (eq ▸ h)
    have := (hρ l hl).2.2 l' hl' hlt c
    rw [eq] at this
    exact Nat.lt_irrefl _ this
  refine ⟨ρ, fun l hl l' hl' eq => ?_, fun l hl => ⟨(hρ l hl).1, (hρ l hl).2.1⟩⟩
  by_cases e : l.lineNumber = l'.lineNumber
  · exact eq_of_nodup_map d hl hl' e
  · rcases Nat.lt_or_gt_of_ne e with h | h
    · exact absurd eq (lt l hl l' hl' h)
    · exact absurd eq.symm (lt l' hl' l hl h)

/-! ## The translation is correct -/

theorem dropWhile_append_all {α : Type _} {p : α → Bool} {ys : List α} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = true) → (xs ++ ys).dropWhile p = ys.dropWhile p
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.cons_append, List.dropWhile_cons_of_pos (h x List.mem_cons_self)]
      exact dropWhile_append_all (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem range'_append_eq {s m n t : Nat} (h : t = s + m) :
    List.range' s m ++ List.range' t n = List.range' s (m + n) := by
  subst h; exact List.range'_append_1

theorem closedFormTranslation_correct {P : LemmonProof} (cor : lemmonCorrect P) :
    fitchCorrect (closedFormTranslation P) ∧
    fitchPremises (closedFormTranslation P) = openPremises P ∧
    fitchConclusion (closedFormTranslation P) = conclusion P ∧
    keepsLines (closedFormTranslation P) P ∧
    (flatten (closedFormTranslation P)).length ≤ 17 * (P.length + 1) ^ 2 := by
  rcases run : (mkCtx P).cfSteps (premProv (mkCtx P)) [] ((mkCtx P).cfPrem.length + 1) P with
    ⟨body, cnt⟩
  have hF : closedFormTranslation P =
      (enumerate 0 (mkCtx P).cfPrem).map (premItem (mkCtx P).cfFm) ++ body ++
        (match P.getLast? with
          | some l => if (mkCtx P).isAsm l.lineNumber then
              [FItem.line cnt ((mkCtx P).cfFm l.lineNumber)
                (.reit (provLine (premProv (mkCtx P)) l.lineNumber).1)] else []
          | none => []) := by
    simp only [closedFormTranslation, run]; rfl
  have hpv : premProv (mkCtx P) = (enumerate 0 (mkCtx P).cfPrem).map (premEntry (mkCtx P).cfFm) :=
    rfl
  generalize hG : closedFormTranslation P = F at hF ⊢
  generalize ht : (match P.getLast? with
          | some l => if (mkCtx P).isAsm l.lineNumber then
              [FItem.line cnt ((mkCtx P).cfFm l.lineNumber)
                (.reit (provLine (premProv (mkCtx P)) l.lineNumber).1)] else []
          | none => []) = tl at hF
  have htl : (P.getLast? = none → tl = []) ∧
      ∀ l, P.getLast? = some l →
        ((mkCtx P).isAsm l.lineNumber = true → tl = [FItem.line cnt ((mkCtx P).cfFm l.lineNumber)
            (.reit (provLine (premProv (mkCtx P)) l.lineNumber).1)]) ∧
        (¬ (mkCtx P).isAsm l.lineNumber = true → tl = []) := by
    subst ht
    refine ⟨fun h => by simp [h], fun l h => ⟨fun ha => by simp [h, ha], fun ha => by simp [h, ha]⟩⟩
  -- names for the parts
  have sPr := cfPrem_sorted P
  have nb := cfSteps_shape run
  obtain ⟨kc, nbody, cl⟩ := nb
  have fpr : ∀ p, flatItems ((enumerate 0 (mkCtx P).cfPrem).map (premItem (mkCtx P).cfFm)) p =
      (enumerate 0 (mkCtx P).cfPrem).map (premLine (mkCtx P).cfFm p) := fun p => flat_prems _ p _
  have flF : flatten F = (enumerate 0 (mkCtx P).cfPrem).map (premLine (mkCtx P).cfFm []) ++
      flatItems body [] ++ flatItems tl [] := by
    rw [hF, flatten, flatItems_append, flatItems_append, fpr]
  have bnp : ∀ fl ∈ flatItems body [], fl.flRule ≠ .premise := fun _ h => cleans_noPremise cl h
  -- the tail
  have tlines : ∀ fl ∈ flatItems tl [], fl.flNum = cnt ∧ fl.flRule ≠ .premise ∧
      fl.flRule ≠ .assume ∧ fl.flScope = [] := by
    intro fl hfl
    cases hl : P.getLast? with
    | none => rw [htl.1 hl] at hfl; simp [flatItems] at hfl
    | some l =>
        by_cases ha : (mkCtx P).isAsm l.lineNumber = true
        · rw [(htl.2 l hl).1 ha] at hfl
          simp only [flatItems, flatItem, List.append_nil, List.mem_singleton] at hfl
          subst hfl
          simp
        · rw [(htl.2 l hl).2 ha] at hfl; simp [flatItems] at hfl
  have tlen : tl.length ≤ 1 ∧ (flatItems tl []).map FLine.flNum = List.range' cnt tl.length := by
    cases hl : P.getLast? with
    | none => rw [htl.1 hl]; simp [flatItems]
    | some l =>
        by_cases ha : (mkCtx P).isAsm l.lineNumber = true
        · rw [(htl.2 l hl).1 ha]; simp [flatItems, flatItem]
        · rw [(htl.2 l hl).2 ha]; simp [flatItems]
  -- numbering
  have nums : (flatten F).map FLine.flNum = List.range' 1 (cnt - 1 + tl.length) := by
    rw [flF, List.map_append, List.map_append, prems_nums, nbody [], tlen.2, range'_append_eq,
      range'_append_eq]
    · congr 1; omega
    · omega
    · omega
  have srt : ((flatten F).map FLine.flNum).Pairwise (· < ·) := by
    rw [nums]; exact List.pairwise_lt_range'
  have d : distinctNums F := srt.imp (fun h => Nat.ne_of_lt h)
  -- the premises
  have pl : ∀ a ∈ (mkCtx P).cfPrem,
      (premProv (mkCtx P)).lookup a =
          some ((provLine (premProv (mkCtx P)) a).1, (mkCtx P).cfFm a) ∧
        1 ≤ (provLine (premProv (mkCtx P)) a).1 ∧
        (provLine (premProv (mkCtx P)) a).1 < (mkCtx P).cfPrem.length + 1 ∧
        (⟨(provLine (premProv (mkCtx P)) a).1, (mkCtx P).cfFm a, .premise, []⟩ : FLine) ∈
          flatten F := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := prems_lookup (mkCtx P).cfFm [] 0 _ sPr a ha
    rw [hpv]
    refine ⟨h1, by omega, by omega, ?_⟩
    rw [flF]; simp only [List.mem_append]; exact Or.inl (Or.inl h4)
  have isPrem : ∀ fl ∈ flatten F, fl.flRule = .premise →
      fl ∈ (enumerate 0 (mkCtx P).cfPrem).map (premLine (mkCtx P).cfFm []) := by
    intro fl hfl hp
    rw [flF, List.mem_append, List.mem_append] at hfl
    rcases hfl with (h | h) | h
    · exact h
    · exact absurd hp (bnp fl h)
    · exact absurd hp (tlines fl h).2.1
  have pok : premsOK F P := by
    intro fl hfl hp a ha
    obtain ⟨ia, _, rfl⟩ := List.mem_map.1 (isPrem fl hfl hp)
    exact names_cfFm ha
  have pv0 : ∀ a ∈ (mkCtx P).cfPrem,
      provOK F [] (mkCtx P) id (premProv (mkCtx P)) ((mkCtx P).cfPrem.length + 1) a := by
    intro a ha
    obtain ⟨h1, _, h3, h4⟩ := pl a ha
    exact ⟨_, by simpa using h1, h3, by simpa using avail_line h4⟩
  have w : within F ((enumerate 0 (mkCtx P).cfPrem).map (premItem (mkCtx P).cfFm) ++ body ++ tl)
      [] := by rw [← hF]; exact within_top F
  have wb := (within_append.1 (within_append.1 w).1).2
  have gb : allGood F body [] :=
    cfSteps_good cor d pok run (List.nil_append P).symm wb (fun _ h => absurd h List.not_mem_nil)
      pv0
  have gp : allGood F ((enumerate 0 (mkCtx P).cfPrem).map (premItem (mkCtx P).cfFm)) [] := by
    intro fl hfl
    rw [fpr] at hfl
    obtain ⟨ia, _, rfl⟩ := List.mem_map.1 hfl
    exact ⟨by simp [citationOK, premLine, FRule.citedLines, FRule.citedSubs],
      fun _ h => absurd rfl h⟩
  have gt : allGood F tl [] := by
    cases hl : P.getLast? with
    | none => rw [htl.1 hl]; exact allGood_nil F []
    | some l =>
        by_cases ha : (mkCtx P).isAsm l.lineNumber = true
        · rw [(htl.2 l hl).1 ha]
          have lP := List.mem_of_getLast? hl
          have j := (src_isAsm cor lP).1 ha
          have mP : l.lineNumber ∈ (mkCtx P).cfPrem := by
            rw [cfPrem_some hl]
            show l.lineNumber ∈ l.references
            rw [src_refs cor lP, j]; exact NSet.mem_single.2 rfl
          obtain ⟨_, _, h3, h4⟩ := pl _ mP
          apply goodLine_intro d
          · intro m hm
            simp only [FRule.citedLines, List.mem_singleton] at hm
            subst hm
            exact ⟨by omega, _, avail_line h4⟩
          · intro s hs; simp [FRule.citedSubs] at hs
          · intro _ _
            simp [FRule.toLemmon, ruleOK, avail_fmAt d (avail_line h4)]
        · rw [(htl.2 l hl).2 ha]; exact allGood_nil F []
  have allF : allGood F F [] := by
    have := allGood_append.2 ⟨allGood_append.2 ⟨gp, gb⟩, gt⟩
    rwa [← hF] at this
  have good : ∀ fl ∈ flatten F, goodLine F fl := allF
  -- the conclusion
  have concl : concludesAtTop F = true ∧ fitchConclusion F = conclusion P := by
    cases hl : P.getLast? with
    | none =>
        have P0 : P = [] := List.getLast?_eq_none_iff.1 hl
        have b0 : body = [] := by
          subst P0; simp only [CFCtx.cfSteps, Prod.mk.injEq] at run; exact run.1.symm
        have F0 : F = [] := by
          rw [hF, htl.1 hl, b0, cfPrem_none hl]; rfl
        subst F0
        simp [concludesAtTop, fitchConclusion, conclusion, hl, flatten, flatItems]
    | some l =>
        have lP := List.mem_of_getLast? hl
        have cP : conclusion P = some l.formula := by simp [conclusion, hl]
        rw [cP]
        by_cases ha : (mkCtx P).isAsm l.lineNumber = true
        · have := conclusion_from_last (F := F) (n := cnt) (f := (mkCtx P).cfFm l.lineNumber)
            (r := .reit (provLine (premProv (mkCtx P)) l.lineNumber).1)
            (by rw [hF, (htl.2 l hl).1 ha]; simp)
          rw [src_cfFm cor lP] at this
          exact this
        · obtain ⟨e, r, hb⟩ := cfSteps_conclusion run cor hl ha
          have hl2 : F.getLast? = some (.line e l.formula r) := by
            rw [hF, (htl.2 l hl).2 ha, List.append_nil, List.getLast?_append, hb]; rfl
          exact conclusion_from_last hl2
  -- well-formedness
  have wf : fitchWF F := by
    refine ⟨srt, ?_, ?_, ?_, ?_, concl.1, ?_⟩
    · rw [hF, noAssumeLinesItems_iff]
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | h
      · obtain ⟨ia, _, rfl⟩ := List.mem_map.1 h
        simp [premItem, noAssumeLinesItem]
      · exact noAssumeLinesItems_iff.1 (cleans_noAssume cl) it h
      · cases hl : P.getLast? with
        | none => rw [htl.1 hl] at h; simp at h
        | some l =>
            by_cases ha : (mkCtx P).isAsm l.lineNumber = true
            · rw [(htl.2 l hl).1 ha, List.mem_singleton] at h
              subst h; simp [noAssumeLinesItem]
            · rw [(htl.2 l hl).2 ha] at h; simp at h
    · rw [List.all_eq_true]
      intro fl hfl
      by_cases hp : fl.flRule = .premise
      · obtain ⟨ia, _, rfl⟩ := List.mem_map.1 (isPrem fl hfl hp)
        simp [premLine]
      · simp [hp]
    · unfold premisesFirst
      rw [flF, List.append_assoc, dropWhile_append_all]
      · rw [List.all_eq_true]
        intro fl hfl
        have hm := (List.dropWhile_sublist _).subset hfl
        rw [List.mem_append] at hm
        rcases hm with h | h
        · simp [bnp fl h]
        · simp [(tlines fl h).2.1]
      · intro fl hfl
        obtain ⟨ia, _, rfl⟩ := List.mem_map.1 hfl
        simp [premLine]
    · rw [hF, lastIsLineItems_iff]
      intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | h
      · obtain ⟨ia, _, rfl⟩ := List.mem_map.1 h
        simp [premItem, lastIsLineItem]
      · exact lastIsLineItems_iff.1 (cleans_lastIsLine cl) it h
      · cases hl : P.getLast? with
        | none => rw [htl.1 hl] at h; simp at h
        | some l =>
            by_cases ha : (mkCtx P).isAsm l.lineNumber = true
            · rw [(htl.2 l hl).1 ha, List.mem_singleton] at h
              subst h; simp [lastIsLineItem]
            · rw [(htl.2 l hl).2 ha] at h; simp at h
    · rw [List.all_eq_true]
      exact fun fl hfl => (good fl hfl).1
  refine ⟨fitchCorrect_ruleLines wf (fun fl hfl ha hp => (good fl hfl).2 ha hp), ?_, concl.2, ?_, ?_⟩
  -- the premises
  · have filt : (flatten F).filter (fun fl => fl.flRule == .premise) =
        (enumerate 0 (mkCtx P).cfPrem).map (premLine (mkCtx P).cfFm []) := by
      rw [flF, List.filter_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2,
        List.filter_eq_nil_iff.2]
      · simp
      · intro fl h; simp [(tlines fl h).2.1]
      · intro fl h; simp [bnp fl h]
      · intro fl h
        obtain ⟨ia, _, rfl⟩ := List.mem_map.1 h
        simp [premLine]
    have fms : ((enumerate 0 (mkCtx P).cfPrem).map (premLine (mkCtx P).cfFm [])).map FLine.flFm =
        (mkCtx P).cfPrem.map (mkCtx P).cfFm := by
      rw [List.map_map, show FLine.flFm ∘ premLine (mkCtx P).cfFm [] = (mkCtx P).cfFm ∘ Prod.snd
        from rfl, ← List.map_map, map_snd_enumerate]
    rw [fitchPremises, filt, fms]
    cases hl : P.getLast? with
    | none => simp [openPremises, hl, cfPrem_none hl]
    | some l =>
        have lP := List.mem_of_getLast? hl
        simp only [openPremises, hl, cfPrem_some hl]
        exact (depFms_sorted cor l.references (fun x hx => (src_facts cor lP).2.2.1 x hx)).symm
  -- the kept lines
  · obtain ⟨ρ', k1, k2⟩ := cfSteps_keep cor run (fun l h => h) cor.1
    refine ⟨fun l => if l.lineNumber ∈ (mkCtx P).cfPrem then
      ⟨(provLine (premProv (mkCtx P)) l.lineNumber).1, (mkCtx P).cfFm l.lineNumber, .premise, []⟩
      else ρ' l, fun l hl => ⟨?_, ?_, ?_⟩⟩
    · by_cases hp : l.lineNumber ∈ (mkCtx P).cfPrem
      · simp only [hp, ↓reduceIte]; exact (pl _ hp).2.2.2
      · simp only [hp, ↓reduceIte]
        rw [flF, List.mem_append, List.mem_append]
        exact Or.inl (Or.inr (k1 l hl hp).1)
    · by_cases hp : l.lineNumber ∈ (mkCtx P).cfPrem
      · simp only [hp, ↓reduceIte]
        have ne : P ≠ [] := by
          intro h; subst h; rw [cfPrem_none rfl] at hp; exact List.not_mem_nil hp
        cases hl' : P.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 hl') ne
        | some lst =>
            have lstP := List.mem_of_getLast? hl'
            have hr : l.lineNumber ∈ lst.references := by
              rw [cfPrem_some hl'] at hp; exact hp
            have ia := (src_ref_isAsm cor lstP hr).1
            have j := (src_isAsm cor hl).1 ia
            exact ⟨src_cfFm cor hl, by simp [ruleKept, j]⟩
      · simp only [hp, ↓reduceIte]; exact (k1 l hl hp).2
    · intro l' hl' lt c
      by_cases hp : l.lineNumber ∈ (mkCtx P).cfPrem <;>
        by_cases hp' : l'.lineNumber ∈ (mkCtx P).cfPrem <;>
        simp only [hp, hp', ↓reduceIte] at c ⊢
      · rw [hpv]
        exact prems_order _ 0 _ sPr _ hp _ hp' lt
      · have := (numbered_mem ⟨kc, nbody, cl⟩ (k1 l' hl' hp').1).1
        have := (pl _ hp).2.2.1
        omega
      · exact absurd (Or.resolve_right c (by simp)) (bnp _ (k1 l hl hp).1)
      · exact k2 l hl l' hl' hp hp' lt
  -- the size
  · have len : (flatten F).length ≤ cnt := by
      have := congrArg List.length nums
      simp only [List.length_map, List.length_range'] at this
      have := tlen.1
      omega
    have cnt_le := cfSteps_count (fun k => length_cfDeps cor k) (length_cfE P) run
    have := length_cfPrem cor
    grind
end LF
