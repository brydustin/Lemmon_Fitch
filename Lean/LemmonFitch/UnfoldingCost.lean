/-
Port of LF_Unfolding_Cost.thy: a family of correct Lemmon proofs whose checked
translation grows exponentially.
-/
import LemmonFitch.CitationGraph

namespace LF

/-! ## The direct translation is a positional image -/

theorem listAll2_of_map_eq {α β γ : Type _} {R : α → β → Prop} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map f = ys.map g →
      (∀ x y, y ∈ ys → f x = g y → R x y) → listAll2 R xs ys
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hR => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact ⟨hR x y (by simp) h.1,
        listAll2_of_map_eq h.2 (fun a b hb => hR a b (List.mem_cons_of_mem _ hb))⟩

theorem direct_positionalImage {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : positionalImage F P := by
  obtain ⟨corr, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  unfold positionalImage flatten
  refine listAll2_of_map_eq (buildItems_keys (boxesOf P) P []) ?_
  intro fl l hl e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e1, e2, ?_⟩
  rw [e3]
  unfold emittedRule
  split
  · rename_i ob
    simp only [opensBox, List.any_eq_true, beq_iff_eq] at ob
    obtain ⟨ac, hac, e⟩ := ob
    have ja := boxesOf_assumption corr hac
    rw [e, justAt, lookupLine_mem nd hl] at ja
    simp only [Option.map_some, Option.some.injEq] at ja
    simp [ruleMatches, ja]
  · unfold ruleMatches
    split
    · rename_i hj; simp [hj, Just.toFitch]
    · rfl

/-! ## Crossing discharges -/

/-- The argument of `theorem_10_ex11`, for any two discharges that cross: assumption `a`
is made before `b` and discharged from a line `c` that lies in `b`'s subproof. -/
theorem crossing_no_image {F : FitchProof}
    {P : LemmonProof} {l1 l2 : PLine} {a b c d : Nat}
    (wf : fitchWF F) (img : fitchImage F P)
    (h1 : l1 ∈ P) (j1 : l1.justification ≠ .assumption)
    (d1 : (a, c) ∈ l1.justification.dischargePairs)
    (h2 : l2 ∈ P) (j2 : l2.justification ≠ .assumption)
    (d2 : (b, d) ∈ l2.justification.dischargePairs)
    (ab : a < b) (bc : b ≤ c) (cd : c ≤ d) : False := by
  obtain ⟨s1, p1, hs1, a1, c1⟩ :=
    image_subproof wf img h1 j1 d1
  obtain ⟨s2, p2, hs2, a2, c2⟩ :=
    image_subproof wf img h2 j2 d2
  have r1 := subs_subrefs_proof hs1
  have r2 := subs_subrefs_proof hs2
  rw [a1, c1] at r1
  rw [a2, c2] at r2
  obtain ⟨-, ⟨fc, rc, ec⟩⟩ := subrefs_lines wf r1
  obtain ⟨⟨fb, eb⟩, -⟩ := subrefs_lines wf r2
  have A := (subs_span wf hs1 eb).2
    (by simp only [a1, c1]; omega)
  have B := (subs_span wf hs2 ec).2
    (by simp only [a2, c2]; omega)
  rw [a1] at A
  rw [a2] at B
  have e := congrArg List.getLast?
    (is_prefix_antisym A B)
  simp at e
  omega

/-! ## The family -/

/-- The line of the `k`th `P` of the chain. -/
def pLine (k : Nat) : Nat := if k = 0 then 1 else 2 * k + 2

/-- Example 11 with a chain between the assumptions and the conjunction.  Each step of
the chain derives `P ∧ P` from the previous `P`, cited twice, and then `P` again. -/
def doublingLine (n m : Nat) : PLine :=
  if m = 1 then ⟨1, Pf, .assumption, ⦃1⦄⟩
  else if m = 2 then ⟨2, Qf, .assumption, ⦃2⦄⟩
  else if m < 2 * n + 3 ∧ m % 2 = 1 then
    ⟨m, .conj Pf Pf, .andIntro (pLine ((m - 3) / 2)) (pLine ((m - 3) / 2)), ⦃1⦄⟩
  else if m < 2 * n + 3 then ⟨m, Pf, .andElimL (m - 1), ⦃1⦄⟩
  else if m = 2 * n + 3 then ⟨m, .conj Pf Qf, .andIntro (pLine n) 2, ⦃1, 2⦄⟩
  else if m = 2 * n + 4 then ⟨m, .impl Pf (.conj Pf Qf), .cp 1 (2 * n + 3), ⦃2⦄⟩
  else ⟨m, .impl Qf (.impl Pf (.conj Pf Qf)), .cp 2 (2 * n + 4), ⦃⦄⟩

def doubling (n : Nat) : LemmonProof := (List.range' 1 (2 * n + 5)).map (doublingLine n)

theorem doubling_0 : doubling 0 = ex11 := by decide +kernel

theorem doubling_1 : doubling 1 =
    [ ⟨1, Pf, .assumption, ⦃1⦄⟩
    , ⟨2, Qf, .assumption, ⦃2⦄⟩
    , ⟨3, .conj Pf Pf, .andIntro 1 1, ⦃1⦄⟩
    , ⟨4, Pf, .andElimL 3, ⦃1⦄⟩
    , ⟨5, .conj Pf Qf, .andIntro 4 2, ⦃1, 2⦄⟩
    , ⟨6, .impl Pf (.conj Pf Qf), .cp 1 5, ⦃2⦄⟩
    , ⟨7, .impl Qf (.impl Pf (.conj Pf Qf)), .cp 2 6, ⦃⦄⟩ ] := by decide +kernel

/-! ### The lines -/

@[simp] theorem lineNumber_doublingLine (n m : Nat) : (doublingLine n m).lineNumber = m := by
  unfold doublingLine
  repeat' split
  all_goals simp_all

theorem line_1 (n : Nat) : doublingLine n 1 = ⟨1, Pf, .assumption, ⦃1⦄⟩ := by
  simp [doublingLine]

theorem line_2 (n : Nat) : doublingLine n 2 = ⟨2, Qf, .assumption, ⦃2⦄⟩ := by
  simp [doublingLine]

theorem line_and {n k : Nat} (h : k < n) :
    doublingLine n (2 * k + 3) = ⟨2 * k + 3, .conj Pf Pf, .andIntro (pLine k) (pLine k), ⦃1⦄⟩ := by
  unfold doublingLine
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (2 * k + 3 - 3) / 2 = k by omega]

theorem line_elim {n k : Nat} (h : k < n) :
    doublingLine n (2 * k + 4) = ⟨2 * k + 4, Pf, .andElimL (2 * k + 3), ⦃1⦄⟩ := by
  unfold doublingLine
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * k + 4 - 1 = 2 * k + 3 by omega]

theorem line_conj (n : Nat) :
    doublingLine n (2 * n + 3) = ⟨2 * n + 3, .conj Pf Qf, .andIntro (pLine n) 2, ⦃1, 2⦄⟩ := by
  unfold doublingLine
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem line_cp1 (n : Nat) :
    doublingLine n (2 * n + 4) = ⟨2 * n + 4, .impl Pf (.conj Pf Qf), .cp 1 (2 * n + 3), ⦃2⦄⟩ := by
  unfold doublingLine
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

theorem line_cp2 (n : Nat) :
    doublingLine n (2 * n + 5)
      = ⟨2 * n + 5, .impl Qf (.impl Pf (.conj Pf Qf)), .cp 2 (2 * n + 4), ⦃⦄⟩ := by
  unfold doublingLine
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

theorem pLine_line {n k : Nat} (h : k ≤ n) :
    (doublingLine n (pLine k)).formula = Pf ∧ (doublingLine n (pLine k)).references = ⦃1⦄ ∧
      1 ≤ pLine k ∧ pLine k ≤ 2 * k + 2 := by
  cases k with
  | zero => simp [pLine, line_1]
  | succ j =>
      have e : pLine (j + 1) = 2 * j + 4 := by simp [pLine]; omega
      rw [e, line_elim (by omega)]
      exact ⟨rfl, rfl, by omega, by omega⟩

theorem doubling_line_cases {n m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 * n + 6) :
    m = 1 ∨ m = 2 ∨ (∃ k, k < n ∧ m = 2 * k + 3) ∨ (∃ k, k < n ∧ m = 2 * k + 4) ∨
      m = 2 * n + 3 ∨ m = 2 * n + 4 ∨ m = 2 * n + 5 := by
  by_cases a : m ≤ 2
  · omega
  by_cases b : m < 2 * n + 3
  · by_cases c : m % 2 = 1
    · exact Or.inr (Or.inr (Or.inl ⟨(m - 3) / 2, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(m - 4) / 2, by omega, by omega⟩)))
  · omega

/-! ### Correctness -/

theorem lookupLine_append (xs ys : LemmonProof) (m : Nat) :
    lookupLine (xs ++ ys) m = (lookupLine xs m).or (lookupLine ys m) := by
  induction xs with
  | nil => simp [lookupLine]
  | cons l ls ih =>
      simp only [List.cons_append, lookupLine]
      split <;> simp [ih]

theorem lookup_prefix (n j m : Nat) :
    lookupLine ((List.range' 1 j).map (doublingLine n)) m =
      if 1 ≤ m ∧ m ≤ j then some (doublingLine n m) else none := by
  induction j with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ j ih =>
      rw [List.range'_concat, List.map_append, lookupLine_append, ih]
      simp only [List.map_cons, List.map_nil, lookupLine, lineNumber_doublingLine, Nat.one_mul]
      by_cases h : 1 ≤ m ∧ m ≤ j
      · rw [ite_eq_left h, ite_eq_left (show 1 ≤ m ∧ m ≤ j + 1 by omega)]; rfl
      · rw [ite_eq_right h, Option.none_or]
        by_cases h' : 1 + j = m
        · subst h'; rw [ite_eq_left rfl, ite_eq_left (show 1 ≤ 1 + j ∧ 1 + j ≤ j + 1 by omega)]
        · rw [ite_eq_right h', ite_eq_right (show ¬ (1 ≤ m ∧ m ≤ j + 1) by omega)]

theorem nset_facts :
    NSet.single 1 = ⦃1⦄ ∧ NSet.single 2 = ⦃2⦄ ∧ NSet.sUnion [⦃1⦄, ⦃1⦄] = ⦃1⦄ ∧
      NSet.sUnion [⦃1⦄] = ⦃1⦄ ∧ NSet.sUnion [⦃1⦄, ⦃2⦄] = ⦃1, 2⦄ ∧
      (⦃1, 2⦄ : NSet).erase 1 = ⦃2⦄ ∧ (⦃2⦄ : NSet).erase 2 = ⦃⦄ := by
  decide

theorem doubling_lineOK {n m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 * n + 6) :
    lineOK ((List.range' 1 (m - 1)).map (doublingLine n)) (doublingLine n m) = true := by
  have lk : ∀ j i, 1 ≤ i → i ≤ j →
      lookupLine ((List.range' 1 j).map (doublingLine n)) i = some (doublingLine n i) :=
    fun j i a b => by rw [lookup_prefix, ite_eq_left (show 1 ≤ i ∧ i ≤ j from ⟨a, b⟩)]
  obtain ⟨s1, s2, u11, u1, u12, e1, e2⟩ := nset_facts
  rcases doubling_line_cases h1 h2 with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl | rfl | rfl
  · simp [lineOKGen, line_1, depsOf, s1, Just.citedLines, ruleOK]
  · simp [lineOKGen, line_2, depsOf, s2, Just.citedLines, ruleOK]
  · obtain ⟨pf, pr, p1, p2⟩ := pLine_line (Nat.le_of_lt hk)
    have lp := lk (2 * k + 2) (pLine k) p1 p2
    simp [lineOKGen, line_and hk, depsOf, depsAt, fmAt, Just.citedLines, ruleOK, lp, pf, pr, u11]
  · have lp := lk (2 * k + 3) (2 * k + 3) (by omega) (by omega)
    simp [lineOKGen, line_elim hk, line_and hk, depsOf, depsAt, fmAt, Just.citedLines, ruleOK,
      lp, u1]
  · obtain ⟨pf, pr, p1, p2⟩ := pLine_line (Nat.le_refl n)
    have lp := lk (2 * n + 2) (pLine n) p1 p2
    have l2 := lk (2 * n + 2) 2 (by omega) (by omega)
    simp [lineOKGen, line_conj, line_2, depsOf, depsAt, fmAt, Just.citedLines, ruleOK, lp, l2,
      pf, pr, u12]
  · have l1 := lk (2 * n + 3) 1 (by omega) (by omega)
    have l3 := lk (2 * n + 3) (2 * n + 3) (by omega) (by omega)
    simp [lineOKGen, line_cp1, line_conj, line_1, depsOf, depsAt, fmAt, justAt,
      isAssumptionLine, Just.citedLines, ruleOK, l1, l3, e1]
  · have l2 := lk (2 * n + 4) 2 (by omega) (by omega)
    have l4 := lk (2 * n + 4) (2 * n + 4) (by omega) (by omega)
    simp [lineOKGen, line_cp2, line_cp1, line_2, depsOf, depsAt, fmAt, justAt,
      isAssumptionLine, Just.citedLines, ruleOK, l2, l4, e2]

theorem doubling_correct (n : Nat) : lemmonCorrect (doubling n) := by
  refine ⟨?_, ?_⟩
  · simp only [doubling, List.map_map]
    have : (PLine.lineNumber ∘ doublingLine n) = id := by
      funext m; simp
    rw [this, List.map_id]
    exact List.pairwise_lt_range'
  · have : ∀ j, j ≤ 2 * n + 5 → checkFrom [] ((List.range' 1 j).map (doublingLine n)) = true := by
      intro j
      induction j with
      | zero => intro; rfl
      | succ j ih =>
          intro hj
          rw [List.range'_concat, List.map_append, List.map_cons, List.map_nil]
          simp only [checkFromGen_append, ih (by omega), Bool.true_and, List.nil_append]
          rw [show 1 + 1 * j = j + 1 by omega]
          have := doubling_lineOK (n := n) (m := j + 1) (by omega) (by omega)
          simpa using this
    exact this _ (Nat.le_refl _)

/-! ### Unfolding -/

/-- The `k`th `P` of the chain unfolds to a tree with `2 ^ k` leaves. -/
def chainTree : Nat → Deriv
  | 0 => .assume Pf 1
  | k + 1 => .andElimL Pf (.andIntro (.conj Pf Pf) (chainTree k) (chainTree k))

def doublingTree (n : Nat) : Deriv :=
  .cp (.impl Qf (.impl Pf (.conj Pf Qf))) 2 Qf
    (.cp (.impl Pf (.conj Pf Qf)) 1 Pf (.andIntro (.conj Pf Qf) (chainTree n) (.assume Qf 2)))

theorem doubling_mem {n m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 * n + 6) :
    doublingLine n m ∈ doubling n :=
  List.mem_map.2 ⟨m, List.mem_range'_1.2 ⟨h1, by omega⟩, rfl⟩

theorem lookup_doubling {n m : Nat} (h1 : 1 ≤ m) (h2 : m < 2 * n + 6) :
    lookupLine (doubling n) m = some (doublingLine n m) := by
  unfold doubling; rw [lookup_prefix, ite_eq_left (by omega)]

theorem doubling_discharged (n : Nat) :
    1 ∈ dischargedAssumps (doubling n) ∧ 2 ∈ dischargedAssumps (doubling n) := by
  have b1 : (1, 2 * n + 3) ∈ boxesOf (doubling n) :=
    List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, doubling_mem (m := 2 * n + 4) (by omega) (by omega),
      rfl⟩, by rw [line_cp1]; simp [Just.dischargePairs]⟩
  have b2 : (2, 2 * n + 4) ∈ boxesOf (doubling n) :=
    List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, doubling_mem (m := 2 * n + 5) (by omega) (by omega),
      rfl⟩, by rw [line_cp2]; simp [Just.dischargePairs]⟩
  exact ⟨List.mem_map.2 ⟨_, b1, rfl⟩, List.mem_map.2 ⟨_, b2, rfl⟩⟩

theorem unfold_chain {n : Nat} :
    ∀ k, k ≤ n → ∀ f, pLine k < f → unfoldD f (doubling n) (pLine k) = some (chainTree k)
  | 0, _, f, hf => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [pLine] at hf; omega⟩
      have l1 := lookup_doubling (n := n) (m := 1) (by omega) (by omega)
      simp [pLine, unfoldD, l1, line_1, mkNode, (doubling_discharged n).1, chainTree]
  | k + 1, hk, f, hf => by
      have pl : pLine (k + 1) = 2 * k + 4 := by simp [pLine]; omega
      rw [pl] at hf ⊢
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      have ih := unfold_chain (n := n) k (by omega) f'
        (by have := (pLine_line (n := n) (k := k) (by omega)).2.2.2; omega)
      have la := lookup_doubling (n := n) (m := 2 * k + 3) (by omega) (by omega)
      have lb := lookup_doubling (n := n) (m := 2 * k + 4) (by omega) (by omega)
      rw [line_and (by omega)] at la
      rw [line_elim (by omega)] at lb
      simp [unfoldD, la, lb, mkNode, ih, chainTree]

theorem doubling_unfolds (n : Nat) : toDerivation (doubling n) = .inr (doublingTree n) := by
  have ne : doubling n ≠ [] := by simp [doubling]
  have hd : doubling n = (List.range' 1 (2 * n + 4)).map (doublingLine n) ++
      [doublingLine n (2 * n + 5)] := by
    show (List.range' 1 ((2 * n + 4) + 1)).map (doublingLine n) = _
    rw [List.range'_concat, List.map_append, List.map_cons, List.map_nil,
      show 1 + 1 * (2 * n + 4) = 2 * n + 5 by omega]
  have root : rootLine (doubling n) = 2 * n + 5 := by
    rw [rootLine, hd, List.getLast?_concat]; simp
  have q : ∀ f, 2 < f → unfoldD f (doubling n) 2 = some (.assume Qf 2) := by
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have l := lookup_doubling (n := n) (m := 2) (by omega) (by omega)
    simp [unfoldD, l, line_2, mkNode, (doubling_discharged n).2]
  have pq : ∀ f, 2 * n + 3 < f → unfoldD f (doubling n) (2 * n + 3) =
      some (.andIntro (.conj Pf Qf) (chainTree n) (.assume Qf 2)) := by
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have l := lookup_doubling (n := n) (m := 2 * n + 3) (by omega) (by omega)
    have c := unfold_chain n (Nat.le_refl n) f'
      (by have := (pLine_line (n := n) (k := n) (Nat.le_refl n)).2.2.2; omega)
    simp [unfoldD, l, line_conj, mkNode, c, q f' (by omega)]
  have cp1 : ∀ f, 2 * n + 4 < f → unfoldD f (doubling n) (2 * n + 4) =
      some (.cp (.impl Pf (.conj Pf Qf)) 1 Pf
        (.andIntro (.conj Pf Qf) (chainTree n) (.assume Qf 2))) := by
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have l := lookup_doubling (n := n) (m := 2 * n + 4) (by omega) (by omega)
    have l1 := lookup_doubling (n := n) (m := 1) (by omega) (by omega)
    simp [unfoldD, l, line_cp1, mkNode, fmAt, l1, line_1, pq f' (by omega)]
  have cp2 : ∀ f, 2 * n + 5 < f → unfoldD f (doubling n) (2 * n + 5) = some (doublingTree n) := by
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have l := lookup_doubling (n := n) (m := 2 * n + 5) (by omega) (by omega)
    have l2 := lookup_doubling (n := n) (m := 2) (by omega) (by omega)
    simp [unfoldD, l, line_cp2, mkNode, fmAt, l2, line_2, cp1 f' (by omega), doublingTree]
  unfold toDerivation
  rw [ite_eq_right (by simp [ne, doubling_correct n]), root, cp2 _ (by omega)]

/-! ### The emitted proof -/

theorem openAsms_chainTree : ∀ k, ∀ x ∈ Deriv.openAsms (chainTree k), x.1 = 1
  | 0 => by simp [chainTree, Deriv.openAsms]
  | k + 1 => by
      intro x hx
      simp only [chainTree, Deriv.openAsms, List.mem_append, or_self] at hx
      exact openAsms_chainTree k x hx

theorem openAsms_doublingTree (n : Nat) : Deriv.openAsms (doublingTree n) = [] := by
  have h := openAsms_chainTree n
  simp only [doublingTree, Deriv.openAsms, dropLabel, List.filter_append, List.filter_filter]
  rw [List.filter_eq_nil_iff.2 (fun x hx => by simp [h x hx])]
  simp

theorem emit_chainTree (base : Nat) (G : Env) (p : List Nat) :
    ∀ k nx cnt, (emit base G nx cnt (chainTree k)).2.2.1 + 2 = nx + 2 ^ (k + 1) ∧
      (emit base G nx cnt (chainTree k)).2.2.2 = cnt ∧
      (flatItems (emit base G nx cnt (chainTree k)).1 p).length + 2 = 2 ^ (k + 1)
  | 0, nx, cnt => by simp [chainTree, emit, flatItems]
  | k + 1, nx, cnt => by
      have h1 := emit_chainTree base G p k nx cnt
      generalize e1 : emit base G nx cnt (chainTree k) = r1 at h1
      obtain ⟨i1, c1, n1, k1⟩ := r1
      have h2 := emit_chainTree base G p k n1 k1
      generalize e2 : emit base G n1 k1 (chainTree k) = r2 at h2
      obtain ⟨i2, c2, n2, k2⟩ := r2
      simp only at h1 h2
      simp only [chainTree, emit, e1, e2, flatItems_append, List.length_append, flatItems,
        flatItem, List.length_cons, List.length_nil]
      rw [Nat.pow_succ]
      exact ⟨by omega, by omega, by omega⟩

theorem emit_doublingTree (base : Nat) (G : Env) (nx cnt n : Nat) :
    (flatten (emit base G nx cnt (doublingTree n)).1).length = 2 ^ (n + 1) + 3 := by
  have h := emit_chainTree base ((1, nx + 1, Pf) :: (2, nx, Qf) :: G) [nx, nx + 1] n
    (nx + 1 + 1) cnt
  generalize e : emit base ((1, nx + 1, Pf) :: (2, nx, Qf) :: G) (nx + 1 + 1) cnt (chainTree n)
    = r at h
  obtain ⟨ic, cc, nc, kc⟩ := r
  simp only at h
  simp only [doublingTree, emit, e, closeSub, endsAt, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, beq_self_eq_true, ite_true, flatten, flatItems, flatItem,
    List.length_append, List.length_cons, List.length_nil, List.nil_append, List.cons_append]
  simp [List.getLast?_cons_cons, flatItems_append, flatItems, flatItem]
  omega

theorem derivationToFitch_emit (d : Deriv) :
    derivationToFitch d = premLines (premEnv d) ++
      (emit (maxlen (Deriv.namesD d) + 1) (premEnv d) ((premEnv d).length + 1) 0 d).1 := rfl

theorem doubling_fitch_length (n : Nat) :
    (flatten (derivationToFitch (doublingTree n))).length = 2 ^ (n + 1) + 3 := by
  have pe : premEnv (doublingTree n) = [] := by
    simp [premEnv, openAsms_doublingTree, remdupsI, sortKey]
  rw [derivationToFitch_emit, pe]
  simpa [premLines] using emit_doublingTree (maxlen (Deriv.namesD (doublingTree n)) + 1) [] 1 0 n

/-! ## The cost of unfolding is attained -/

/-- The Lemmon proof has `2n + 5` lines, and the checked translation returns a correct
Fitch proof with `2 ^ (n + 1) + 3`.  The direct translation cannot be used, because the
two discharges cross as in Example 11. -/
theorem doubling_translation_size (n : Nat) :
    lemmonCorrect (doubling n) ∧ (doubling n).length = 2 * n + 5 ∧
      ∃ F, lemmonToFitchChecked (doubling n) = .inr (.viaTree, F) ∧ fitchCorrect F ∧
        (flatten F).length = 2 ^ (n + 1) + 3 := by
  have ne : doubling n ≠ [] := by simp [doubling]
  have route : lemmonToFitchChecked (doubling n) = .inr (.viaTree, derivationToFitch (doublingTree n)) := by
    have vt : viaTree (doubling n) = .inr (.viaTree, derivationToFitch (doublingTree n)) := by
      simp [viaTree, doubling_unfolds]
    unfold lemmonToFitchChecked
    split
    · rename_i F hF
      have nc : ¬ fitchCorrect F := by
        intro fc
        exact crossing_no_image (l1 := doublingLine n (2 * n + 4)) (l2 := doublingLine n (2 * n + 5))
          (a := 1) (c := 2 * n + 3) (b := 2) (d := 2 * n + 4)
          fc.1 (positionalImage_fitchImage (direct_positionalImage hF))
          (doubling_mem (by omega) (by omega)) (by rw [line_cp1]; simp)
          (by rw [line_cp1]; simp [Just.dischargePairs])
          (doubling_mem (by omega) (by omega)) (by rw [line_cp2]; simp)
          (by rw [line_cp2]; simp [Just.dischargePairs]) (by omega) (by omega) (by omega)
      rw [ite_eq_right nc, vt]
    · exact vt
  obtain ⟨r, F, h, ok, -⟩ := translation_total (doubling_correct n) ne
  rw [route] at h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨doubling_correct n, by simp [doubling], _, route, ok, doubling_fitch_length n⟩

end LF
