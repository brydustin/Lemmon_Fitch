/-
Port of LF_Positional.thy: soundness of the positional translation.  When
`lemmonToFitchDirect` returns an image, the image is a well-formed Fitch
proof; built one conjunct of `fitchWF` at a time.
-/
import LemmonFitch.Theorem10

namespace LF

/-! ## The image has no stray assumption lines -/

theorem toFitch_ne_assume (j : Just) : j.toFitch ≠ .assume := by cases j <;> simp [Just.toFitch]

theorem toFitch_premise {j : Just} (h : j.toFitch = .premise) : j = .assumption := by
  cases j <;> simp_all [Just.toFitch]

theorem noAssumeLinesItems_append (xs ys : List FItem) :
    noAssumeLinesItems (xs ++ ys) = (noAssumeLinesItems xs && noAssumeLinesItems ys) := by
  induction xs with
  | nil => simp [noAssumeLinesItems]
  | cons x xs ih => simp [noAssumeLinesItems, ih, Bool.and_assoc]

theorem buildItems_noAssume (boxes : List (Nat × Nat)) (ls : LemmonProof) :
    noAssumeLinesItems (buildItems boxes ls) = true := by
  induction ls using buildItems.induct boxes with
  | case1 => simp [buildItems, noAssumeLinesItems]
  | case2 l ls h ih =>
      rw [buildItems, h]; simp [noAssumeLinesItems, noAssumeLinesItem, ih, toFitch_ne_assume]
  | case3 l ls ac h ih1 ih2 =>
      rw [buildItems, h]; simp [noAssumeLinesItems, noAssumeLinesItem, ih1, ih2]

/-! ## The image keeps the source's line numbers, in order -/

theorem buildItems_nums (boxes : List (Nat × Nat)) (ls : LemmonProof) (path : List Nat) :
    (flatItems (buildItems boxes ls) path).map FLine.flNum = ls.map PLine.lineNumber := by
  have := congrArg (List.map Prod.fst) (buildItems_positional boxes ls path)
  simpa [List.map_map, Function.comp_def] using this

theorem buildItems_fms (boxes : List (Nat × Nat)) (ls : LemmonProof) (path : List Nat) :
    (flatItems (buildItems boxes ls) path).map FLine.flFm = ls.map PLine.formula := by
  have := congrArg (List.map Prod.snd) (buildItems_positional boxes ls path)
  simpa [List.map_map, Function.comp_def] using this

theorem lemmonToFitchDirect_sorted {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : ((flatten F).map FLine.flNum).Pairwise (· < ·) := by
  obtain ⟨hc, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  rw [flatten, buildItems_nums]; exact hc.1

theorem lemmonToFitchDirect_noAssume {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : noAssumeLinesItems F = true := by
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  exact buildItems_noAssume _ _

/-! ## The scope invariant -/

theorem mem_buildItems_cons_none {boxes : List (Nat × Nat)} {l : PLine} {ls : LemmonProof}
    {path : List Nat} {fl : FLine} (h : boxes.find? (fun ac => ac.1 == l.lineNumber) = none)
    (hfl : fl ∈ flatItems (buildItems boxes (l :: ls)) path) :
    fl = ⟨l.lineNumber, l.formula, l.justification.toFitch, path⟩ ∨
      fl ∈ flatItems (buildItems boxes ls) path := by
  rw [buildItems, h] at hfl; simpa [flatItems, flatItem] using hfl

theorem mem_buildItems_cons_some {boxes : List (Nat × Nat)} {l : PLine} {ls : LemmonProof}
    {path : List Nat} {fl : FLine} {ac : Nat × Nat}
    (h : boxes.find? (fun ac => ac.1 == l.lineNumber) = some ac)
    (hfl : fl ∈ flatItems (buildItems boxes (l :: ls)) path) :
    fl = ⟨l.lineNumber, l.formula, .assume, path ++ [l.lineNumber]⟩ ∨
      fl ∈ flatItems (buildItems boxes (ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2))))
        (path ++ [l.lineNumber]) ∨
      fl ∈ flatItems (buildItems boxes (ls.dropWhile (fun l' => decide (l'.lineNumber ≤ ac.2)))) path := by
  rw [buildItems, h] at hfl
  simp only [flatItems, flatItem, List.cons_append, List.mem_cons, List.mem_append] at hfl
  exact hfl

/-- Every emitted line is at the traversal path or deeper. -/
theorem buildItems_path_prefix (boxes : List (Nat × Nat)) (ls : LemmonProof) :
    ∀ (path : List Nat) (fl : FLine), fl ∈ flatItems (buildItems boxes ls) path →
      path <+: fl.flScope := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path fl h; simp [buildItems, flatItems] at h
  | case2 l ls h ih =>
      intro path fl hfl
      rcases mem_buildItems_cons_none h hfl with rfl | hfl
      · exact List.prefix_refl _
      · exact ih path fl hfl
  | case3 l ls ac h ih1 ih2 =>
      intro path fl hfl
      rcases mem_buildItems_cons_some h hfl with rfl | hfl | hfl
      · exact List.prefix_append _ _
      · exact (List.prefix_append _ _).trans (ih1 _ fl hfl)
      · exact ih2 path fl hfl

theorem find?_some_mem {α : Type _} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem find?_none_mem {α : Type _} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = none) (hx : x ∈ xs) : p x = false := by
  have := List.find?_eq_none.1 h x hx; simpa using this

theorem mem_of_mem_takeWhile' {α : Type _} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : x ∈ l := (List.takeWhile_sublist p).subset h

theorem mem_of_mem_dropWhile' {α : Type _} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.dropWhile p) : x ∈ l := (List.dropWhile_sublist p).subset h

theorem prop_of_mem_takeWhile {α : Type _} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
      simp only [List.takeWhile_cons] at h
      split at h
      · rename_i hy
        rcases List.mem_cons.1 h with rfl | h
        · exact hy
        · exact prop_of_mem_takeWhile h
      · simp at h

theorem buildItems_num_mem {boxes : List (Nat × Nat)} {ls : LemmonProof} {path : List Nat}
    {fl : FLine} (h : fl ∈ flatItems (buildItems boxes ls) path) :
    fl.flNum ∈ ls.map PLine.lineNumber := by
  rw [← buildItems_nums boxes ls path]; exact List.mem_map_of_mem h

theorem pairwise_map_takeWhile {α : Type _} {R : Nat → Nat → Prop} {f : α → Nat} {p : α → Bool}
    {xs : List α} (h : (xs.map f).Pairwise R) : ((xs.takeWhile p).map f).Pairwise R := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := xs), List.map_append,
    List.pairwise_append] at h
  exact h.1

theorem pairwise_map_dropWhile {α : Type _} {R : Nat → Nat → Prop} {f : α → Nat} {p : α → Bool}
    {xs : List α} (h : (xs.map f).Pairwise R) : ((xs.dropWhile p).map f).Pairwise R := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := xs), List.map_append,
    List.pairwise_append] at h
  exact h.2.1

/-- Every scope entry is the path or the head of a box covering the line. -/
theorem buildItems_scope_sub (boxes : List (Nat × Nat)) (ls : LemmonProof)
    (hb : ∀ ac ∈ boxes, ac.1 ≤ ac.2) :
    ∀ (path : List Nat) (fl : FLine), (ls.map PLine.lineNumber).Pairwise (· < ·) →
      fl ∈ flatItems (buildItems boxes ls) path →
      ∀ x ∈ fl.flScope, x ∈ path ∨ ∃ c, (x, c) ∈ boxes ∧ x ≤ fl.flNum ∧ fl.flNum ≤ c := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path fl _ h; simp [buildItems, flatItems] at h
  | case2 l ls h ih =>
      intro path fl srt hfl x hx
      have srt' : (ls.map PLine.lineNumber).Pairwise (· < ·) := (List.pairwise_cons.1 srt).2
      rcases mem_buildItems_cons_none h hfl with rfl | hfl
      · exact Or.inl hx
      · exact ih path fl srt' hfl x hx
  | case3 l ls ac h ih1 ih2 =>
      intro path fl srt hfl x hx
      obtain ⟨acm, acf⟩ := find?_some_mem h
      simp only [beq_iff_eq] at acf
      have ale : l.lineNumber ≤ ac.2 := acf ▸ hb ac acm
      have acpair : (l.lineNumber, ac.2) ∈ boxes := by rw [← acf]; exact acm
      have srt0 := List.pairwise_cons.1 (by simpa using srt :
        (l.lineNumber :: ls.map PLine.lineNumber).Pairwise (· < ·))
      rcases mem_buildItems_cons_some h hfl with rfl | hfl | hfl
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr ⟨ac.2, acpair, Nat.le_refl _, ale⟩
      · have nm := buildItems_num_mem hfl
        obtain ⟨l', hl', hn⟩ := List.mem_map.1 nm
        have hl'ls : l' ∈ ls := mem_of_mem_takeWhile' hl'
        have upper : fl.flNum ≤ ac.2 := by
          have := prop_of_mem_takeWhile hl'; simp at this; omega
        have lower : l.lineNumber ≤ fl.flNum := by
          have := srt0.1 _ (List.mem_map_of_mem hl'ls); omega
        rcases ih1 _ fl (pairwise_map_takeWhile srt0.2) hfl x hx with hx | hx
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Or.inl hx
          · exact Or.inr ⟨ac.2, acpair, lower, upper⟩
        · exact Or.inr hx
      · exact ih2 path fl (pairwise_map_dropWhile srt0.2) hfl x hx

/-- A premise line of the image is an undischarged assumption of the source. -/
theorem buildItems_premise (boxes : List (Nat × Nat)) (ls : LemmonProof) :
    ∀ (path : List Nat) (fl : FLine), fl ∈ flatItems (buildItems boxes ls) path →
      fl.flRule = .premise →
      ∃ l ∈ ls, l.lineNumber = fl.flNum ∧ l.justification = .assumption ∧
        ∀ ac ∈ boxes, ac.1 ≠ l.lineNumber := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path fl h; simp [buildItems, flatItems] at h
  | case2 l ls h ih =>
      intro path fl hfl hr
      rcases mem_buildItems_cons_none h hfl with rfl | hfl
      · refine ⟨l, by simp, rfl, toFitch_premise hr, fun ac hac e => ?_⟩
        have := find?_none_mem h hac; simp [e] at this
      · obtain ⟨l', h1, h2⟩ := ih path fl hfl hr; exact ⟨l', by simp [h1], h2⟩
  | case3 l ls ac h ih1 ih2 =>
      intro path fl hfl hr
      rcases mem_buildItems_cons_some h hfl with rfl | hfl | hfl
      · simp at hr
      · obtain ⟨l', h1, h2⟩ := ih1 _ fl hfl hr
        exact ⟨l', List.mem_cons_of_mem _ (mem_of_mem_takeWhile' h1), h2⟩
      · obtain ⟨l', h1, h2⟩ := ih2 _ fl hfl hr
        exact ⟨l', List.mem_cons_of_mem _ (mem_of_mem_dropWhile' h1), h2⟩

/-! ## Which rule each emitted line carries -/

def opensBox (boxes : List (Nat × Nat)) (l : PLine) : Bool := boxes.any (fun ac => ac.1 == l.lineNumber)

def emittedRule (boxes : List (Nat × Nat)) (l : PLine) : FRule :=
  if opensBox boxes l then .assume else l.justification.toFitch

theorem buildItems_rules (boxes : List (Nat × Nat)) (ls : LemmonProof) :
    ∀ path : List Nat, (flatItems (buildItems boxes ls) path).map FLine.flRule =
      ls.map (emittedRule boxes) := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path; simp [buildItems, flatItems]
  | case2 l ls h ih =>
      intro path
      have nb : opensBox boxes l = false := by
        simp only [opensBox, List.any_eq_false]
        intro ac hac; have := find?_none_mem h hac; simp only [beq_iff_eq] at this ⊢; simpa using this
      rw [buildItems, h]; simp [flatItems, flatItem, ih, emittedRule, nb]
  | case3 l ls ac h ih1 ih2 =>
      intro path
      have ob : opensBox boxes l = true := by
        obtain ⟨m, e⟩ := find?_some_mem h
        simp only [opensBox, List.any_eq_true]; exact ⟨ac, m, e⟩
      rw [buildItems, h]
      simp only [flatItems, flatItem, List.cons_append, List.map_cons, List.map_append, ih1, ih2]
      rw [← List.map_append, List.takeWhile_append_dropWhile]
      simp [emittedRule, ob]

/-! ## Premises of the image come first -/

theorem opensBox_dischargedAssumps (P : LemmonProof) (l : PLine) :
    opensBox (boxesOf P) l = (dischargedAssumps P).contains l.lineNumber := by
  rw [Bool.eq_iff_iff, opensBox, List.any_eq_true, List.contains_iff_mem, dischargedAssumps,
    List.mem_map]
  simp only [beq_iff_eq]

theorem emittedRule_premise_iff (P : LemmonProof) (l : PLine) :
    (emittedRule (boxesOf P) l == .premise) = isPremiseLine P l := by
  simp only [emittedRule, isPremiseLine, opensBox_dischargedAssumps]
  cases hc : (dischargedAssumps P).contains l.lineNumber <;>
    cases hj : l.justification <;> simp [Just.toFitch] <;> rfl

theorem dropWhile_map {α β : Type _} (f : α → β) (p : β → Bool) :
    ∀ xs : List α, (xs.map f).dropWhile p = (xs.dropWhile (p ∘ f)).map f
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.dropWhile_cons, Function.comp]
      split <;> simp [dropWhile_map f p xs]

theorem premiseOrderError_none {P : LemmonProof} (h : premiseOrderError P = none) :
    ∀ l ∈ P.dropWhile (isPremiseLine P), isPremiseLine P l = false := by
  intro l hl
  unfold premiseOrderError at h
  simp only at h
  cases hf : (P.dropWhile (isPremiseLine P)).filter (isPremiseLine P) with
  | nil =>
      have : l ∉ (P.dropWhile (isPremiseLine P)).filter (isPremiseLine P) := by rw [hf]; simp
      simpa [List.mem_filter, hl] using this
  | cons l' _ =>
      cases hr : P.dropWhile (isPremiseLine P) with
      | nil => rw [hr] at hl; simp at hl
      | cons e _ => rw [hf] at h; simp [hr] at h

theorem lemmonToFitchDirect_premisesFirst {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : premisesFirst F = true := by
  obtain ⟨-, -, -, -, -, -, -, po, rfl⟩ := lemmonToFitchDirect_inr h
  have R : (flatten (buildItems (boxesOf P) P)).map FLine.flRule = P.map (emittedRule (boxesOf P)) :=
    buildItems_rules _ _ _
  unfold premisesFirst
  rw [List.all_eq_true]
  intro fl hfl
  have hm : fl.flRule ∈ ((flatten (buildItems (boxesOf P) P)).dropWhile
      (fun fl => fl.flRule == .premise)).map FLine.flRule := List.mem_map_of_mem hfl
  have hp : (fun fl : FLine => fl.flRule == FRule.premise) = ((· == FRule.premise) ∘ FLine.flRule) := rfl
  rw [hp, ← dropWhile_map FLine.flRule (· == .premise), R, dropWhile_map] at hm
  obtain ⟨l, hl, e⟩ := List.mem_map.1 hm
  have hl' : l ∈ P.dropWhile (isPremiseLine P) := by
    have : ((· == FRule.premise) ∘ emittedRule (boxesOf P)) = isPremiseLine P := by
      funext l; exact emittedRule_premise_iff P l
    rwa [this] at hl
  have := premiseOrderError_none po l hl'
  rw [← emittedRule_premise_iff, e] at this
  simp only [bne, this, Bool.not_false]

/-! ## Premises of the image stand at the outermost level -/

theorem mem_boxPath {P : LemmonProof} {n x : Nat} :
    x ∈ boxPath P n ↔ ∃ c, (x, c) ∈ boxesOf P ∧ x ≤ n ∧ n ≤ c := by
  have hs : ∀ (y : Nat) (l : List Nat), y ∈ isort.sinsertDup y l := by
    intro y l; induction l with
    | nil => simp [isort.sinsertDup]
    | cons z zs ih => simp only [isort.sinsertDup]; split <;> simp [ih]
  have hm : ∀ (y z : Nat) (l : List Nat), z ∈ isort.sinsertDup y l ↔ z = y ∨ z ∈ l := by
    intro y z l; induction l with
    | nil => simp [isort.sinsertDup]
    | cons w ws ih => simp only [isort.sinsertDup]; split <;> simp only [List.mem_cons, ih] <;> grind
  have hi : ∀ (l : List Nat) z, z ∈ isort l ↔ z ∈ l := by
    intro l z; induction l with
    | nil => simp [isort]
    | cons w ws ih => simp [isort, hm, ih]
  simp only [boxPath, hi, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨hm, h1, h2⟩, rfl⟩; exact ⟨c, hm, h1, h2⟩
  · rintro ⟨c, hm, h1, h2⟩; exact ⟨(x, c), ⟨hm, h1, h2⟩, rfl⟩

theorem premiseError_none {P : LemmonProof} {l : PLine} (h : premiseError P = none) (hl : l ∈ P)
    (hj : l.justification = .assumption) (hd : (dischargedAssumps P).contains l.lineNumber = false) :
    boxPath P l.lineNumber = [] := by
  unfold premiseError at h
  split at h
  · rename_i heq
    have : l ∉ P.filter (fun l => l.justification == .assumption &&
        !(dischargedAssumps P).contains l.lineNumber && !(boxPath P l.lineNumber).isEmpty) := by
      rw [heq]; simp
    have hd' : l.lineNumber ∉ dischargedAssumps P := by
      intro hm; rw [← List.contains_iff_mem] at hm; rw [hm] at hd; cases hd
    simpa [List.mem_filter, hl, hj, hd'] using this
  · simp at h

theorem lemmonToFitchDirect_premise_scope {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) :
    (flatten F).all (fun fl => fl.flRule != .premise || fl.flScope.isEmpty) = true := by
  obtain ⟨corr, bo, -, -, pe, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  rw [List.all_eq_true]
  intro fl m
  by_cases r : fl.flRule = .premise
  · simp only [r, bne_self_eq_false, Bool.false_or, List.isEmpty_iff]
    obtain ⟨l, hl, hn, hj, nb⟩ := buildItems_premise _ _ _ fl m r
    have hd : (dischargedAssumps P).contains l.lineNumber = false := by
      simp only [dischargedAssumps, List.contains_eq_any_beq, List.any_eq_false, List.mem_map,
        beq_iff_eq]
      rintro x ⟨ac, hac, rfl⟩ e; exact nb ac hac e.symm
    have bp := premiseError_none pe hl hj hd
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    rcases buildItems_scope_sub _ _ (fun ac hac => boxOrderError_none bo hac) [] fl corr.1 m x hx
      with hx | ⟨c, hc, h1, h2⟩
    · simp at hx
    · have : x ∈ boxPath P l.lineNumber := mem_boxPath.2 ⟨c, hc, by omega, by omega⟩
      rw [bp] at this; simp at this
  · simp [r]

/-! ## What the subproof-scope and nesting checks buy -/

theorem subScopeError_none {P : LemmonProof} {l : PLine} {ac : Nat × Nat}
    (h : subScopeError P = none) (hl : l ∈ P) (hac : ac ∈ l.justification.dischargePairs) :
    boxPath P l.lineNumber = subLevel P ac := by
  unfold subScopeError at h
  split at h
  · rename_i heq
    apply Classical.byContradiction; intro hne
    have : (l.lineNumber, ac.2, ac.1) ∈ badSubCitations P := by
      simp only [badSubCitations, List.mem_flatten, List.mem_map]
      refine ⟨_, ⟨l, hl, rfl⟩, List.mem_map.2 ⟨ac, List.mem_filter.2 ⟨hac, by simpa using hne⟩, rfl⟩⟩
    rw [heq] at this; simp at this
  · simp at h

theorem nestingError_none {P : LemmonProof} {ac b : Nat × Nat} (h : nestingError P = none)
    (hac : ac ∈ boxesOf P) (hb : b ∈ boxesOf P) : overlapping ac b = false := by
  unfold nestingError at h
  split at h
  · rename_i heq
    have hm : ac ∉ (boxesOf P).filter (fun ac => (boxesOf P).any (overlapping ac)) := by
      rw [heq]; simp
    simp only [List.mem_filter, hac, true_and, List.any_eq_true, not_exists, not_and] at hm
    simpa using hm b hb
  · simp at h

theorem box_inside_closes_inside {P : LemmonProof} {a c a' c' : Nat} (h : nestingError P = none)
    (b1 : (a, c) ∈ boxesOf P) (b2 : (a', c') ∈ boxesOf P) (lt : a < a') (le : a' ≤ c) : c' ≤ c := by
  have := nestingError_none h b1 b2
  simp only [overlapping, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
  omega

/-! ## The last item a block emits -/

theorem buildItems_ne_nil {boxes : List (Nat × Nat)} {ls : LemmonProof} (h : ls ≠ []) :
    buildItems boxes ls ≠ [] := by
  match ls, h with
  | l :: ls, _ => rw [buildItems]; split <;> simp

theorem getLast?_dropWhile {α : Type _} {p : α → Bool} {xs : List α} (h : xs.dropWhile p ≠ []) :
    (xs.dropWhile p).getLast? = xs.getLast? := by
  conv => rhs; rw [← List.takeWhile_append_dropWhile (p := p) (l := xs)]
  rw [List.getLast?_append]
  cases hd : (xs.dropWhile p).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hd) h
  | some v => simp

theorem mem_dropWhile_gt {ls : LemmonProof} {x : PLine} {c : Nat} (hx : x ∈ ls)
    (hc : ¬ x.lineNumber ≤ c) : x ∈ ls.dropWhile (fun l' => decide (l'.lineNumber ≤ c)) := by
  induction ls with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.dropWhile_cons]
      split
      · rcases List.mem_cons.1 hx with rfl | hx
        · rename_i hy; simp at hy; omega
        · exact ih hx
      · exact hx

theorem getLast?_cons_ne_nil {α : Type _} {x : α} {xs : List α} (h : xs ≠ []) :
    (x :: xs).getLast? = xs.getLast? := by
  match xs, h with
  | y :: ys, _ => simp [List.getLast?_cons_cons]

/-- Every box opened in the block closes before the block's last line. -/
def boxesClosedIn (boxes : List (Nat × Nat)) (ls : LemmonProof) : Prop :=
  ∀ z, ls.getLast? = some z → ∀ l ∈ ls, ∀ ac ∈ boxes, ac.1 = l.lineNumber → ac.2 < z.lineNumber

theorem buildItems_last (boxes : List (Nat × Nat)) (ls : LemmonProof)
    (hb : ∀ ac ∈ boxes, ac.1 ≤ ac.2) :
    ls ≠ [] → boxesClosedIn boxes ls →
      ∃ n f r, (buildItems boxes ls).getLast? = some (.line n f r) := by
  induction ls using buildItems.induct boxes with
  | case1 => intro h; exact absurd rfl h
  | case2 l ls h ih =>
      intro _ cl
      rw [buildItems, h]
      by_cases e : ls = []
      · subst e; exact ⟨l.lineNumber, l.formula, l.justification.toFitch, by simp [buildItems]⟩
      · have cl' : boxesClosedIn boxes ls := by
          intro z hz l' hl' ac hac hf
          have hz' : (l :: ls).getLast? = some z := by
            rw [getLast?_cons_ne_nil e, hz]
          exact cl z hz' l' (List.mem_cons_of_mem _ hl') ac hac hf
        obtain ⟨n, f, r, hr⟩ := ih e cl'
        refine ⟨n, f, r, ?_⟩
        rw [getLast?_cons_ne_nil (buildItems_ne_nil e), hr]
  | case3 l ls ac h ih1 ih2 =>
      intro _ cl
      obtain ⟨acm, acf⟩ := find?_some_mem h
      simp only [beq_iff_eq] at acf
      have ord : l.lineNumber ≤ ac.2 := acf ▸ hb ac acm
      obtain ⟨z, hz⟩ : ∃ z, (l :: ls).getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have lt := cl z hz l (by simp) ac acm acf
      have nonnil : ls ≠ [] := by
        intro e; subst e; simp at hz; subst hz; omega
      have hz' : ls.getLast? = some z := by rw [← getLast?_cons_ne_nil nonnil]; exact hz
      have hzls : z ∈ ls := List.mem_of_getLast? hz'
      have dwne : ls.dropWhile (fun l' => decide (l'.lineNumber ≤ ac.2)) ≠ [] := by
        intro e
        have := mem_dropWhile_gt hzls (c := ac.2) (by omega)
        rw [e] at this; simp at this
      have cl' : boxesClosedIn boxes (ls.dropWhile (fun l' => decide (l'.lineNumber ≤ ac.2))) := by
        intro z' hz'' l' hl' b hb' hf
        rw [getLast?_dropWhile dwne, hz'] at hz''; cases hz''
        exact cl z hz l' (List.mem_cons_of_mem _ (mem_of_mem_dropWhile' hl')) b hb' hf
      obtain ⟨n, f, r, hr⟩ := ih2 dwne cl'
      refine ⟨n, f, r, ?_⟩
      rw [buildItems, h, getLast?_cons_ne_nil (buildItems_ne_nil dwne), hr]

/-! ## Correct proofs cite downwards (from LF_Unfold) -/

def citesDown (P : LemmonProof) : Prop :=
  ∀ l ∈ P, ∀ m ∈ l.justification.citedLines, m < l.lineNumber ∧ (lookupLine P m).isSome

theorem lookupLine_append_of_some {E F : LemmonProof} {m : Nat} {l : PLine}
    (h : lookupLine E m = some l) : lookupLine (E ++ F) m = some l := by
  induction E with
  | nil => simp [lookupLine] at h
  | cons x xs ih =>
      simp only [lookupLine, List.cons_append] at h ⊢
      split at h
      · rename_i hx; simp [hx, h]
      · rename_i hx; simp [hx, ih h]

theorem checkFrom_citesDown {A : AsmSrc} :
    ∀ {E P : LemmonProof}, ((E ++ P).map PLine.lineNumber).Pairwise (· < ·) →
      checkFromGen A E P = true →
      ∀ l ∈ P, ∀ m ∈ l.justification.citedLines, m < l.lineNumber ∧ (lookupLine (E ++ P) m).isSome
  | _, [], _, _ => by simp
  | E, l :: ls, srt, h => by
      simp only [checkFromGen, Bool.and_eq_true] at h
      obtain ⟨lo, rest⟩ := h
      have srt' : (((E ++ [l]) ++ ls).map PLine.lineNumber).Pairwise (· < ·) := by simpa using srt
      intro l' hl' m hm
      rcases List.mem_cons.1 hl' with rfl | hl'
      · simp only [lineOKGen, Bool.and_eq_true, List.all_eq_true] at lo
        have hs := lo.1.2 m hm
        obtain ⟨l'', hl''⟩ := Option.isSome_iff_exists.1 hs
        obtain ⟨e1, e2⟩ := lookupLine_some hl''
        refine ⟨?_, by rw [lookupLine_append_of_some hl'']; rfl⟩
        rw [List.map_append, List.pairwise_append] at srt
        have := srt.2.2 _ (List.mem_map_of_mem e2) l'.lineNumber (by simp)
        omega
      · have := checkFrom_citesDown srt' rest l' hl' m hm
        simpa using this

theorem lemmonCorrect_citesDown {P : LemmonProof} (h : lemmonCorrect P) : citesDown P := by
  have := checkFrom_citesDown (E := []) (by simpa using h.1) h.2
  simpa [citesDown] using this

/-! ## Where a box comes from, and when it closes -/

theorem boxesOf_source {P : LemmonProof} {ac : Nat × Nat} (h : ac ∈ boxesOf P) :
    ∃ l ∈ P, ac ∈ l.justification.dischargePairs := by
  simp only [boxesOf, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨l, hl, rfl⟩, hac⟩ := h
  exact ⟨l, hl, hac⟩

theorem dischargePairs_cited {j : Just} {ac : Nat × Nat} (h : ac ∈ j.dischargePairs) :
    ac.1 ∈ j.citedLines ∧ ac.2 ∈ j.citedLines := by
  cases j <;> simp_all [Just.dischargePairs, Just.citedLines] <;> grind

theorem dischargePairs_earlier {P : LemmonProof} {l : PLine} {ac : Nat × Nat} (corr : lemmonCorrect P)
    (hl : l ∈ P) (hac : ac ∈ l.justification.dischargePairs) :
    ac.1 < l.lineNumber ∧ ac.2 < l.lineNumber :=
  ⟨(lemmonCorrect_citesDown corr l hl _ (dischargePairs_cited hac).1).1,
   (lemmonCorrect_citesDown corr l hl _ (dischargePairs_cited hac).2).1⟩

theorem boxesOf_lines {P : LemmonProof} {ac : Nat × Nat} (corr : lemmonCorrect P) (h : ac ∈ boxesOf P) :
    (∃ l ∈ P, l.lineNumber = ac.1) ∧ (∃ l ∈ P, l.lineNumber = ac.2) := by
  obtain ⟨l0, hl0, hac⟩ := boxesOf_source h
  have cd := lemmonCorrect_citesDown corr l0 hl0
  have g : ∀ m, m ∈ l0.justification.citedLines → ∃ l ∈ P, l.lineNumber = m := by
    intro m hm
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (cd m hm).2
    exact ⟨l, (lookupLine_some hl).2, (lookupLine_some hl).1⟩
  exact ⟨g _ (dischargePairs_cited hac).1, g _ (dischargePairs_cited hac).2⟩

/-! ## No two boxes close together -/

theorem boxes_close_apart {P : LemmonProof} {a c a' : Nat} (corr : lemmonCorrect P)
    (bh : boxHeadError P = none) (se : subScopeError P = none)
    (b1 : (a, c) ∈ boxesOf P) (b2 : (a', c) ∈ boxesOf P) (lt : a < a') (le : a' ≤ c) : False := by
  obtain ⟨l, hl, hd⟩ := boxesOf_source b2
  have cn := (dischargePairs_earlier corr hl hd).2
  have lev := subScopeError_none se hl hd
  have h1 : a ∈ boxPath P a' := mem_boxPath.2 ⟨c, b1, by omega, le⟩
  have h2 : a ∈ boxPath P l.lineNumber := by
    rw [lev]; simp only [subLevel, List.mem_filter]; exact ⟨h1, by simp; omega⟩
  obtain ⟨c'', hc'', -, h3⟩ := mem_boxPath.1 h2
  have := boxHeadError_none bh b1 hc'' rfl
  simp only at this; omega

/-- The boxes of an accepted source are strictly laminar. -/
def boxesStrict (boxes : List (Nat × Nat)) : Prop :=
  (∀ b ∈ boxes, b.1 ≤ b.2) ∧ ∀ b ∈ boxes, ∀ b' ∈ boxes, b.1 < b'.1 → b'.1 ≤ b.2 → b'.2 < b.2

theorem boxesStrict_boxesOf {P : LemmonProof} (corr : lemmonCorrect P)
    (bo : boxOrderError P = none) (bh : boxHeadError P = none) (ne : nestingError P = none)
    (se : subScopeError P = none) : boxesStrict (boxesOf P) := by
  refine ⟨fun b hb => boxOrderError_none bo hb, fun b hb b' hb' lt le => ?_⟩
  have h1 := box_inside_closes_inside ne (a := b.1) (c := b.2) (a' := b'.1) (c' := b'.2) hb hb' lt le
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact h
  · exact (boxes_close_apart corr bh se (a := b.1) (c := b.2) (a' := b'.1) hb (h ▸ hb') lt le).elim

/-- Every box opened in a block also closes at one of its lines. -/
def boxesLandIn (boxes : List (Nat × Nat)) (ls : LemmonProof) : Prop :=
  ∀ l ∈ ls, ∀ b ∈ boxes, b.1 = l.lineNumber → ∃ l' ∈ ls, l'.lineNumber = b.2

theorem boxesLandIn_boxesOf {P : LemmonProof} (corr : lemmonCorrect P) : boxesLandIn (boxesOf P) P :=
  fun _ _ _ hb _ => (boxesOf_lines corr hb).2

theorem mem_takeWhile_le {ls : LemmonProof} {x : PLine} {c : Nat}
    (srt : (ls.map PLine.lineNumber).Pairwise (· < ·)) (hx : x ∈ ls) (hc : x.lineNumber ≤ c) :
    x ∈ ls.takeWhile (fun l' => decide (l'.lineNumber ≤ c)) := by
  induction ls with
  | nil => simp at hx
  | cons y ys ih =>
      have srt' := List.pairwise_cons.1 (by simpa using srt :
        (y.lineNumber :: ys.map PLine.lineNumber).Pairwise (· < ·))
      simp only [List.takeWhile_cons]
      split
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (ih (by simpa using srt'.2) hx)
      · rename_i hy
        rcases List.mem_cons.1 hx with rfl | hx
        · simp at hy; omega
        · have := srt'.1 _ (List.mem_map_of_mem hx); simp at hy; omega

theorem dropWhile_le_gt {ls : LemmonProof} {x : PLine} {c : Nat}
    (srt : (ls.map PLine.lineNumber).Pairwise (· < ·))
    (hx : x ∈ ls.dropWhile (fun l' => decide (l'.lineNumber ≤ c))) : c < x.lineNumber := by
  induction ls with
  | nil => simp at hx
  | cons y ys ih =>
      have srt' := List.pairwise_cons.1 (by simpa using srt :
        (y.lineNumber :: ys.map PLine.lineNumber).Pairwise (· < ·))
      simp only [List.dropWhile_cons] at hx
      split at hx
      · exact ih (by simpa using srt'.2) hx
      · rename_i hy
        simp at hy
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := srt'.1 _ (List.mem_map_of_mem hx); omega

/-! ## The exact scope of an emitted line -/

theorem sorted_cons_lt {l : PLine} {ls : LemmonProof}
    (srt : ((l :: ls).map PLine.lineNumber).Pairwise (· < ·)) :
    (ls.map PLine.lineNumber).Pairwise (· < ·) ∧ ∀ z ∈ ls, l.lineNumber < z.lineNumber := by
  have := List.pairwise_cons.1 (by simpa using srt :
    (l.lineNumber :: ls.map PLine.lineNumber).Pairwise (· < ·))
  exact ⟨this.2, fun z hz => this.1 _ (List.mem_map_of_mem hz)⟩

/-- Every box headed in the block and covering an emitted line puts its head in
that line's scope. -/
theorem buildItems_scope_sup (boxes : List (Nat × Nat)) (ls : LemmonProof)
    (strict : boxesStrict boxes) (heads : ∀ b ∈ boxes, ∀ b' ∈ boxes, b.1 = b'.1 → b.2 = b'.2) :
    ∀ (path : List Nat) (fl : FLine), (ls.map PLine.lineNumber).Pairwise (· < ·) →
      fl ∈ flatItems (buildItems boxes ls) path →
      ∀ a c, (a, c) ∈ boxes → (∃ l ∈ ls, l.lineNumber = a) → a ≤ fl.flNum → fl.flNum ≤ c →
        a ∈ fl.flScope := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path fl _ h; simp [buildItems, flatItems] at h
  | case2 l ls h ih =>
      intro path fl srt hfl a c hb ⟨l', hl', ln⟩ lower upper
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      have no : ∀ b ∈ boxes, b.1 ≠ l.lineNumber := by
        intro b hb e; have := find?_none_mem h hb; simp [e] at this
      rcases mem_buildItems_cons_none h hfl with rfl | hfl
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · exact absurd ln.symm (no _ hb)
        · have := gt _ hl'; simp at lower; omega
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · exact absurd ln.symm (no _ hb)
        · exact ih path fl srt' hfl a c hb ⟨l', hl', ln⟩ lower upper
  | case3 l ls ac h ih1 ih2 =>
      intro path fl srt hfl a c hb ⟨l', hl', ln⟩ lower upper
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      obtain ⟨acm, acf⟩ := find?_some_mem h
      simp only [beq_iff_eq] at acf
      rcases mem_buildItems_cons_some h hfl with rfl | hfl | hfl
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · simp [ln]
        · have := gt _ hl'; simp at lower; omega
      · obtain ⟨z, zm, zn⟩ := List.mem_map.1 (buildItems_num_mem hfl)
        have up : fl.flNum ≤ ac.2 := by have := prop_of_mem_takeWhile zm; simp at this; omega
        have ap : l.lineNumber ∈ fl.flScope :=
          (buildItems_path_prefix _ _ _ fl hfl).subset (by simp)
        rcases List.mem_cons.1 hl' with rfl | hl'
        · rw [← ln]; exact ap
        · exact ih1 _ fl (pairwise_map_takeWhile srt') hfl a c hb
            ⟨l', mem_takeWhile_le srt' hl' (by omega), ln⟩ lower upper
      · obtain ⟨z, zm, zn⟩ := List.mem_map.1 (buildItems_num_mem hfl)
        have after : ac.2 < fl.flNum := by rw [← zn]; exact dropWhile_le_gt srt' zm
        rcases List.mem_cons.1 hl' with rfl | hl'
        · have := heads ac acm (a, c) hb (by simp [acf, ln]); simp at this; omega
        · have notle : ¬ l'.lineNumber ≤ ac.2 := by
            intro le
            have lt : ac.1 < (a, c).1 := by simp [acf, ← ln, gt _ hl']
            have := strict.2 ac acm (a, c) hb lt (by simp [← ln, le])
            simp at this; omega
          exact ih2 path fl (pairwise_map_dropWhile srt') hfl a c hb
            ⟨l', mem_dropWhile_gt hl' notle, ln⟩ lower upper

theorem buildItems_scope_sorted (boxes : List (Nat × Nat)) (ls : LemmonProof) :
    ∀ (path : List Nat) (fl : FLine), (ls.map PLine.lineNumber).Pairwise (· < ·) →
      path.Pairwise (· < ·) → (∀ x ∈ path, ∀ l ∈ ls, x < l.lineNumber) →
      fl ∈ flatItems (buildItems boxes ls) path → fl.flScope.Pairwise (· < ·) := by
  induction ls using buildItems.induct boxes with
  | case1 => intro path fl _ _ _ h; simp [buildItems, flatItems] at h
  | case2 l ls h ih =>
      intro path fl srt ps bef hfl
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      rcases mem_buildItems_cons_none h hfl with rfl | hfl
      · exact ps
      · exact ih path fl srt' ps (fun x hx l' hl' => bef x hx l' (List.mem_cons_of_mem _ hl')) hfl
  | case3 l ls ac h ih1 ih2 =>
      intro path fl srt ps bef hfl
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      have ps' : (path ++ [l.lineNumber]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨ps, by simp, fun x hx y hy => by simp at hy; subst hy; exact bef x hx l (by simp)⟩
      rcases mem_buildItems_cons_some h hfl with rfl | hfl | hfl
      · exact ps'
      · refine ih1 _ fl (pairwise_map_takeWhile srt') ps' ?_ hfl
        intro x hx z hz
        have zls := mem_of_mem_takeWhile' hz
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact bef x hx z (List.mem_cons_of_mem _ zls)
        · exact gt z zls
      · exact ih2 path fl (pairwise_map_dropWhile srt') ps
          (fun x hx z hz => bef x hx z (List.mem_cons_of_mem _ (mem_of_mem_dropWhile' hz))) hfl

/-- The exact scope of an emitted line: strictly increasing, with the heads of
the boxes covering its number as members (Isabelle: `remdups_adj (boxPath ...)`). -/
theorem buildItems_scope_eq {P : LemmonProof} {F : FitchProof} {fl : FLine}
    (h : lemmonToFitchDirect P = .inr F) (m : fl ∈ flatten F) :
    fl.flScope.Pairwise (· < ·) ∧ ∀ x, x ∈ fl.flScope ↔ x ∈ boxPath P fl.flNum := by
  obtain ⟨corr, bo, bh, ne, -, -, se, -, rfl⟩ := lemmonToFitchDirect_inr h
  have srt := corr.1
  refine ⟨buildItems_scope_sorted _ _ [] fl srt (by simp) (by simp) m, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rcases buildItems_scope_sub _ _ (fun ac hac => boxOrderError_none bo hac) [] fl srt m x hx
      with hx | ⟨c, hc, h1, h2⟩
    · simp at hx
    · exact mem_boxPath.2 ⟨c, hc, h1, h2⟩
  · obtain ⟨c, hc, h1, h2⟩ := mem_boxPath.1 hx
    exact buildItems_scope_sup _ _ (boxesStrict_boxesOf corr bo bh ne se)
      (fun b hb b' hb' e => boxHeadError_none bh hb hb' e) [] fl srt m x c hc
      (boxesOf_lines corr hc).1 h1 h2

/-! ## Box paths are sorted; prefixes of sorted lists -/

theorem mem_sinsertDup {x z : Nat} : ∀ {l : List Nat}, z ∈ isort.sinsertDup x l ↔ z = x ∨ z ∈ l
  | [] => by simp [isort.sinsertDup]
  | y :: ys => by
      simp only [isort.sinsertDup]; split <;> simp only [List.mem_cons, mem_sinsertDup] <;> grind

theorem sorted_sinsertDup {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) →
    (isort.sinsertDup x l).Pairwise (· ≤ ·)
  | [], _ => by simp [isort.sinsertDup]
  | y :: ys, h => by
      rw [List.pairwise_cons] at h
      simp only [isort.sinsertDup]
      split
      · rename_i hxy
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact Nat.le_trans hxy (h.1 z hz)
      · rename_i hxy
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, sorted_sinsertDup h.2⟩
        rcases mem_sinsertDup.1 hz with rfl | hz
        · omega
        · exact h.1 z hz

theorem sorted_isort : ∀ l : List Nat, (isort l).Pairwise (· ≤ ·)
  | [] => by simp [isort]
  | _ :: xs => sorted_sinsertDup (sorted_isort xs)

theorem boxPath_sorted (P : LemmonProof) (n : Nat) : (boxPath P n).Pairwise (· ≤ ·) :=
  sorted_isort _

theorem downclosed_of_prefix {xs ys : List Nat} (h : xs <+: ys) (s : ys.Pairwise (· ≤ ·)) :
    ∀ y ∈ ys, ∀ x ∈ xs, y < x → y ∈ xs := by
  obtain ⟨zs, rfl⟩ := h
  intro y hy x hx lt
  rcases List.mem_append.1 hy with hy | hy
  · exact hy
  · have := (List.pairwise_append.1 s).2.2 x hx y hy; omega

/-- A strictly sorted list whose members lie in another, downward closed, is its prefix. -/
theorem prefix_of_downclosed : ∀ {xs ys : List Nat}, xs.Pairwise (· < ·) → ys.Pairwise (· < ·) →
    (∀ x ∈ xs, x ∈ ys) → (∀ y ∈ ys, ∀ x ∈ xs, y < x → y ∈ xs) → xs <+: ys
  | [], _, _, _, _, _ => List.nil_prefix
  | x :: _, [], _, _, sub, _ => absurd (sub x (by simp)) (by simp)
  | x :: xs, y :: ys, sx, sy, sub, dc => by
      rw [List.pairwise_cons] at sx sy
      have hxy : x = y := by
        rcases List.mem_cons.1 (sub x (by simp)) with h | h
        · exact h
        · have h1 := sy.1 x h
          rcases List.mem_cons.1 (dc y (by simp) x (by simp) h1) with h2 | h2
          · omega
          · have := sx.1 y h2; omega
      subst hxy
      refine List.cons_prefix_cons.2 ⟨rfl, prefix_of_downclosed sx.2 sy.2 (fun z hz => ?_)
        (fun w hw z hz lt => ?_)⟩
      · rcases List.mem_cons.1 (sub z (by simp [hz])) with h | h
        · have := sx.1 z hz; omega
        · exact h
      · rcases List.mem_cons.1 (dc w (by simp [hw]) z (by simp [hz]) lt) with h | h
        · have := sy.1 w hw; omega
        · exact h

/-! ## Conjunct seven, line citations -/

theorem scopeError_none {P : LemmonProof} {l : PLine} {m : Nat}
    (h : scopeError P = none) (hl : l ∈ P) (hm : m ∈ l.justification.toFitch.citedLines) :
    boxPath P m <+: boxPath P l.lineNumber := by
  unfold scopeError at h
  split at h
  · rename_i heq
    apply Classical.byContradiction; intro hne
    have : (l.lineNumber, m) ∈ badCitations P := by
      simp only [badCitations, List.mem_flatten, List.mem_map]
      refine ⟨_, ⟨l, hl, rfl⟩, List.mem_map.2 ⟨m, List.mem_filter.2 ⟨hm, ?_⟩, rfl⟩⟩
      cases hb : (boxPath P m).isPrefixOf (boxPath P l.lineNumber)
      · rfl
      · exact absurd (List.isPrefixOf_iff_prefix.1 hb) hne
    rw [heq] at this; simp at this
  · simp at h

theorem toFitch_citedLines {j : Just} {m : Nat} (h : m ∈ j.toFitch.citedLines) :
    m ∈ j.citedLines := by
  cases j <;> simp_all [Just.toFitch, FRule.citedLines, Just.citedLines]

theorem buildItems_line {boxes : List (Nat × Nat)} {ls : LemmonProof} {path : List Nat} {fl : FLine}
    (h : fl ∈ flatItems (buildItems boxes ls) path) :
    ∃ l ∈ ls, fl.flNum = l.lineNumber ∧ fl.flRule = emittedRule boxes l := by
  have e1 := buildItems_nums boxes ls path
  have e2 := buildItems_rules boxes ls path
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hlen : (flatItems (buildItems boxes ls) path).length = ls.length := by
    simpa using congrArg List.length e1
  have hi' : i < ls.length := hlen ▸ hi
  refine ⟨ls[i], List.getElem_mem _, ?_, ?_⟩
  · have := congrArg (fun xs => xs[i]?) e1
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this
  · have := congrArg (fun xs => xs[i]?) e2
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this

theorem lemmonToFitchDirect_nums {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : (flatten F).map FLine.flNum = P.map PLine.lineNumber := by
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  exact buildItems_nums _ _ _

theorem lemmonToFitchDirect_source_line {P : LemmonProof} {F : FitchProof} {n : Nat}
    (h : lemmonToFitchDirect P = .inr F) (hn : ∃ l ∈ P, l.lineNumber = n) :
    ∃ fl ∈ flatten F, fl.flNum = n := by
  have : n ∈ (flatten F).map FLine.flNum := by
    rw [lemmonToFitchDirect_nums h]; obtain ⟨l, hl, e⟩ := hn; exact List.mem_map.2 ⟨l, hl, e⟩
  simpa using this

/-- An emitted line that cites something is not an assumption line, so it carries
its source rule. -/
theorem lemmonToFitchDirect_line {P : LemmonProof} {F : FitchProof} {fl : FLine}
    (h : lemmonToFitchDirect P = .inr F) (hfl : fl ∈ flatten F) :
    ∃ l ∈ P, fl.flNum = l.lineNumber ∧ (fl.flRule = .assume ∨ fl.flRule = l.justification.toFitch) := by
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  obtain ⟨l, hl, num, rule⟩ := buildItems_line hfl
  refine ⟨l, hl, num, ?_⟩
  unfold emittedRule at rule; split at rule
  · exact .inl rule
  · exact .inr rule

theorem lemmonToFitchDirect_line_citations {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) :
    ∀ fl ∈ flatten F, ∀ m ∈ fl.flRule.citedLines,
      m < fl.flNum ∧ ∃ fl', findFL (flatten F) m = some fl' ∧ fl'.flScope <+: fl.flScope := by
  obtain ⟨corr, -, -, -, -, sc, -, -, -⟩ := lemmonToFitchDirect_inr h
  intro fl hfl m hm
  obtain ⟨l, hl, num, rule⟩ := lemmonToFitchDirect_line h hfl
  rcases rule with rule | rule
  · rw [rule] at hm; simp [FRule.citedLines] at hm
  rw [rule] at hm
  obtain ⟨down, look⟩ := lemmonCorrect_citesDown corr l hl m (toFitch_citedLines hm)
  obtain ⟨lm, hlm⟩ := Option.isSome_iff_exists.1 look
  obtain ⟨fl', hfl', fln⟩ := lemmonToFitchDirect_source_line h
    ⟨lm, (lookupLine_some hlm).2, (lookupLine_some hlm).1⟩
  have nd := (lemmonToFitchDirect_sorted h).imp Nat.ne_of_lt
  have find := findFL_mem nd hfl'
  rw [fln] at find
  refine ⟨by omega, fl', find, ?_⟩
  have bp := scopeError_none sc hl hm
  obtain ⟨s1, m1⟩ := buildItems_scope_eq h hfl'
  obtain ⟨s2, m2⟩ := buildItems_scope_eq h hfl
  apply prefix_of_downclosed s1 s2
  · intro x hx; rw [m2, num]; rw [m1, fln] at hx; exact bp.subset hx
  · intro y hy x hx lt
    rw [m1, fln]; rw [m2, num] at hy; rw [m1, fln] at hx
    exact downclosed_of_prefix bp (boxPath_sorted _ _) y hy x hx lt

/-! ## Conjunct five: every subproof ends in a line -/

theorem le_getLast_of_sorted {ls : LemmonProof} (srt : (ls.map PLine.lineNumber).Pairwise (· < ·))
    {z y : PLine} (hz : ls.getLast? = some z) (hy : y ∈ ls) : y.lineNumber ≤ z.lineNumber := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hz
  rw [List.map_append, List.pairwise_append] at srt
  rcases List.mem_append.1 hy with hy | hy
  · exact Nat.le_of_lt (srt.2.2 _ (List.mem_map_of_mem hy) _ (by simp))
  · simp at hy; subst hy; exact Nat.le_refl _

theorem buildItems_lastIsLine (boxes : List (Nat × Nat)) (ls : LemmonProof)
    (strict : boxesStrict boxes) :
    (ls.map PLine.lineNumber).Pairwise (· < ·) → boxesLandIn boxes ls →
      lastIsLineItems (buildItems boxes ls) = true := by
  have ordb := strict.1
  induction ls using buildItems.induct boxes with
  | case1 => intro _ _; simp [buildItems, lastIsLineItems]
  | case2 l ls h ih =>
      intro srt land
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      have land' : boxesLandIn boxes ls := by
        intro l' hl' b hb bf
        obtain ⟨l'', hl'', e⟩ := land l' (List.mem_cons_of_mem _ hl') b hb bf
        rcases List.mem_cons.1 hl'' with rfl | hl''
        · have := gt l' hl'; have := ordb b hb; omega
        · exact ⟨l'', hl'', e⟩
      rw [buildItems, h]
      simp [lastIsLineItems, lastIsLineItem, ih srt' land']
  | case3 l ls ac h ih1 ih2 =>
      intro srt land
      obtain ⟨srt', gt⟩ := sorted_cons_lt srt
      obtain ⟨acm, acf⟩ := find?_some_mem h
      simp only [beq_iff_eq] at acf
      have ord : l.lineNumber ≤ ac.2 := acf ▸ ordb ac acm
      have inner : ∀ l' ∈ ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2)), ∀ b ∈ boxes,
          b.1 = l'.lineNumber → b.2 < ac.2 := by
        intro l' hl' b hb bf
        have up : l'.lineNumber ≤ ac.2 := by have := prop_of_mem_takeWhile hl'; simpa using this
        have := gt l' (mem_of_mem_takeWhile' hl')
        exact strict.2 ac acm b hb (by omega) (by omega)
      have landtw : boxesLandIn boxes (ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2))) := by
        intro l' hl' b hb bf
        have mls := mem_of_mem_takeWhile' hl'
        obtain ⟨l'', hl'', e⟩ := land l' (List.mem_cons_of_mem _ mls) b hb bf
        have := gt l' mls; have := ordb b hb; have := inner l' hl' b hb bf
        rcases List.mem_cons.1 hl'' with rfl | hl''
        · omega
        · exact ⟨l'', mem_takeWhile_le srt' hl'' (by omega), e⟩
      have landdw : boxesLandIn boxes (ls.dropWhile (fun l' => decide (l'.lineNumber ≤ ac.2))) := by
        intro l' hl' b hb bf
        have mls := mem_of_mem_dropWhile' hl'
        have gtc := dropWhile_le_gt srt' hl'
        obtain ⟨l'', hl'', e⟩ := land l' (List.mem_cons_of_mem _ mls) b hb bf
        have := ordb b hb
        rcases List.mem_cons.1 hl'' with rfl | hl''
        · omega
        · exact ⟨l'', mem_dropWhile_gt hl'' (by omega), e⟩
      have b1 := ih1 (pairwise_map_takeWhile srt') landtw
      have b2 := ih2 (pairwise_map_dropWhile srt') landdw
      have lastok : ((buildItems boxes (ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2)))).getLast?.map
          FItem.isLine).getD true = true := by
        by_cases e : ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2)) = []
        · rw [e]; simp [buildItems]
        · obtain ⟨l0, hl0, e0⟩ := land l (by simp) ac acm acf
          have l0ls : l0 ∈ ls := by
            rcases List.mem_cons.1 hl0 with rfl | hl0
            · exfalso; apply e
              apply List.eq_nil_iff_forall_not_mem.2
              intro z hz
              have := prop_of_mem_takeWhile hz; simp at this
              have := gt z (mem_of_mem_takeWhile' hz); omega
            · exact hl0
          have l0tw := mem_takeWhile_le srt' l0ls (c := ac.2) (by omega)
          have closed : boxesClosedIn boxes (ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2))) := by
            intro z hz l' hl' b hb bf
            have := inner l' hl' b hb bf
            have := le_getLast_of_sorted (pairwise_map_takeWhile srt') hz l0tw
            omega
          obtain ⟨n, f, r, hr⟩ := buildItems_last boxes _ ordb e closed
          rw [hr]; rfl
      rw [buildItems, h]
      simp only [lastIsLineItems, lastIsLineItem, b1, b2, lastok, Bool.and_self]

theorem lemmonToFitchDirect_lastIsLine {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : lastIsLineItems F = true := by
  obtain ⟨corr, bo, bh, ne, -, -, se, -, rfl⟩ := lemmonToFitchDirect_inr h
  exact buildItems_lastIsLine _ _ (boxesStrict_boxesOf corr bo bh ne se) corr.1 (boxesLandIn_boxesOf corr)

/-! ## Subproofs of the image are the source's boxes -/

/-- Between a box's head and its close, the box path only grows. -/
theorem boxPath_interval {P : LemmonProof} {a c n : Nat} (strict : boxesStrict (boxesOf P))
    (heads : ∀ b ∈ boxesOf P, ∀ b' ∈ boxesOf P, b.1 = b'.1 → b.2 = b'.2)
    (box : (a, c) ∈ boxesOf P) (an : a ≤ n) (nc : n ≤ c) :
    (∀ x ∈ boxPath P a, x ∈ boxPath P n) ∧ (∀ y ∈ boxPath P n, y ≤ a → y ∈ boxPath P a) := by
  constructor
  · intro x hx
    obtain ⟨d, hd, xa, ad⟩ := mem_boxPath.1 hx
    rcases Nat.lt_or_eq_of_le xa with lt | rfl
    · have := strict.2 _ hd _ box lt ad
      exact mem_boxPath.2 ⟨d, hd, by omega, by simp at this; omega⟩
    · have := heads _ hd _ box rfl; simp at this; subst this
      exact mem_boxPath.2 ⟨_, hd, an, nc⟩
  · intro y hy ya
    obtain ⟨e, he, yn, ne⟩ := mem_boxPath.1 hy
    exact mem_boxPath.2 ⟨e, he, ya, by omega⟩

theorem accepted_subproof_box {P : LemmonProof} {F : FitchProof} {s : Sub} {p : List Nat}
    (h : lemmonToFitchDirect P = .inr F) (sp : (s, p) ∈ subs F) :
    (s.a, s.last) ∈ boxesOf P ∧ p.Pairwise (· < ·) ∧ ∀ x, x ∈ p ↔ x ∈ subLevel P (s.a, s.last) := by
  obtain ⟨corr, bo, bh, ne, -, -, se, -, -⟩ := lemmonToFitchDirect_inr h
  have strict := boxesStrict_boxesOf corr bo bh ne se
  have heads : ∀ b ∈ boxesOf P, ∀ b' ∈ boxesOf P, b.1 = b'.1 → b.2 = b'.2 :=
    fun b hb b' hb' e => boxHeadError_none bh hb hb' e
  have srtF := lemmonToFitchDirect_sorted h
  have lilF := lemmonToFitchDirect_lastIsLine h
  obtain ⟨as, bs, split⟩ := subs_block_proof sp
  have inF : ∀ g ∈ flatSub s p, g ∈ flatten F := by
    intro g hg; rw [split]; simp [hg]
  have hhead : (⟨s.a, s.fa, .assume, p ++ [s.a]⟩ : FLine) ∈ flatten F :=
    inF _ (by rw [flatSub_eq]; simp)
  obtain ⟨hs, hm⟩ := buildItems_scope_eq h hhead
  simp only at hs hm
  have aa : s.a ∈ boxPath P s.a := (hm s.a).1 (by simp)
  obtain ⟨c0, b0, -, ac0⟩ := mem_boxPath.1 aa
  -- the level of the subproof
  have plev : p.Pairwise (· < ·) ∧ ∀ x, x ∈ p ↔ x ∈ subLevel P (s.a, s.last) := by
    rw [List.pairwise_append] at hs
    refine ⟨hs.1, fun x => ?_⟩
    simp only [subLevel, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨(hm x).1 (by simp [hx]), by have := hs.2.2 x hx s.a (by simp); omega⟩
    · rintro ⟨h1, h2⟩
      rcases List.mem_append.1 ((hm x).2 h1) with h3 | h3
      · exact h3
      · simp at h3; exact absurd h3 h2
  refine ⟨?_, plev⟩
  -- the box closes no earlier than the subproof's last line ...
  obtain ⟨fl0, hfl0, fl0n⟩ := lemmonToFitchDirect_source_line h (boxesOf_lines corr b0).2
  have pref0 : p ++ [s.a] <+: fl0.flScope := by
    obtain ⟨s0, m0⟩ := buildItems_scope_eq h hfl0
    obtain ⟨i1, i2⟩ := boxPath_interval strict heads b0 ac0 (Nat.le_refl _)
    apply prefix_of_downclosed hs s0
    · intro x hx; rw [m0, fl0n]; exact i1 x ((hm x).1 hx)
    · intro y hy x hx lt
      rw [m0, fl0n] at hy
      have xa : x ≤ s.a := by
        rcases List.mem_append.1 hx with hx | hx
        · have := (List.pairwise_append.1 hs).2.2 x hx s.a (by simp); omega
        · simp at hx; omega
      exact (hm y).2 (i2 y hy (by omega))
  have c0le := ((subs_span_structural srtF lilF sp hfl0).1 pref0).2
  rw [fl0n] at c0le
  -- ... and no later
  have lil := subs_lastIsLine_items F [] sp lilF
  obtain ⟨f, r, hlast⟩ := subLastLine_last (a := s.a) (fa := s.fa) (body := s.body) p lil
  have lastin : (⟨s.last, f, r, p ++ [s.a]⟩ : FLine) ∈ flatten F :=
    inF _ (List.mem_of_getLast? hlast)
  obtain ⟨-, ml⟩ := buildItems_scope_eq h lastin
  obtain ⟨c1, b1, -, cc1⟩ := mem_boxPath.1 ((ml s.a).1 (by simp))
  have := heads _ b1 _ b0 rfl; simp at this; subst this
  have ceq : s.last = c1 := by simp at cc1; omega
  rw [ceq]; exact b0

/-! ## Conjunct seven, subproof citations -/

theorem lemmonToFitchDirect_sub_citations {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) :
    ∀ fl ∈ flatten F, ∀ ac ∈ fl.flRule.citedSubs, ac.2 < fl.flNum ∧ (ac, fl.flScope) ∈ subrefs F := by
  obtain ⟨corr, bo, bh, -, -, -, se, -, -⟩ := lemmonToFitchDirect_inr h
  intro fl hfl ac hac
  obtain ⟨l, hl, num, rule⟩ := lemmonToFitchDirect_line h hfl
  rcases rule with rule | rule
  · rw [rule] at hac; simp [FRule.citedSubs] at hac
  rw [rule, citedSubs_toFitch] at hac
  have box : ac ∈ boxesOf P := by
    simp only [boxesOf, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨l, hl, rfl⟩, hac⟩
  refine ⟨by rw [num]; exact (dischargePairs_earlier corr hl hac).2, ?_⟩
  have level := subScopeError_none se hl hac
  obtain ⟨a, c⟩ := ac
  obtain ⟨fla, hfla, flan⟩ := lemmonToFitchDirect_source_line h (boxesOf_lines corr box).1
  have ha : a ∈ fla.flScope := by
    rw [(buildItems_scope_eq h hfla).2, flan]
    exact mem_boxPath.2 ⟨c, box, Nat.le_refl _, boxOrderError_none bo box⟩
  obtain ⟨s', q', sp, sa, -⟩ := scope_mem_sub_items F [] hfla ha (by simp)
  obtain ⟨b', qs, qm⟩ := accepted_subproof_box h sp
  rw [sa] at b' qm
  have := boxHeadError_none bh b' box rfl; simp only at this
  have ref := subs_subrefs_proof sp
  rw [sa, this] at ref
  rw [this] at qm
  have : fl.flScope = q' := by
    apply eq_of_sorted_mem_iff (buildItems_scope_eq h hfl).1 qs
    intro x; rw [(buildItems_scope_eq h hfl).2, qm, num, level]
  rw [this]; exact ref

theorem lemmonToFitchDirect_citations {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : (flatten F).all (citationOK F) = true := by
  rw [List.all_eq_true]; intro fl hfl
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun m hm => ?_, fun ac hac => ?_⟩
  · obtain ⟨lt, fl', hf, pre⟩ := lemmonToFitchDirect_line_citations h fl hfl m hm
    rw [hf]; simp [lt, List.isPrefixOf_iff_prefix.2 pre]
  · obtain ⟨lt, mem⟩ := lemmonToFitchDirect_sub_citations h fl hfl ac hac
    simp [lt, mem]

/-! ## Conjunct six: the image ends at the outermost level -/

theorem lemmonToFitchDirect_concludesAtTop {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : concludesAtTop F = true := by
  obtain ⟨corr, bo, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  by_cases e : P = []
  · subst e; simp [buildItems, concludesAtTop]
  · have closed : boxesClosedIn (boxesOf P) P := by
      intro z hz l hl ac hac hf
      obtain ⟨l0, hl0, hd⟩ := boxesOf_source hac
      have := (dischargePairs_earlier corr hl0 hd).2
      have := le_getLast_of_sorted corr.1 hz hl0
      omega
    obtain ⟨n, f, r, hr⟩ := buildItems_last _ _ (fun ac hac => boxOrderError_none bo hac) e closed
    simp [concludesAtTop, hr, FItem.isLine]

/-! ## Soundness -/

/-- **Soundness of the direct translation.** If the translation accepts a source,
its output is a well-formed Fitch proof. -/
theorem lemmonToFitchDirect_fitchWF {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : fitchWF F :=
  ⟨lemmonToFitchDirect_sorted h, lemmonToFitchDirect_noAssume h, lemmonToFitchDirect_premise_scope h,
   lemmonToFitchDirect_premisesFirst h, lemmonToFitchDirect_lastIsLine h,
   lemmonToFitchDirect_concludesAtTop h, lemmonToFitchDirect_citations h⟩

/-! ## The gaps the checks close, by example -/

theorem premLate_image_malformed :
    nestingError premLate = none ∧ premiseError premLate = none ∧ scopeError premLate = none ∧
    subScopeError premLate = none ∧ ¬ fitchWF (buildItems (boxesOf premLate) premLate) := by
  decide +kernel

theorem backCP_box_reversed : boxesOf backCP = [(2, 1)] := by decide +kernel

theorem backCP_image_malformed :
    nestingError backCP = none ∧ premiseError backCP = none ∧ scopeError backCP = none ∧
    subScopeError backCP = none ∧ premiseOrderError backCP = none ∧
    ¬ fitchWF (buildItems (boxesOf backCP) backCP) := by
  decide +kernel

theorem reused_image_malformed :
    boxesOf reused = [(2, 3), (2, 4)] ∧
    boxOrderError reused = none ∧ nestingError reused = none ∧ premiseError reused = none ∧
    scopeError reused = none ∧ subScopeError reused = none ∧ premiseOrderError reused = none ∧
    ¬ fitchWF (buildItems (boxesOf reused) reused) := by
  decide +kernel

/-- Not a gap: one assumption discharged twice from the same line.  The box path
repeats the head, the image has one subproof, and it is well formed. -/
def duplicateDischarge : LemmonProof :=
  [ ⟨1, .disj Pf Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Pf, .assumption, ⦃2⦄⟩
  , ⟨3, Pf, .orElim 1 2 2 2 2, ⦃1⦄⟩ ]

def duplicateDischargeFitch : FitchProof :=
  [ .line 1 (.disj Pf Pf) .premise, .sub 2 Pf [], .line 3 Pf (.orElim 1 (2, 2) (2, 2)) ]

theorem duplicateDischarge_accepted :
    lemmonCorrect duplicateDischarge ∧ boxesOf duplicateDischarge = [(2, 2), (2, 2)] ∧
    lemmonToFitchDirect duplicateDischarge = .inr duplicateDischargeFitch ∧
    fitchWF duplicateDischargeFitch := by
  decide +kernel

theorem duplicateDischarge_scope_not_boxPath :
    findFL (flatten duplicateDischargeFitch) 2 = some ⟨2, Pf, .assume, [2]⟩ ∧
    boxPath duplicateDischarge 2 = [2, 2] := by
  decide +kernel

/-- One assumption discharged from two different lines: already caught by the
scope check, though the head check reaches it first. -/
def twiceDischarged : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .conj Pf Qf, .andIntro 1 2, ⦃1, 2⦄⟩
  , ⟨4, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩
  , ⟨5, .impl Qf Qf, .cp 2 2, ∅⟩ ]

theorem twiceDischarged_rejected :
    lemmonCorrect twiceDischarged ∧ boxesOf twiceDischarged = [(2, 3), (2, 2)] ∧
    ¬ fitchWF (buildItems (boxesOf twiceDischarged) twiceDischarged) ∧
    scopeError twiceDischarged = some (.outOfScope 3 2 2) ∧
    lemmonToFitchDirect twiceDischarged = .inl (.assumptionReused 2 3 2) := by
  decide +kernel

end LF
