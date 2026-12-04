/-
The two maps together: δ, from Fitch proofs to Lemmon proofs, and the checked
translation, from Lemmon proofs to Fitch proofs.

* They are mutually inverse between the correct Fitch proofs whose every subproof
  is discharged and the Lemmon proofs on which the checked translation takes its
  direct route (`checked_direct_iff`).
* The checked translation T satisfies T δ T = T: translating, erasing, and
  translating again gives the first translation (`checked_delta_checked`).
  The other law, δ T δ = δ, fails (`delta_checked_delta_fails`).
* So T δ and δ T are retractions (`normalise_retraction`, `erase_translate_retraction`).
* The preimage translation T⁺, which differs from T only where a correct Fitch proof
  erases to the source, satisfies both laws (`preimage_delta_preimage`,
  `delta_preimage_delta`). It is defined by choice.
-/
import LemmonFitch.Conjecture26
import LemmonFitch.ConstructionExamples

namespace LF

/-! ## The rule correspondence, both ways -/

theorem toFitch_toLemmon {r : FRule} (h : r ≠ .assume) : r.toLemmon.toFitch = r := by
  cases r <;> first | rfl | exact absurd rfl h

theorem dischargePairs_toLemmon (r : FRule) : r.toLemmon.dischargePairs = r.citedSubs := by
  cases r <;> rfl

/-- What δ keeps of a line: its number, its formula, and its rule. -/
def pkey (l : PLine) : Nat × Fm × Just := (l.lineNumber, l.formula, l.justification)

def fkey (fl : FLine) : Nat × Fm × Just := (fl.flNum, fl.flFm, fl.flRule.toLemmon)

theorem deltaAux_keys : ∀ (acc : LemmonProof) (fls : List FLine),
    (deltaAux acc fls).map pkey = acc.map pkey ++ fls.map fkey
  | acc, [] => by simp [deltaAux]
  | acc, fl :: fls => by simp [deltaAux, deltaAux_keys _ fls, pkey, fkey]

theorem delta_keys (F : FitchProof) : (δ F).map pkey = (flatten F).map fkey := by
  simp [delta, deltaAux_keys]

/-- δ recomputes a correct proof from lines that carry its numbers, formulas, and rules:
the dependency column is the only thing δ supplies, and correctness fixes it. -/
theorem deltaAux_of_check {A : AsmSrc} :
    ∀ {fls : List FLine} {E ls : LemmonProof}, checkFromGen A E ls = true →
      fls.map fkey = ls.map pkey → deltaAux E fls = E ++ ls
  | [], E, [], _, _ => by simp [deltaAux]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | fl :: fls, E, l :: ls, chk, keys => by
      simp only [checkFromGen, Bool.and_eq_true] at chk
      simp only [List.map_cons, List.cons.injEq] at keys
      obtain ⟨k1, keys⟩ := keys
      simp only [fkey, pkey, Prod.mk.injEq] at k1
      obtain ⟨n, f, j⟩ := k1
      have refs : l.references = depsOf (depsAt E) l.justification l.lineNumber := by
        have := chk.1
        simp only [lineOKGen, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1
      have hl : (⟨fl.flNum, fl.flFm, fl.flRule.toLemmon,
          depsOf (depsAt E) fl.flRule.toLemmon fl.flNum⟩ : PLine) = l := by
        obtain ⟨ln, lf, lj, lr⟩ := l
        simp only at n f j refs
        subst n f j refs; rfl
      simp only [deltaAux, hl]
      rw [deltaAux_of_check chk.2 keys]; simp

/-! ## Lines that a correct proof discharges are assumption lines -/

theorem boxesOf_assumption {P : LemmonProof} {ac : Nat × Nat} (corr : lemmonCorrect P)
    (h : ac ∈ boxesOf P) : justAt P ac.1 = some .assumption := by
  obtain ⟨l, hl, hac⟩ := boxesOf_source h
  have ok := (lemmonCorrect_lineFacts corr hl).2.2.2
  obtain ⟨a, c⟩ := ac
  have ia : isAssumptionLine P a = true := by
    cases hj : l.justification <;> rw [hj] at hac ok <;>
      simp only [Just.dischargePairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hac <;>
      simp only [ruleOK, Bool.and_eq_true] at ok
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hac; exact ok.1)
      | (obtain ⟨rfl, rfl⟩ := hac; exact ok.1.1)
      | (rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
         · exact ok.1.1.1.1
         · exact ok.1.1.1.2)
  simpa [isAssumptionLine] using ia

/-! ## δ undoes the direct translation -/

theorem buildItems_keys (boxes : List (Nat × Nat)) (ls : LemmonProof) (path : List Nat) :
    (flatItems (buildItems boxes ls) path).map (fun fl => (fl.flNum, fl.flFm, fl.flRule)) =
      ls.map (fun l => (l.lineNumber, l.formula, emittedRule boxes l)) := by
  have e1 := buildItems_nums boxes ls path
  have e2 := buildItems_fms boxes ls path
  have e3 := buildItems_rules boxes ls path
  apply List.ext_getElem
  · simpa using congrArg List.length e1
  · intro i h1 h2
    have a1 := congrArg (fun xs => xs[i]?) e1
    have a2 := congrArg (fun xs => xs[i]?) e2
    have a3 := congrArg (fun xs => xs[i]?) e3
    simp only [List.length_map] at h1 h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq] at a1 a2 a3
    simp [a1, a2, a3]

/-- **Round trip from Lemmon.** Erasing the direct translation of a proof gives
the proof back. -/
theorem delta_direct {P : LemmonProof} {F : FitchProof} (h : lemmonToFitchDirect P = .inr F) :
    δ F = P := by
  obtain ⟨corr, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  have keys : (flatten (buildItems (boxesOf P) P)).map fkey = P.map pkey := by
    have := congrArg (List.map (fun t : Nat × Fm × FRule => (t.1, t.2.1, t.2.2.toLemmon)))
      (buildItems_keys (boxesOf P) P [])
    simp only [List.map_map, Function.comp_def] at this
    rw [flatten]
    refine this.trans (List.map_congr_left fun l hl => ?_)
    simp only [pkey, Prod.mk.injEq, true_and]
    unfold emittedRule
    split
    · rename_i ob
      simp only [opensBox, List.any_eq_true, beq_iff_eq] at ob
      obtain ⟨ac, hac, e⟩ := ob
      have ja := boxesOf_assumption corr hac
      rw [e, justAt, lookupLine_mem nd hl] at ja
      simp only [Option.map_some, Option.some.injEq] at ja
      simp [FRule.toLemmon, ja]
    · exact toLemmon_toFitch _
  have := deltaAux_of_check (E := []) corr.2 keys
  simpa [delta] using this

/-! ## Every subproof discharged -/

/-- Some line of `F` cites the subproof `s` in a discharging rule. -/
def citesSub (F : FitchProof) (s : Subref) : Bool :=
  (flatten F).any (fun fl => fl.flRule.citedSubs.contains s)

/-- Every subproof of `F` is discharged by some line. -/
def allDischarged (F : FitchProof) : Bool := (subrefs F).all (fun r => citesSub F r.1)

theorem citesSub_iff {F : FitchProof} {s : Subref} :
    citesSub F s = true ↔ ∃ fl ∈ flatten F, s ∈ fl.flRule.citedSubs := by
  simp [citesSub]

theorem allDischarged_iff {F : FitchProof} :
    allDischarged F = true ↔ ∀ r ∈ subrefs F, ∃ fl ∈ flatten F, r.1 ∈ fl.flRule.citedSubs := by
  simp only [allDischarged, List.all_eq_true, citesSub_iff]

/-- The direct translation opens a subproof only where the source discharges one. -/
theorem direct_allDischarged {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) : allDischarged F = true := by
  obtain ⟨corr, -, -, -, -, -, -, -, hF⟩ := lemmonToFitchDirect_inr h
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  rw [allDischarged_iff]
  rintro ⟨⟨a, c⟩, p⟩ hr
  obtain ⟨s, sp, sa, sc⟩ := subrefs_subs_proof hr
  have box := (accepted_subproof_box h sp).1
  rw [sa, sc] at box
  obtain ⟨l, hl, hac⟩ := boxesOf_source box
  have jl : l.justification ≠ .assumption := by
    intro e; rw [e] at hac; simp [Just.dischargePairs] at hac
  obtain ⟨fl, hfl, fln⟩ := lemmonToFitchDirect_source_line h ⟨l, hl, rfl⟩
  refine ⟨fl, hfl, ?_⟩
  rw [hF] at hfl
  obtain ⟨l', hl', num, rule⟩ := buildItems_line hfl
  have ll : l' = l := by
    have e1 := lookupLine_mem nd hl
    have e2 := lookupLine_mem nd hl'
    rw [← num, fln] at e2
    rw [e1] at e2; exact (Option.some.inj e2).symm
  subst ll
  unfold emittedRule at rule
  split at rule
  · rename_i ob
    simp only [opensBox, List.any_eq_true, beq_iff_eq] at ob
    obtain ⟨ac', hac', e⟩ := ob
    have ja := boxesOf_assumption corr hac'
    rw [e, justAt, lookupLine_mem nd hl'] at ja
    simp only [Option.map_some, Option.some.injEq] at ja
    exact absurd ja jl
  · rw [rule, citedSubs_toFitch]; exact hac

/-! ## Facts about a well-formed Fitch proof -/

theorem flatten_eq_of_num {F : FitchProof} {fl fl' : FLine} (wf : fitchWF F)
    (h : fl ∈ flatten F) (h' : fl' ∈ flatten F) (e : fl.flNum = fl'.flNum) : fl = fl' := by
  have a := findFL_mem (fitchWF_nodup wf) h
  have b := findFL_mem (fitchWF_nodup wf) h'
  rw [e, b] at a; exact (Option.some.inj a).symm

mutual
theorem scope_sorted_item {fl : FLine} :
    ∀ (it : FItem) (path : List Nat), fl ∈ flatItem it path →
      path.Pairwise (· < ·) → (∀ x ∈ path, ∀ g ∈ flatItem it path, x < g.flNum) →
      ((flatItem it path).map FLine.flNum).Pairwise (· < ·) → fl.flScope.Pairwise (· < ·)
  | .line _ _ _, path, h, hp, _, _ => by
      simp [flatItem] at h; subst h; exact hp
  | .sub a fa body, path, h, hp, hx, srt => by
      simp only [flatItem, List.map_cons, List.pairwise_cons] at srt
      have hhead : (⟨a, fa, .assume, path ++ [a]⟩ : FLine) ∈ flatItem (.sub a fa body) path := by
        simp [flatItem]
      have hpa : (path ++ [a]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hp, by simp, ?_⟩
        intro x hx' y hy; simp at hy; subst hy
        exact hx x hx' _ hhead
      simp only [flatItem, List.mem_cons] at h
      rcases h with rfl | h
      · exact hpa
      · apply scope_sorted_items body (path ++ [a]) h hpa _ srt.2
        intro x hx' g hg
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact hx x hx' g (by simp [flatItem, hg])
        · simp at hx'; subst hx'; exact srt.1 _ (List.mem_map_of_mem hg)
theorem scope_sorted_items {fl : FLine} :
    ∀ (its : List FItem) (path : List Nat), fl ∈ flatItems its path →
      path.Pairwise (· < ·) → (∀ x ∈ path, ∀ g ∈ flatItems its path, x < g.flNum) →
      ((flatItems its path).map FLine.flNum).Pairwise (· < ·) → fl.flScope.Pairwise (· < ·)
  | [], _, h, _, _, _ => by simp [flatItems] at h
  | it :: its, path, h, hp, hx, srt => by
      simp only [flatItems, List.map_append, List.pairwise_append] at srt
      simp only [flatItems, List.mem_append] at h
      rcases h with h | h
      · exact scope_sorted_item it path h hp
          (fun x hx' g hg => hx x hx' g (by simp [flatItems, hg])) srt.1
      · exact scope_sorted_items its path h hp
          (fun x hx' g hg => hx x hx' g (by simp [flatItems, hg])) srt.2.1
end

/-- A line's scope lists its enclosing assumptions in increasing order. -/
theorem flScope_sorted {F : FitchProof} {fl : FLine} (wf : fitchWF F) (h : fl ∈ flatten F) :
    fl.flScope.Pairwise (· < ·) :=
  scope_sorted_items F [] h (by simp) (by simp) wf.1

theorem sub_head_line {F : FitchProof} {s : Sub} {p : List Nat} (sp : (s, p) ∈ subs F) :
    (⟨s.a, s.fa, .assume, p ++ [s.a]⟩ : FLine) ∈ flatten F := by
  obtain ⟨as, bs, e⟩ := subs_block_proof sp
  rw [e, flatSub_eq]; simp

theorem sub_head_le_last {F : FitchProof} {s : Sub} {p : List Nat} (wf : fitchWF F)
    (sp : (s, p) ∈ subs F) : s.a ≤ s.last :=
  ((subs_span wf sp (sub_head_line sp)).1 (List.prefix_refl _)).2

/-- A subproof's assumption is in a line's scope exactly when the line lies in the subproof. -/
theorem mem_scope_iff {F : FitchProof} {s : Sub} {p : List Nat} {fl : FLine} (wf : fitchWF F)
    (sp : (s, p) ∈ subs F) (hfl : fl ∈ flatten F) :
    s.a ∈ fl.flScope ↔ s.a ≤ fl.flNum ∧ fl.flNum ≤ s.last := by
  rw [← subs_span wf sp hfl]
  constructor
  · intro hx
    obtain ⟨s', q', h1, h2, h3⟩ := scope_mem_sub_items F [] hfl hx (by simp)
    obtain ⟨rfl, rfl⟩ := subs_unique_proof (fitchWF_nodup wf) h1 sp h2
    exact flatSub_scope h3
  · intro h; exact h.subset (by simp)

/-! ## The boxes of an erasure are the discharged subproofs -/

theorem boxesOf_delta (F : FitchProof) :
    boxesOf (δ F) = ((flatten F).map (fun fl => fl.flRule.citedSubs)).flatten := by
  have := congrArg (List.map (fun t : Nat × Fm × Just => t.2.2.dischargePairs)) (delta_keys F)
  simp only [List.map_map, Function.comp_def, pkey, fkey, dischargePairs_toLemmon] at this
  simp only [boxesOf, this]

theorem delta_box_sub {F : FitchProof} {ac : Nat × Nat} (wf : fitchWF F) (h : ac ∈ boxesOf (δ F)) :
    ∃ s p, (s, p) ∈ subs F ∧ s.a = ac.1 ∧ s.last = ac.2 := by
  rw [boxesOf_delta] at h
  simp only [List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨fl, hfl, rfl⟩, hac⟩ := h
  obtain ⟨a, c⟩ := ac
  obtain ⟨s, sp, sa, sc⟩ := subrefs_subs_proof (citationOK_subs wf hfl hac)
  exact ⟨s, _, sp, sa, sc⟩

theorem delta_sub_box {F : FitchProof} {s : Sub} {p : List Nat} (hd : allDischarged F = true)
    (sp : (s, p) ∈ subs F) : (s.a, s.last) ∈ boxesOf (δ F) := by
  obtain ⟨fl, hfl, hs⟩ := allDischarged_iff.1 hd _ (subs_subrefs_proof sp)
  rw [boxesOf_delta]
  simp only [List.mem_flatten, List.mem_map]
  exact ⟨_, ⟨fl, hfl, rfl⟩, hs⟩

/-- All boxes opened at one line close at the same line. -/
theorem delta_box_close {F : FitchProof} {ac ac' : Nat × Nat} (wf : fitchWF F)
    (h : ac ∈ boxesOf (δ F)) (h' : ac' ∈ boxesOf (δ F)) (e : ac.1 = ac'.1) : ac = ac' := by
  obtain ⟨s, p, sp, sa, sc⟩ := delta_box_sub wf h
  obtain ⟨s', p', sp', sa', sc'⟩ := delta_box_sub wf h'
  obtain ⟨rfl, rfl⟩ := subs_unique_proof (fitchWF_nodup wf) sp sp' (by rw [sa, sa', e])
  exact Prod.ext (sa.symm.trans sa') (sc.symm.trans sc')

theorem mem_delta {F : FitchProof} {l : PLine} (h : l ∈ δ F) :
    ∃ fl ∈ flatten F, fl.flNum = l.lineNumber ∧ fl.flFm = l.formula ∧
      fl.flRule.toLemmon = l.justification := by
  have : pkey l ∈ (flatten F).map fkey := by rw [← delta_keys]; exact List.mem_map_of_mem h
  obtain ⟨fl, hfl, e⟩ := List.mem_map.1 this
  simp only [fkey, pkey, Prod.mk.injEq] at e
  exact ⟨fl, hfl, e.1, e.2.1, e.2.2⟩

/-! ## Box paths of an erasure: each enclosing assumption, once per discharge -/

theorem sinsertDup_perm (x : Nat) : ∀ l : List Nat, (isort.sinsertDup x l).Perm (x :: l)
  | [] => by simp [isort.sinsertDup]
  | y :: ys => by
      simp only [isort.sinsertDup]
      split
      · exact List.Perm.refl _
      · exact ((sinsertDup_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem isort_perm : ∀ l : List Nat, (isort l).Perm l
  | [] => by simp [isort]
  | x :: xs => by
      simp only [isort]
      exact (sinsertDup_perm x _).trans ((isort_perm xs).cons x)

theorem sorted_perm_eq : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
    l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, h => absurd h.length_eq (by simp)
  | a :: t₁, b :: t₂, s₁, s₂, h => by
      rw [List.pairwise_cons] at s₁ s₂
      have hb : b ∈ a :: t₁ := h.symm.subset (by simp)
      have ha : a ∈ b :: t₂ := h.subset (by simp)
      have hab : a = b := by
        rcases List.mem_cons.1 hb with e | hb
        · exact e.symm
        · rcases List.mem_cons.1 ha with e | ha
          · exact e
          · exact Nat.le_antisymm (s₁.1 b hb) (s₂.1 a ha)
      subst hab
      rw [sorted_perm_eq s₁.2 s₂.2 ((List.perm_cons a).1 h)]

/-- How many boxes open at `a`. -/
def headCount (B : List (Nat × Nat)) (a : Nat) : Nat := (B.filter (fun ac => ac.1 == a)).length

/-- A scope with each assumption repeated once per box opened at it. -/
def repScope (B : List (Nat × Nat)) (sc : List Nat) : List Nat :=
  sc.flatMap (fun a => List.replicate (headCount B a) a)

theorem repScope_sorted (B : List (Nat × Nat)) : ∀ {sc : List Nat}, sc.Pairwise (· < ·) →
    (repScope B sc).Pairwise (· ≤ ·)
  | [], _ => by simp [repScope]
  | a :: sc, h => by
      rw [List.pairwise_cons] at h
      have ih := repScope_sorted B h.2
      simp only [repScope, List.flatMap_cons] at ih ⊢
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.2 (Or.inr (Nat.le_refl a)), ih, ?_⟩
      intro x hx y hy
      rw [List.mem_replicate] at hx
      obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hy
      rw [List.mem_replicate] at hy
      rw [hx.2, hy.2]; exact Nat.le_of_lt (h.1 b hb)

theorem repScope_append (B : List (Nat × Nat)) (xs ys : List Nat) :
    repScope B (xs ++ ys) = repScope B xs ++ repScope B ys := by
  simp [repScope, List.flatMap_append]

theorem repScope_prefix (B : List (Nat × Nat)) {xs ys : List Nat} (h : xs <+: ys) :
    repScope B xs <+: repScope B ys := by
  obtain ⟨t, rfl⟩ := h
  rw [repScope_append]; exact List.prefix_append _ _

theorem mem_repScope {B : List (Nat × Nat)} {sc : List Nat} {x : Nat} (h : x ∈ repScope B sc) :
    x ∈ sc := by
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 h
  rw [List.mem_replicate] at hx; rw [hx.2]; exact hb

theorem count_repScope (B : List (Nat × Nat)) {x : Nat} : ∀ {sc : List Nat}, sc.Nodup →
    (repScope B sc).count x = if x ∈ sc then headCount B x else 0
  | [], _ => by simp [repScope]
  | a :: sc, h => by
      rw [List.nodup_cons] at h
      have ih := count_repScope B (x := x) h.2
      simp only [repScope, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
      rw [ih]
      by_cases hx : x = a
      · subst hx; simp [h.1]
      · have : (a == x) = false := by simp; exact Ne.symm hx
        simp [this, hx]

/-- What `boxPath` sorts, counted: the boxes covering `n`, by head. -/
theorem count_heads (n x cx : Nat) : ∀ (B : List (Nat × Nat)), (∀ ac ∈ B, ac.1 = x → ac.2 = cx) →
    ((B.filter (fun ac => decide (ac.1 ≤ n) && decide (n ≤ ac.2))).map Prod.fst).count x =
      if x ≤ n ∧ n ≤ cx then headCount B x else 0
  | [], _ => by simp [headCount]
  | (a, c) :: B, hx => by
      have ih := count_heads n x cx B (fun b hb => hx b (by simp [hb]))
      simp only [headCount] at ih ⊢
      by_cases ha : a = x
      · subst ha
        have hc : c = cx := hx (a, c) (by simp) rfl
        subst hc
        by_cases hn : a ≤ n ∧ n ≤ c
        · simp [hn, ih]
        · simp only [hn, ite_false] at ih ⊢
          have : ¬ (decide (a ≤ n) && decide (n ≤ c)) = true := by simpa using hn
          simp [this, ih]
      · have hb : (a == x) = false := by simpa using ha
        by_cases hp : (decide (a ≤ n) && decide (n ≤ c)) = true
        · simp [hp, hb, ih, List.count_cons]
        · simp [hp, hb, ih]

/-- **Box paths of an erasure.** The boxes covering a line of `δ F` are the
subproofs enclosing it in `F`, each once per discharge. -/
theorem boxPath_delta {F : FitchProof} {fl : FLine} (wf : fitchWF F) (hfl : fl ∈ flatten F) :
    boxPath (δ F) fl.flNum = repScope (boxesOf (δ F)) fl.flScope := by
  have srt := flScope_sorted wf hfl
  apply sorted_perm_eq (boxPath_sorted _ _) (repScope_sorted _ srt)
  refine (isort_perm _).trans (List.perm_iff_count.2 fun x => ?_)
  rw [count_repScope _ (srt.imp Nat.ne_of_lt)]
  by_cases hx : ∃ s p, (s, p) ∈ subs F ∧ s.a = x
  · obtain ⟨s, p, sp, rfl⟩ := hx
    have hcl : ∀ ac ∈ boxesOf (δ F), ac.1 = s.a → ac.2 = s.last := by
      intro ac hac e
      obtain ⟨s', p', sp', sa, sc⟩ := delta_box_sub wf hac
      obtain ⟨rfl, rfl⟩ := subs_unique_proof (fitchWF_nodup wf) sp' sp (by rw [sa, e])
      exact sc.symm
    rw [count_heads _ _ s.last _ hcl]
    by_cases hm : s.a ≤ fl.flNum ∧ fl.flNum ≤ s.last
    · simp [hm, (mem_scope_iff wf sp hfl).2 hm]
    · have hn : s.a ∉ fl.flScope := fun h => hm ((mem_scope_iff wf sp hfl).1 h)
      simp [hm, hn]
  · have h0 : headCount (boxesOf (δ F)) x = 0 := by
      simp only [headCount, List.length_eq_zero_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro ac hac e
      obtain ⟨s, p, sp, sa, -⟩ := delta_box_sub wf hac
      exact hx ⟨s, p, sp, sa.trans e⟩
    rw [count_heads _ _ 0 _ (fun ac hac e => absurd ⟨_, _, (delta_box_sub wf hac).choose_spec.choose_spec.1,
      (delta_box_sub wf hac).choose_spec.choose_spec.2.1.trans e⟩ hx)]
    simp [h0]

/-! ## The seven checks pass on an erasure whose subproofs are all discharged -/

theorem sub_last_line {F : FitchProof} {s : Sub} {p : List Nat} (wf : fitchWF F)
    (sp : (s, p) ∈ subs F) : ∃ f r, (⟨s.last, f, r, p ++ [s.a]⟩ : FLine) ∈ flatten F :=
  (subrefs_lines wf (subs_subrefs_proof sp)).2

theorem boxOrderError_delta {F : FitchProof} (wf : fitchWF F) : boxOrderError (δ F) = none := by
  have : (boxesOf (δ F)).filter (fun ac => decide (ac.2 < ac.1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ac hac
    obtain ⟨s, p, sp, sa, sc⟩ := delta_box_sub wf hac
    have := sub_head_le_last wf sp
    simp only [decide_eq_true_eq, Nat.not_lt]; omega
  unfold boxOrderError; rw [this]

theorem boxHeadError_delta {F : FitchProof} (wf : fitchWF F) : boxHeadError (δ F) = none := by
  have : ((boxesOf (δ F)).flatMap (fun x => (boxesOf (δ F)).map (fun y => (x, y)))).filter
      (fun xy => decide (xy.1.1 = xy.2.1) && decide (xy.1.2 ≠ xy.2.2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro xy hxy
    simp only [List.mem_flatMap, List.mem_map] at hxy
    obtain ⟨x, hx, y, hy, rfl⟩ := hxy
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Decidable.not_not]
    intro e; rw [delta_box_close wf hx hy e]
  unfold boxHeadError; rw [this]

theorem nestingError_delta {F : FitchProof} (wf : fitchWF F) : nestingError (δ F) = none := by
  have : (boxesOf (δ F)).filter (fun ac => (boxesOf (δ F)).any (overlapping ac)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ac hac hov
    simp only [List.any_eq_true, overlapping, Bool.and_eq_true, decide_eq_true_eq] at hov
    obtain ⟨b, hb, ⟨h1, h2⟩, h3⟩ := hov
    obtain ⟨s, p, sp, sa, sc⟩ := delta_box_sub wf hac
    obtain ⟨s', p', sp', sa', sc'⟩ := delta_box_sub wf hb
    have pre : p ++ [s.a] <+: p' ++ [s'.a] :=
      (subs_span wf sp (sub_head_line sp')).2 ⟨by simp only; omega, by simp only; omega⟩
    obtain ⟨f, r, hl⟩ := sub_last_line wf sp'
    have := (subs_span wf sp hl).1 pre
    simp only at this; omega
  unfold nestingError; rw [this]

/-- Lines that carry `.assume` head subproofs. -/
theorem assume_line_sub {F : FitchProof} {fl : FLine} (wf : fitchWF F) (hfl : fl ∈ flatten F)
    (hr : fl.flRule = .assume) : ∃ s p, (s, p) ∈ subs F ∧ s.a = fl.flNum := by
  obtain ⟨n, f, r, sc⟩ := fl
  simp only at hr; subst hr
  have hn := flat_assume_scope_items F [] hfl wf.2.1
  obtain ⟨s, q, h1, h2, -⟩ := scope_mem_sub_items F [] hfl hn (by simp)
  exact ⟨s, q, h1, h2⟩

theorem premiseError_delta {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true) :
    premiseError (δ F) = none := by
  have : (δ F).filter (fun l => l.justification == .assumption &&
      !(dischargedAssumps (δ F)).contains l.lineNumber &&
      !(boxPath (δ F) l.lineNumber).isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hj, hnd⟩, hne⟩ := h
    obtain ⟨fl, hfl, num, -, rule⟩ := mem_delta hl
    rw [hj] at rule
    have hr : fl.flRule = .premise ∨ fl.flRule = .assume := by
      cases h : fl.flRule <;> rw [h] at rule <;> simp_all [FRule.toLemmon]
    rcases hr with hr | hr
    · have top := List.all_eq_true.1 wf.2.2.1 fl hfl
      simp only [hr, bne_self_eq_false, Bool.false_or, List.isEmpty_iff] at top
      rw [← num, boxPath_delta wf hfl, top] at hne
      simp [repScope] at hne
    · obtain ⟨s, p, sp, sa⟩ := assume_line_sub wf hfl hr
      have := delta_sub_box hd sp
      have : l.lineNumber ∈ dischargedAssumps (δ F) := by
        rw [← num, ← sa]; exact List.mem_map.2 ⟨_, this, rfl⟩
      rw [← List.contains_iff_mem] at this
      rw [this] at hnd; cases hnd
  unfold premiseError; rw [this]

theorem scopeError_delta {F : FitchProof} (wf : fitchWF F) : scopeError (δ F) = none := by
  have : badCitations (δ F) = [] := by
    simp only [badCitations, List.flatten_eq_nil_iff, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro m hm h
    obtain ⟨fl, hfl, num, -, rule⟩ := mem_delta hl
    by_cases ha : fl.flRule = .assume
    · rw [← rule, ha] at hm; simp [FRule.toLemmon, Just.toFitch, FRule.citedLines] at hm
    · rw [← rule, toFitch_toLemmon ha] at hm
      obtain ⟨-, fl', hf, pre⟩ := proposition_20 wf hfl hm
      obtain ⟨fln, hfl'⟩ := findFL_some hf
      rw [← fln, ← num, boxPath_delta wf hfl', boxPath_delta wf hfl,
        List.isPrefixOf_iff_prefix.2 (repScope_prefix _ pre)] at h
      cases h
  unfold scopeError; rw [this]

theorem subScopeError_delta {F : FitchProof} (wf : fitchWF F) : subScopeError (δ F) = none := by
  have : badSubCitations (δ F) = [] := by
    simp only [badSubCitations, List.flatten_eq_nil_iff, List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro ac hac h
    obtain ⟨fl, hfl, num, -, rule⟩ := mem_delta hl
    rw [← rule, dischargePairs_toLemmon] at hac
    obtain ⟨a, c⟩ := ac
    obtain ⟨s, sp, sa, -⟩ := subrefs_subs_proof (citationOK_subs wf hfl hac)
    have hh := sub_head_line sp
    have srt := flScope_sorted wf hh
    rw [List.pairwise_append] at srt
    have na : ∀ x ∈ fl.flScope, x ≠ a := fun x hx e => by
      have := srt.2.2 x hx s.a (by simp); omega
    have e1 : boxPath (δ F) a = repScope (boxesOf (δ F)) fl.flScope ++
        List.replicate (headCount (boxesOf (δ F)) a) a := by
      have := boxPath_delta wf hh
      simp only at this
      rw [sa, repScope_append] at this
      rw [this]; simp [repScope]
    have e2 : subLevel (δ F) (a, c) = repScope (boxesOf (δ F)) fl.flScope := by
      simp only [subLevel]
      rw [e1, List.filter_append]
      have k1 : (repScope (boxesOf (δ F)) fl.flScope).filter (fun x => decide (x ≠ a)) =
          repScope (boxesOf (δ F)) fl.flScope := by
        rw [List.filter_eq_self]
        intro x hx; simpa using na x (mem_repScope hx)
      have k2 : (List.replicate (headCount (boxesOf (δ F)) a) a).filter (fun x => decide (x ≠ a)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
      rw [k1, k2, List.append_nil]
    rw [← num, boxPath_delta wf hfl, e2] at h
    simp at h
  unfold subScopeError; rw [this]

theorem isPremiseLine_delta {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true)
    {l : PLine} {fl : FLine} (hfl : fl ∈ flatten F) (num : fl.flNum = l.lineNumber)
    (rule : fl.flRule.toLemmon = l.justification) :
    isPremiseLine (δ F) l = (fl.flRule == .premise) := by
  unfold isPremiseLine
  by_cases hp : fl.flRule = .premise
  · rw [hp] at rule ⊢
    simp only [FRule.toLemmon] at rule
    rw [← rule]
    have : l.lineNumber ∉ dischargedAssumps (δ F) := by
      intro hc
      rw [dischargedAssumps, List.mem_map] at hc
      obtain ⟨ac, hac, e⟩ := hc
      obtain ⟨s, p, sp, sa, -⟩ := delta_box_sub wf hac
      have := flatten_eq_of_num wf (sub_head_line sp) hfl (by simp only; rw [sa, e, num])
      rw [← this] at hp; cases hp
    simp [this]
  · by_cases ha : fl.flRule = .assume
    · rw [ha] at rule
      simp only [FRule.toLemmon] at rule
      rw [← rule, ha]
      obtain ⟨s, p, sp, sa⟩ := assume_line_sub wf hfl ha
      have : l.lineNumber ∈ dischargedAssumps (δ F) := by
        rw [dischargedAssumps, List.mem_map]
        exact ⟨_, delta_sub_box hd sp, by simp only; rw [sa, num]⟩
      simp [this]
    · have : l.justification ≠ .assumption := by
        rw [← rule]; intro e
        cases h : fl.flRule <;> rw [h] at e <;> simp_all [FRule.toLemmon]
      have hb : (fl.flRule == .premise) = false := by simpa using hp
      simp [this, hb]

theorem dropWhile_filter_nil {α : Type _} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).filter p = [] ↔ ∀ b ∈ (xs.map p).dropWhile id, b = false := by
  rw [dropWhile_map p id xs]
  simp [List.filter_eq_nil_iff, Function.comp_def]

theorem premiseOrderError_delta {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true) :
    premiseOrderError (δ F) = none := by
  have keys := delta_keys F
  have hlen : (δ F).length = (flatten F).length := by simpa using congrArg List.length keys
  have hmap : (δ F).map (isPremiseLine (δ F)) = (flatten F).map (fun fl => fl.flRule == .premise) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.length_map] at h1 h2
    have k := congrArg (fun xs => xs[i]?) keys
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.map_some, Option.some.injEq, pkey, fkey, Prod.mk.injEq] at k
    simp only [List.getElem_map]
    exact isPremiseLine_delta wf hd (List.getElem_mem h2) k.1.symm k.2.2.symm
  have pf : ∀ b ∈ ((flatten F).map (fun fl => fl.flRule == .premise)).dropWhile id, b = false := by
    have := wf.2.2.2.1
    rw [dropWhile_map _ id]
    simp only [premisesFirst, List.all_eq_true, bne_iff_ne, ne_eq] at this
    simp only [List.mem_map, Function.comp_def, id]
    rintro _ ⟨fl, hfl, rfl⟩
    simpa using this fl hfl
  have : ((δ F).dropWhile (isPremiseLine (δ F))).filter (isPremiseLine (δ F)) = [] := by
    rw [dropWhile_filter_nil, hmap]; exact pf
  unfold premiseOrderError
  simp only [this]

/-! ## The direct translation rebuilds the proof -/

theorem takeWhile_append_of_all {α : Type _} {p : α → Bool} : ∀ {A : List α} (B : List α),
    (∀ x ∈ A, p x = true) → (∀ x ∈ B, p x = false) → (A ++ B).takeWhile p = A
  | [], [], _, _ => rfl
  | [], b :: B, _, hB => by simp [hB b (by simp)]
  | a :: A, B, hA, hB => by
      simp only [List.cons_append, List.takeWhile, hA a (by simp)]
      rw [takeWhile_append_of_all B (fun x hx => hA x (by simp [hx])) hB]

theorem dropWhile_append_of_all {α : Type _} {p : α → Bool} : ∀ {A : List α} (B : List α),
    (∀ x ∈ A, p x = true) → (∀ x ∈ B, p x = false) → (A ++ B).dropWhile p = B
  | [], [], _, _ => rfl
  | [], b :: B, _, hB => by simp [hB b (by simp)]
  | a :: A, B, hA, hB => by
      simp only [List.cons_append, List.dropWhile, hA a (by simp)]
      exact dropWhile_append_of_all B (fun x hx => hA x (by simp [hx])) hB

theorem pkey_mem {ls : LemmonProof} {fls : List FLine} (keys : ls.map pkey = fls.map fkey)
    {l : PLine} (hl : l ∈ ls) : ∃ fl ∈ fls, fl.flNum = l.lineNumber := by
  have : pkey l ∈ fls.map fkey := by rw [← keys]; exact List.mem_map_of_mem hl
  obtain ⟨fl, hfl, e⟩ := List.mem_map.1 this
  simp only [fkey, pkey, Prod.mk.injEq] at e
  exact ⟨fl, hfl, e.1⟩

theorem fkey_mem {ls : LemmonProof} {fls : List FLine} (keys : ls.map pkey = fls.map fkey)
    {fl : FLine} (hfl : fl ∈ fls) : ∃ l ∈ ls, l.lineNumber = fl.flNum := by
  have : fkey fl ∈ ls.map pkey := by rw [keys]; exact List.mem_map_of_mem hfl
  obtain ⟨l, hl, e⟩ := List.mem_map.1 this
  simp only [fkey, pkey, Prod.mk.injEq] at e
  exact ⟨l, hl, e.1⟩

mutual
theorem build_item {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true) :
    ∀ (it : FItem) (path : List Nat) (ls rest : LemmonProof),
      (∀ x ∈ subsItem it path, x ∈ subs F) → (∀ fl ∈ flatItem it path, fl ∈ flatten F) →
      noAssumeLinesItem it = true → lastIsLineItem it = true →
      ((flatItem it path).map FLine.flNum).Pairwise (· < ·) →
      ls.map pkey = (flatItem it path).map fkey →
      (∀ l ∈ ls, ∀ l' ∈ rest, l.lineNumber < l'.lineNumber) →
      buildItems (boxesOf (δ F)) (ls ++ rest) = it :: buildItems (boxesOf (δ F)) rest
  | .line n f r, path, ls, rest, _, hfl, hna, _, _, keys, _ => by
      simp only [flatItem, List.map_cons, List.map_nil] at keys
      obtain ⟨l, ls', rfl, kl, e⟩ := List.map_eq_cons_iff.1 keys
      rw [List.map_eq_nil_iff] at e; subst e
      simp only [pkey, fkey, Prod.mk.injEq] at kl
      obtain ⟨n', f', j'⟩ := kl
      have hr : r ≠ .assume := by simpa [noAssumeLinesItem] using hna
      have none : (boxesOf (δ F)).find? (fun ac => ac.1 == l.lineNumber) = none := by
        rw [List.find?_eq_none]
        intro ac hac e
        simp only [beq_iff_eq] at e
        obtain ⟨s, p, sp, sa, -⟩ := delta_box_sub wf hac
        have hline : (⟨n, f, r, path⟩ : FLine) ∈ flatten F := hfl _ (by simp [flatItem])
        have := flatten_eq_of_num wf (sub_head_line sp) hline (by simp only; omega)
        simp only [FLine.mk.injEq] at this
        exact hr this.2.2.1.symm
      rw [List.singleton_append, buildItems, none]
      simp only [n', f', j', toFitch_toLemmon hr]
  | .sub a fa body, path, ls, rest, hsub, hfl, hna, hlil, hsrt, keys, hlt => by
      simp only [flatItem, List.map_cons] at keys
      obtain ⟨l, ls', rfl, kl, keys'⟩ := List.map_eq_cons_iff.1 keys
      simp only [pkey, fkey, Prod.mk.injEq] at kl
      obtain ⟨la, lf, -⟩ := kl
      have sp : ((⟨a, fa, body⟩ : Sub), path) ∈ subs F := hsub _ (by simp [subsItem])
      have hbox := delta_sub_box hd sp
      have hsome : ((boxesOf (δ F)).find? (fun ac => ac.1 == a)).isSome = true :=
        List.find?_isSome.2 ⟨_, hbox, by simp⟩
      obtain ⟨ac, hac⟩ := Option.isSome_iff_exists.1 hsome
      have eac : ac = (a, subLastLine a fa body) :=
        delta_box_close wf (List.mem_of_find?_eq_some hac) hbox (by simpa using List.find?_some hac)
      subst eac
      -- the subproof's lines run up to its last line; the rest comes after
      have inside : ∀ x ∈ ls', decide (x.lineNumber ≤ subLastLine a fa body) = true := by
        intro x hx
        obtain ⟨g, hg, e⟩ := pkey_mem keys' hx
        have gin : g ∈ flatten F := hfl g (by simp [flatItem, hg])
        have := (subs_span wf sp gin).1 (flat_scope_prefix_items body _ hg)
        simp only [Sub.last] at this
        simp only [decide_eq_true_eq]; omega
      have lil : lastIsLineItem (.sub a fa body) = true := hlil
      obtain ⟨f0, r0, hlast⟩ := subLastLine_last (a := a) (fa := fa) (body := body) path lil
      have lastmem := List.mem_of_getLast? hlast
      have outside : ∀ x ∈ rest, decide (x.lineNumber ≤ subLastLine a fa body) = false := by
        intro x hx
        have : ∃ l0 ∈ l :: ls', l0.lineNumber = subLastLine a fa body := by
          have := fkey_mem (ls := l :: ls') (by simpa [flatItem] using keys) lastmem
          simpa using this
        obtain ⟨l0, hl0, e⟩ := this
        have := hlt l0 hl0 x hx
        simp only [decide_eq_false_iff_not, Nat.not_le]; omega
      rw [List.cons_append, buildItems, la, lf, hac]
      simp only
      rw [takeWhile_append_of_all rest inside outside, dropWhile_append_of_all rest inside outside]
      have hb := build_items wf hd body (path ++ [a]) ls'
        (fun x hx => hsub x (by simp [subsItem, hx])) (fun g hg => hfl g (by simp [flatItem, hg]))
        (by simpa [noAssumeLinesItem] using hna)
        (by simp only [lastIsLineItem, Bool.and_eq_true] at hlil; exact hlil.1)
        (by simp only [flatItem, List.map_cons, List.pairwise_cons] at hsrt; exact hsrt.2) keys'
      rw [hb]
theorem build_items {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true) :
    ∀ (its : List FItem) (path : List Nat) (ls : LemmonProof),
      (∀ x ∈ subsItems its path, x ∈ subs F) → (∀ fl ∈ flatItems its path, fl ∈ flatten F) →
      noAssumeLinesItems its = true → lastIsLineItems its = true →
      ((flatItems its path).map FLine.flNum).Pairwise (· < ·) →
      ls.map pkey = (flatItems its path).map fkey →
      buildItems (boxesOf (δ F)) ls = its
  | [], path, ls, _, _, _, _, _, keys => by
      simp only [flatItems, List.map_nil, List.map_eq_nil_iff] at keys
      subst keys; rw [buildItems]
  | it :: its, path, ls, hsub, hfl, hna, hlil, hsrt, keys => by
      simp only [flatItems, List.map_append] at keys
      obtain ⟨ls₁, ls₂, rfl, k1, k2⟩ := List.map_eq_append_iff.1 keys
      simp only [noAssumeLinesItems, lastIsLineItems, Bool.and_eq_true] at hna hlil
      simp only [flatItems, List.map_append, List.pairwise_append] at hsrt
      have hlt : ∀ l ∈ ls₁, ∀ l' ∈ ls₂, l.lineNumber < l'.lineNumber := by
        intro l hl l' hl'
        obtain ⟨g, hg, e⟩ := pkey_mem k1 hl
        obtain ⟨g', hg', e'⟩ := pkey_mem k2 hl'
        rw [← e, ← e']
        exact hsrt.2.2 _ (List.mem_map_of_mem hg) _ (List.mem_map_of_mem hg')
      rw [build_item wf hd it path ls₁ ls₂ (fun x hx => hsub x (by simp [subsItems, hx]))
          (fun g hg => hfl g (by simp [flatItems, hg])) hna.1 hlil.1 hsrt.1 k1 hlt,
        build_items wf hd its path ls₂ (fun x hx => hsub x (by simp [subsItems, hx]))
          (fun g hg => hfl g (by simp [flatItems, hg])) hna.2 hlil.2 hsrt.2.1 k2]
end

theorem buildItems_delta {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true) :
    buildItems (boxesOf (δ F)) (δ F) = F :=
  build_items wf hd F [] (δ F) (fun _ h => h) (fun _ h => h) wf.2.1 wf.2.2.2.2.1 wf.1 (delta_keys F)

/-- **Round trip from Fitch.** The direct translation recovers a well-formed Fitch proof
whose every subproof is discharged from its erasure. -/
theorem direct_delta {F : FitchProof} (wf : fitchWF F) (hd : allDischarged F = true)
    (corr : lemmonCorrect (δ F)) : lemmonToFitchDirect (δ F) = .inr F := by
  unfold lemmonToFitchDirect
  simp only [corr, not_true_eq_false, ite_false, boxOrderError_delta wf, boxHeadError_delta wf,
    nestingError_delta wf, premiseError_delta wf hd, scopeError_delta wf, subScopeError_delta wf,
    premiseOrderError_delta wf hd, buildItems_delta wf hd]

/-! ## The tree route also discharges every subproof it opens -/

mutual
/-- The subproofs of an item, as citations name them. -/
def boxPairsItem : FItem → List Subref
  | .line _ _ _ => []
  | .sub a fa body => (a, subLastLine a fa body) :: boxPairsItems body
def boxPairsItems : List FItem → List Subref
  | [] => []
  | it :: its => boxPairsItem it ++ boxPairsItems its
end

mutual
/-- The subproofs an item's lines cite. -/
def dischItem : FItem → List Subref
  | .line _ _ r => r.citedSubs
  | .sub _ _ body => dischItems body
def dischItems : List FItem → List Subref
  | [] => []
  | it :: its => dischItem it ++ dischItems its
end

theorem boxPairsItems_append (A B : List FItem) :
    boxPairsItems (A ++ B) = boxPairsItems A ++ boxPairsItems B := by
  induction A with
  | nil => simp [boxPairsItems]
  | cons it its ih => simp [boxPairsItems, ih]

theorem dischItems_append (A B : List FItem) :
    dischItems (A ++ B) = dischItems A ++ dischItems B := by
  induction A with
  | nil => simp [dischItems]
  | cons it its ih => simp [dischItems, ih]

mutual
theorem subrefsItem_fst : ∀ (it : FItem) (path : List Nat),
    (subrefsItem it path).map Prod.fst = boxPairsItem it
  | .line _ _ _, _ => by simp [subrefsItem, boxPairsItem]
  | .sub a fa body, path => by
      simp [subrefsItem, boxPairsItem, subrefsItems_fst body]
theorem subrefsItems_fst : ∀ (its : List FItem) (path : List Nat),
    (subrefsItems its path).map Prod.fst = boxPairsItems its
  | [], _ => by simp [subrefsItems, boxPairsItems]
  | it :: its, path => by
      simp [subrefsItems, boxPairsItems, subrefsItem_fst it, subrefsItems_fst its]
end

mutual
theorem flatItem_cited : ∀ (it : FItem) (path : List Nat),
    (flatItem it path).flatMap (fun fl => fl.flRule.citedSubs) = dischItem it
  | .line _ _ _, _ => by simp [flatItem, dischItem]
  | .sub a fa body, path => by
      have := flatItems_cited body (path ++ [a])
      simp only [flatItem, List.flatMap_cons, dischItem, this]
      rfl
theorem flatItems_cited : ∀ (its : List FItem) (path : List Nat),
    (flatItems its path).flatMap (fun fl => fl.flRule.citedSubs) = dischItems its
  | [], _ => by simp [flatItems, dischItems]
  | it :: its, path => by
      simp [flatItems, dischItems, List.flatMap_append, flatItem_cited it, flatItems_cited its]
end

/-- Every subproof is cited by some line. -/
def closedItems (its : List FItem) : Prop := ∀ r ∈ boxPairsItems its, r ∈ dischItems its

theorem allDischarged_closed {F : FitchProof} : allDischarged F = true ↔ closedItems F := by
  rw [allDischarged_iff, closedItems, ← subrefsItems_fst F [], ← flatItems_cited F []]
  simp [subrefs, flatten]

theorem closed_append {A B : List FItem} (hA : closedItems A) (hB : closedItems B) :
    closedItems (A ++ B) := by
  intro r hr
  rw [boxPairsItems_append, List.mem_append] at hr
  rw [dischItems_append, List.mem_append]
  rcases hr with hr | hr
  · exact Or.inl (hA r hr)
  · exact Or.inr (hB r hr)

theorem closed_line (n : Nat) (f : Fm) (r : FRule) : closedItems [.line n f r] := by
  simp [closedItems, boxPairsItems, boxPairsItem]

theorem closed_nil : closedItems [] := by simp [closedItems, boxPairsItems]

theorem closed_closeSub {a : Nat} {ψ : Fm} {b : List FItem} {c nxt : Nat} (h : closedItems b) :
    closedItems (closeSub a ψ b c nxt).1 := by
  unfold closeSub; split
  · exact h
  · exact closed_append h (closed_line _ _ _)

/-- A subproof closed by `closeSub`, followed by a line citing it. -/
theorem closed_sub_cited {a : Nat} {fa ψ : Fm} {b : List FItem} {c nxt : Nat} (h : closedItems b)
    {rest : List FItem} (hr : (a, (closeSub a ψ b c nxt).2.1) ∈ dischItems rest) :
    ∀ r ∈ boxPairsItem (.sub a fa (closeSub a ψ b c nxt).1),
      r ∈ dischItem (.sub a fa (closeSub a ψ b c nxt).1) ++ dischItems rest := by
  intro r hr'
  simp only [boxPairsItem, List.mem_cons] at hr'
  rcases hr' with rfl | hr'
  · rw [subLastLine_closeSub]; exact List.mem_append_right _ hr
  · exact List.mem_append_left _ (closed_closeSub h r hr')

theorem closeSub_tuple {a : Nat} {ψ : Fm} {b b' : List FItem} {c nxt l n' : Nat}
    (h : closeSub a ψ b c nxt = (b', l, n')) (hb : closedItems b) :
    closedItems b' ∧ ∀ fa, subLastLine a fa b' = l := by
  have e1 := closed_closeSub (a := a) (ψ := ψ) (c := c) (nxt := nxt) hb
  rw [h] at e1
  refine ⟨e1, fun fa => ?_⟩
  have e2 := subLastLine_closeSub a fa ψ b c nxt
  rw [h] at e2; exact e2

theorem closed_sub {a : Nat} {fa : Fm} {b : List FItem} (hb : closedItems b) {rest : List FItem}
    (hc : closedItems rest) (hr : (a, subLastLine a fa b) ∈ dischItems rest) :
    closedItems (.sub a fa b :: rest) := by
  intro r hr'
  simp only [boxPairsItems, boxPairsItem, List.cons_append, List.mem_cons, List.mem_append] at hr'
  simp only [dischItems, dischItem, List.mem_append]
  rcases hr' with rfl | hr' | hr'
  · exact Or.inr hr
  · exact Or.inl (hb r hr')
  · exact Or.inr (hc r hr')

theorem emit_closed (base : Nat) (G : Env) (nx cnt : Nat) (d : Deriv) :
    closedItems (emit base G nx cnt d).1 := by
  induction G, nx, cnt, d using emit.induct base
  all_goals first
    | (simp only [emit]; exact closed_nil)
    | (simp only [emit]; exact closed_line _ _ _)
    | (rename_i e1 i2 c2 nx2' cnt2' e2 ih1 ih2
       rw [e1] at ih1; rw [e2] at ih2
       simp only [emit, e1, e2]
       exact closed_append (closed_append ih1 ih2) (closed_line _ _ _))
    | (rename_i e1 ih1
       rw [e1] at ih1
       simp only [emit, e1]
       exact closed_append ih1 (closed_line _ _ _))
    | (rename_i e1 b1' l1 nx2' cs ih1
       rw [e1] at ih1
       obtain ⟨cb, sl⟩ := closeSub_tuple cs ih1
       simp only [emit, e1, cs]
       exact closed_sub cb (closed_line _ _ _)
         (by rw [sl]; simp [dischItems, dischItem, FRule.citedSubs]))
    | skip
  next G nx cnt φ d0 a1 f1 d1 a2 f2 d2 i0 c0 nx0 cnt0 e0 b1 cc1 nx1 cnt1 e1 b1' l1 nx1' cs1
      b2 cc2 nx2 cnt2 e2 b2' l2 nx2' cs2 ih0 ih1 ih2 =>
    rw [e0] at ih0; rw [e1] at ih1; rw [e2] at ih2
    obtain ⟨cb1, sl1⟩ := closeSub_tuple cs1 ih1
    obtain ⟨cb2, sl2⟩ := closeSub_tuple cs2 ih2
    simp only [emit, e0, e1, cs1, e2, cs2]
    refine closed_append ih0 (closed_sub cb1 (closed_sub cb2 (closed_line _ _ _) ?_) ?_)
    · rw [sl2]; simp [dischItems, dischItem, FRule.citedSubs]
    · rw [sl1]; simp [dischItems, dischItem, FRule.citedSubs]
  next G nx cnt φ d0 a f d1 i0 c0 nx0 cnt0 e0 f' b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih0 ih1 =>
    simp only [f'] at e1 ih1 cs
    rw [e0] at ih0; rw [e1] at ih1
    obtain ⟨cb, sl⟩ := closeSub_tuple cs ih1
    simp only [emit, e0, e1, cs]
    exact closed_append ih0 (closed_sub cb (closed_line _ _ _)
      (by rw [sl]; simp [dischItems, dischItem, FRule.citedSubs]))

theorem premLines_closed (G : Env) : closedItems (premLines G) := by
  induction G with
  | nil => exact closed_nil
  | cons e G ih =>
      have : premLines (e :: G) = [.line e.2.1 e.2.2 .premise] ++ premLines G := rfl
      rw [this]; exact closed_append (closed_line _ _ _) ih

theorem derivationToFitch_allDischarged (d : Deriv) : allDischarged (derivationToFitch d) = true :=
  allDischarged_closed.2 (closed_append (premLines_closed _) (emit_closed _ _ _ _ _))

/-! ## The two maps are mutually inverse on the normal forms -/

theorem viaTree_route {P : LemmonProof} {r : Route} {F : FitchProof} (h : viaTree P = .inr (r, F)) :
    r = .viaTree ∧ ∃ d, toDerivation P = .inr d ∧ F = derivationToFitch d := by
  unfold viaTree at h
  split at h
  · cases h
  · rename_i d hd
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, d, hd, h.2.symm⟩

/-- Whatever route the checked translation takes, its output is correct and discharges
every subproof. -/
theorem checked_output {P : LemmonProof} {r : Route} {F : FitchProof}
    (h : lemmonToFitchChecked P = .inr (r, F)) :
    lemmonCorrect P ∧ fitchCorrect F ∧ allDischarged F = true := by
  have tree : viaTree P = .inr (r, F) → lemmonCorrect P ∧ fitchCorrect F ∧ allDischarged F = true := by
    intro hv
    obtain ⟨-, d, hd, rfl⟩ := viaTree_route hv
    have hP : P ≠ [] ∧ lemmonCorrect P := by
      unfold toDerivation at hd
      split at hd
      · cases hd
      · rename_i hc; simp only [not_or, Decidable.not_not] at hc; exact hc
    obtain ⟨d', hd', ok, -⟩ := conjecture_26 hP.2 hP.1
    rw [hd] at hd'; cases hd'
    exact ⟨hP.2, ok, derivationToFitch_allDischarged d⟩
  unfold lemmonToFitchChecked at h
  split at h
  · rename_i F' hF'
    split at h
    · rename_i hc
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨(lemmonToFitchDirect_inr hF').1, hc, direct_allDischarged hF'⟩
    · exact tree h
  · exact tree h

/-- **The inverse theorem.** The checked translation takes its direct route from `P`
to `F` exactly when `F` is a correct Fitch proof whose every subproof is discharged and
`P` is its erasure. -/
theorem checked_direct_iff {P : LemmonProof} {F : FitchProof} :
    lemmonToFitchChecked P = .inr (.direct, F) ↔
      fitchCorrect F ∧ allDischarged F = true ∧ δ F = P := by
  constructor
  · intro h
    unfold lemmonToFitchChecked at h
    split at h
    · rename_i F' hF'
      split at h
      · rename_i hc
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨hc, direct_allDischarged hF', delta_direct hF'⟩
      · exact absurd (viaTree_route h).1 (by decide)
    · exact absurd (viaTree_route h).1 (by decide)
  · rintro ⟨hc, hd, rfl⟩
    have hdir := direct_delta hc.1 hd (theorem_4_forward hc)
    simp [lemmonToFitchChecked, hdir, hc]

/-- The checked translation inverts δ on correct Fitch proofs whose every subproof
is discharged. -/
theorem checked_delta {F : FitchProof} (hc : fitchCorrect F) (hd : allDischarged F = true) :
    lemmonToFitchChecked (δ F) = .inr (.direct, F) :=
  checked_direct_iff.2 ⟨hc, hd, rfl⟩

/-- δ inverts the checked translation wherever it takes the direct route. -/
theorem delta_checked {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchChecked P = .inr (.direct, F)) : δ F = P :=
  (checked_direct_iff.1 h).2.2

/-- **The pseudo-inverse law.** Translating, erasing, and translating again gives the first
translation, now by the direct route. -/
theorem checked_delta_checked {P : LemmonProof} {r : Route} {F : FitchProof}
    (h : lemmonToFitchChecked P = .inr (r, F)) : lemmonToFitchChecked (δ F) = .inr (.direct, F) :=
  have o := checked_output h
  checked_delta o.2.1 o.2.2

/-- A Lemmon proof is a direct source exactly when erasing its translation gives it back. -/
theorem direct_iff_fixed {P : LemmonProof} {F : FitchProof} {r : Route}
    (h : lemmonToFitchChecked P = .inr (r, F)) : r = .direct ↔ δ F = P := by
  constructor
  · rintro rfl; exact delta_checked h
  · intro e
    have := checked_delta_checked h
    rw [e, h] at this
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.1

/-- A correct Fitch proof is a translation exactly when every subproof is discharged. -/
theorem fixed_iff_discharged {F : FitchProof} (hc : fitchCorrect F) {r : Route} {F' : FitchProof}
    (h : lemmonToFitchChecked (δ F) = .inr (r, F')) : F' = F ↔ allDischarged F = true := by
  constructor
  · rintro rfl; exact (checked_output h).2.2
  · intro hd
    rw [checked_delta hc hd] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2.symm

/-! ## Two retractions -/

theorem delta_ne_nil {F : FitchProof} (ne : F ≠ []) : δ F ≠ [] := by
  intro h
  have := congrArg List.length (delta_keys F)
  rw [h] at this
  obtain ⟨it, its, rfl⟩ := List.exists_cons_of_ne_nil ne
  have hne := flatItem_ne_nil it []
  simp only [List.map_nil, List.length_nil, List.length_map] at this
  simp [flatten, flatItems] at this
  exact hne (List.eq_nil_of_length_eq_zero (by omega))

/-- **Erasing, then translating, is a retraction** of the nonempty correct Fitch proofs
onto those whose every subproof is discharged: it is defined on each, its value is such a
proof and is fixed, and it fixes every such proof. -/
theorem normalise_retraction {F : FitchProof} (hc : fitchCorrect F) (ne : F ≠ []) :
    ∃ r F', lemmonToFitchChecked (δ F) = .inr (r, F') ∧ fitchCorrect F' ∧
      allDischarged F' = true ∧ lemmonToFitchChecked (δ F') = .inr (.direct, F') ∧
      (allDischarged F = true → F' = F) := by
  obtain ⟨r, F', h, -, -⟩ := translation_total (theorem_4_forward hc) (delta_ne_nil ne)
  have o := checked_output h
  refine ⟨r, F', h, o.2.1, o.2.2, checked_delta_checked h, fun hd => ?_⟩
  rw [checked_delta hc hd] at h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
  exact h.2.symm

/-- **Translating, then erasing, is a retraction** of the nonempty correct Lemmon proofs
onto the direct sources: its value is erased from a translation that takes the
direct route, and it fixes every direct source. -/
theorem erase_translate_retraction {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ r F, lemmonToFitchChecked P = .inr (r, F) ∧
      lemmonToFitchChecked (δ F) = .inr (.direct, F) ∧ (r = .direct ↔ δ F = P) := by
  obtain ⟨r, F, h, -, -⟩ := translation_total corr ne
  exact ⟨r, F, h, checked_delta_checked h, direct_iff_fixed h⟩

/-! ## A translation satisfying both laws -/

theorem conclusion_delta (F : FitchProof) : conclusion (δ F) = fitchConclusion F := by
  have h := congrArg (List.map (fun k : Nat × Fm × Just => k.2.1)) (delta_keys F)
  have h2 : (δ F).map PLine.formula = (flatten F).map FLine.flFm := by
    simpa [List.map_map, Function.comp_def, pkey, fkey] using h
  unfold conclusion fitchConclusion
  rw [← List.getLast?_map, ← List.getLast?_map, h2]

open Classical in
/-- The **preimage translation**: the checked translation, except that on a source it
translates by the tree route it returns a correct Fitch proof erasing to the source, when
one exists. The definition chooses that proof; it is not an algorithm. -/
noncomputable def preimageTranslation (P : LemmonProof) : Option FitchProof :=
  match lemmonToFitchChecked P with
  | .inr (.direct, F) => some F
  | .inr (.viaTree, F) => if h : ∃ F', fitchCorrect F' ∧ δ F' = P then some (Classical.choose h) else some F
  | .inl _ => none

/-- The preimage translation returns a correct Fitch proof with the source's conclusion,
for every nonempty correct source. -/
theorem preimageTranslation_total {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ F, preimageTranslation P = some F ∧ fitchCorrect F ∧ fitchConclusion F = conclusion P := by
  obtain ⟨r, F, h, hc, hcon⟩ := translation_total corr ne
  cases r with
  | direct => exact ⟨F, by simp [preimageTranslation, h], hc, hcon⟩
  | viaTree =>
    by_cases ex : ∃ F', fitchCorrect F' ∧ δ F' = P
    · have sp := Classical.choose_spec ex
      refine ⟨_, by simp only [preimageTranslation, h]; exact dite_eq_left ex, sp.1, ?_⟩
      rw [← conclusion_delta, sp.2]
    · exact ⟨F, by simp only [preimageTranslation, h]; exact dite_eq_right ex, hc, hcon⟩

/-- **The outer law** for the preimage translation: T⁺ δ T⁺ = T⁺. -/
theorem preimage_delta_preimage {P : LemmonProof} {F : FitchProof}
    (h : preimageTranslation P = some F) : preimageTranslation (δ F) = some F := by
  unfold preimageTranslation at h
  split at h
  · rename_i F₀ hP
    simp only [Option.some.injEq] at h
    subst h
    rw [delta_checked hP]
    simp [preimageTranslation, hP]
  · rename_i F₀ hP
    by_cases ex : ∃ F', fitchCorrect F' ∧ δ F' = P
    · rw [dite_eq_left ex] at h
      simp only [Option.some.injEq] at h
      have sp := Classical.choose_spec ex
      rw [h] at sp
      rw [sp.2]
      simp only [preimageTranslation, hP]
      rw [dite_eq_left ex, h]
    · rw [dite_eq_right ex] at h
      simp only [Option.some.injEq] at h
      subst h
      simp [preimageTranslation, checked_delta_checked hP]
  · exact absurd h (by simp)

/-- **The inner law** for the preimage translation: δ T⁺ δ = δ on nonempty correct Fitch
proofs. -/
theorem delta_preimage_delta {F : FitchProof} (hc : fitchCorrect F) (ne : F ≠ []) :
    ∃ F', preimageTranslation (δ F) = some F' ∧ δ F' = δ F := by
  obtain ⟨r, F₀, h, -, -⟩ := translation_total (theorem_4_forward hc) (delta_ne_nil ne)
  cases r with
  | direct => exact ⟨F₀, by simp [preimageTranslation, h], delta_checked h⟩
  | viaTree =>
    have ex : ∃ F', fitchCorrect F' ∧ δ F' = δ F := ⟨F, hc, rfl⟩
    exact ⟨_, by simp only [preimageTranslation, h]; exact dite_eq_left ex, (Classical.choose_spec ex).2⟩

/-- The preimage translation agrees with the checked translation on every source that is
not the erasure of a correct Fitch proof, and on every source of the direct route. -/
theorem preimage_eq_checked {P : LemmonProof} {r : Route} {F : FitchProof}
    (h : lemmonToFitchChecked P = .inr (r, F))
    (hr : r = .direct ∨ ¬ ∃ F', fitchCorrect F' ∧ δ F' = P) :
    preimageTranslation P = some F := by
  cases r with
  | direct => simp [preimageTranslation, h]
  | viaTree =>
    rcases hr with hr | hr
    · exact absurd hr (by decide)
    · simp only [preimageTranslation, h]; exact dite_eq_right hr

/-- Where the preimage translation departs from the checked translation, it returns a
correct Fitch proof erasing to the source. -/
theorem preimage_erases {P : LemmonProof} {F₀ : FitchProof}
    (h : lemmonToFitchChecked P = .inr (.viaTree, F₀)) (ex : ∃ F', fitchCorrect F' ∧ δ F' = P) :
    ∃ F, preimageTranslation P = some F ∧ fitchCorrect F ∧ δ F = P := by
  have sp := Classical.choose_spec ex
  exact ⟨_, by simp only [preimageTranslation, h]; exact dite_eq_left ex, sp.1, sp.2⟩

/-! ## The examples -/

/-- Corollary 6 seen through the inverse theorem: the wide proof leaves its subproof
undischarged, so the round trip replaces it by the narrow proof, which is a fixed point. -/
theorem cor6_normal_form :
    allDischarged cor6Wide = false ∧ allDischarged cor6Narrow = true ∧
    lemmonToFitchChecked (δ cor6Wide) = .inr (.direct, cor6Narrow) ∧
    lemmonToFitchChecked (δ cor6Narrow) = .inr (.direct, cor6Narrow) := by
  decide +kernel

/-- The pseudo-inverse law on Example 11: the tree route's output is a fixed point,
although erasing it does not give Example 11 back. -/
theorem ex11_pseudo_inverse :
    lemmonToFitchChecked ex11 = .inr (.viaTree, ex11Tree) ∧ δ ex11Tree ≠ ex11 ∧
    lemmonToFitchChecked (δ ex11Tree) = .inr (.direct, ex11Tree) := by
  decide +kernel

/-- The other law, δ T δ = δ, fails: the erasure of this correct Fitch proof is not a
direct source, and the tree route drops the undischarged assumption. -/
theorem delta_checked_delta_fails :
    fitchCorrect premMidImage ∧ δ premMidImage = premMid ∧
    lemmonToFitchChecked premMid = .inr (.viaTree, premMidTree) ∧ δ premMidTree ≠ premMid := by
  decide +kernel

/-- The preimage translation repairs that failure: on `premMid` it returns a correct
Fitch proof erasing to `premMid`, so not the tree route's `premMidTree`. -/
theorem preimage_premMid :
    ∃ F, preimageTranslation premMid = some F ∧ fitchCorrect F ∧ δ F = premMid ∧ F ≠ premMidTree := by
  obtain ⟨hc, hδ, -, hne⟩ := delta_checked_delta_fails
  obtain ⟨F, h, e⟩ := delta_preimage_delta hc (by decide)
  rw [hδ] at h e
  have hcF : fitchCorrect F := by
    obtain ⟨F', h', hc', -⟩ :=
      preimageTranslation_total (hδ ▸ theorem_4_forward hc) (by decide : premMid ≠ [])
    rw [h] at h'
    simp only [Option.some.injEq] at h'
    subst h'
    exact hc'
  refine ⟨F, h, hcF, e, ?_⟩
  rintro rfl
  exact hne e

end LF
