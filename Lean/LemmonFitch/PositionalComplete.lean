/-
Port of LF_Positional_Complete.thy: when the undischarged assumptions of a
correct Lemmon proof come first, the direct translation succeeds exactly when
the proof has a positional image.
-/
import LemmonFitch.UnfoldingCost

namespace LF

/-! ## Scope paths in a well-formed Fitch proof -/

theorem prefix_comparable {xs ys zs : List Nat} (h1 : xs <+: zs) (h2 : ys <+: zs) :
    xs <+: ys ∨ ys <+: xs := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  rw [← hv] at hu
  rcases List.append_eq_append_iff.1 hu with ⟨w, h, -⟩ | ⟨w, h, -⟩
  · exact Or.inl ⟨w, h.symm⟩
  · exact Or.inr ⟨w, h.symm⟩

/-- Each head on a line's scope path opens a subproof whose path, extended by the
head, is a prefix of the line's path. -/
theorem scope_head {F : FitchProof} {fl : FLine} {b : Nat} (wf : fitchWF F)
    (hfl : fl ∈ flatten F) (hb : b ∈ fl.flScope) :
    ∃ s q f, (s, q) ∈ subs F ∧ s.a = b ∧ q ++ [b] <+: fl.flScope ∧
      (⟨b, f, .assume, q ++ [b]⟩ : FLine) ∈ flatten F := by
  obtain ⟨s, q, hs, ha, hm⟩ := scope_mem_sub_items F [] hfl hb (by simp)
  have pre := flatSub_scope hm
  obtain ⟨⟨f, hf⟩, -⟩ := subrefs_lines wf (subs_subrefs_proof hs)
  rw [ha] at pre hf
  exact ⟨s, q, f, hs, ha, pre, hf⟩

/-- Along a scope path the heads increase: a head that the citing line's path adds
to the cited line's path is larger than every head the two share. -/
theorem scope_prefix_less {F : FitchProof} {fm fn : FLine} {a b : Nat} (wf : fitchWF F)
    (hfm : fm ∈ flatten F) (hfn : fn ∈ flatten F) (pre : fm.flScope <+: fn.flScope)
    (ha : a ∈ fm.flScope) (hb : b ∈ fn.flScope) (nb : b ∉ fm.flScope) : a < b := by
  obtain ⟨sa, qa, -, hsa, hsaa, preA, -⟩ := scope_head wf hfm ha
  obtain ⟨-, qb, fb, -, -, preB, hB⟩ := scope_head wf hfn hb
  rcases prefix_comparable (preA.trans pre) preB with h | h
  · have span := (subs_span wf hsa hB).1 (by rw [hsaa]; exact h)
    have hle : sa.a ≤ b := span.1
    have ne : a ≠ b := fun e => nb (e ▸ ha)
    omega
  · exact absurd (preA.subset (h.subset (by simp))) nb

/-! ## The boxes of a source in a positional image -/

theorem box_line {P : LemmonProof} {a c : Nat} (h : (a, c) ∈ boxesOf P) :
    ∃ l ∈ P, l.justification ≠ .assumption ∧ (a, c) ∈ l.justification.dischargePairs := by
  obtain ⟨l, hl, d⟩ := boxesOf_source h
  refine ⟨l, hl, fun e => ?_, d⟩
  rw [e] at d
  simp [Just.dischargePairs] at d

theorem box_sub {G : FitchProof} {P : LemmonProof} {a c : Nat} (wf : fitchWF G)
    (img : fitchImage G P) (h : (a, c) ∈ boxesOf P) :
    ∃ s q, (s, q) ∈ subs G ∧ s.a = a ∧ s.last = c := by
  obtain ⟨l, hl, jl, d⟩ := box_line h
  exact image_subproof wf img hl jl d

/-- A line lies in the subproof of a box exactly when its number lies in the box. -/
theorem box_scope_iff {G : FitchProof} {P : LemmonProof} {a c : Nat} {fl : FLine}
    (wf : fitchWF G) (img : fitchImage G P) (box : (a, c) ∈ boxesOf P)
    (hfl : fl ∈ flatten G) : a ∈ fl.flScope ↔ a ≤ fl.flNum ∧ fl.flNum ≤ c := by
  obtain ⟨s, q, hs, ha, hc⟩ := box_sub wf img box
  have span := subs_span wf hs hfl
  rw [ha, hc] at span
  rw [← span]
  constructor
  · intro hm
    obtain ⟨s', q', h1, h2, h3⟩ := scope_mem_sub_items G [] hfl hm (by simp)
    obtain ⟨rfl, rfl⟩ := subs_unique_proof (fitchWF_nodup wf) hs h1 (by rw [ha, h2])
    have := flatSub_scope h3
    rwa [ha] at this
  · intro pre
    exact pre.subset (by simp)

/-- So the boxes a line sits inside, as the direct translation computes them, are
the discharged heads on its scope path in the image. -/
theorem boxPath_scope {G : FitchProof} {P : LemmonProof} {fl : FLine} (wf : fitchWF G)
    (img : fitchImage G P) (hfl : fl ∈ flatten G) :
    boxPath P fl.flNum
      = (isort ((boxesOf P).map Prod.fst)).filter (fun x => decide (x ∈ fl.flScope)) := by
  have e : ((boxesOf P).filter
        (fun ac => decide (ac.1 ≤ fl.flNum) && decide (fl.flNum ≤ ac.2))).map Prod.fst
      = ((boxesOf P).map Prod.fst).filter (fun x => decide (x ∈ fl.flScope)) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    rintro ⟨a, c⟩ hac
    have := box_scope_iff wf img hac hfl
    simp [Function.comp, this]
  unfold boxPath
  rw [e]
  apply sorted_perm_eq (sorted_isort _) ((sorted_isort _).sublist List.filter_sublist)
  exact (isort_perm _).trans ((isort_perm _).filter _).symm

theorem filter_sorted_prefix {A C : Nat → Prop} [DecidablePred A] [DecidablePred C]
    (sub : ∀ x, A x → C x) (lt : ∀ a b, A a → C b → ¬ A b → a < b) :
    ∀ {H : List Nat}, H.Pairwise (· ≤ ·) →
      H.filter (fun x => decide (A x)) <+: H.filter (fun x => decide (C x))
  | [], _ => by simp
  | h :: H, hs => by
      rw [List.pairwise_cons] at hs
      obtain ⟨t, ht⟩ := filter_sorted_prefix sub lt hs.2
      by_cases hA : A h
      · simp only [List.filter_cons, hA, sub h hA, decide_true, ↓reduceIte]
        exact ⟨t, by simp [ht]⟩
      · by_cases hC : C h
        · have : H.filter (fun x => decide (A x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx hAx
            have := lt x h (by simpa using hAx) hC hA
            have := hs.1 x hx
            omega
          simp only [List.filter_cons, hA, decide_false, this]
          simp
        · simp only [List.filter_cons, hA, hC, decide_false]
          exact ⟨t, by simpa using ht⟩

/-! ## Each test of the direct translation but the premise tests is necessary -/

section
variable {G : FitchProof} {P : LemmonProof}

theorem image_boxOrderError (wf : fitchWF G) (img : fitchImage G P) :
    boxOrderError P = none := by
  have : (boxesOf P).filter (fun ac => decide (ac.2 < ac.1)) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨a, c⟩ hac
    obtain ⟨l, hl, jl, d⟩ := box_line hac
    have := image_subproof_ordered wf img hl jl d
    simp only [decide_eq_true_eq]
    omega
  unfold boxOrderError
  rw [this]

theorem image_boxHeadError (wf : fitchWF G) (img : fitchImage G P) :
    boxHeadError P = none := by
  have : ((boxesOf P).flatMap (fun x => (boxesOf P).map (fun y => (x, y)))).filter
      (fun xy => decide (xy.1.1 = xy.2.1) && decide (xy.1.2 ≠ xy.2.2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro xy hxy
    simp only [List.mem_flatMap, List.mem_map] at hxy
    obtain ⟨⟨a, c⟩, h1, ⟨b, d⟩, h2, rfl⟩ := hxy
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hcd⟩ := h
    subst hab
    obtain ⟨s, q, hs, ha, hc⟩ := box_sub wf img h1
    obtain ⟨s', q', hs', ha', hc'⟩ := box_sub wf img h2
    obtain ⟨rfl, -⟩ := subs_unique_proof (fitchWF_nodup wf) hs hs' (by rw [ha, ha'])
    exact hcd (hc.symm.trans hc')
  unfold boxHeadError
  rw [this]

theorem image_nestingError (wf : fitchWF G) (img : fitchImage G P) :
    nestingError P = none := by
  have : (boxesOf P).filter (fun ac => (boxesOf P).any (overlapping ac)) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨a, c⟩ h1 h
    rw [List.any_eq_true] at h
    obtain ⟨⟨b, d⟩, h2, ov⟩ := h
    simp only [overlapping, Bool.and_eq_true, decide_eq_true_eq] at ov
    obtain ⟨l1, hl1, j1, d1⟩ := box_line h1
    obtain ⟨l2, hl2, j2, d2⟩ := box_line h2
    exact crossing_no_image wf img hl1 j1 d1 hl2 j2 d2 ov.1.1 ov.1.2 (Nat.le_of_lt ov.2)
  unfold nestingError
  rw [this]

theorem badCitations_nil
    (h : ∀ l ∈ P, ∀ m ∈ l.justification.toFitch.citedLines,
      boxPath P m <+: boxPath P l.lineNumber) : badCitations P = [] := by
  unfold badCitations
  rw [List.flatten_eq_nil_iff]
  intro xs hxs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hxs
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro m hm
  simp [List.isPrefixOf_iff_prefix, h l hl m hm]

theorem image_scopeError (wf : fitchWF G) (img : fitchImage G P) :
    scopeError P = none := by
  have : badCitations P = [] := by
    apply badCitations_nil
    intro l hl m hm
    obtain ⟨fl, hfl, lm⟩ := img.1 l hl
    have jl : l.justification ≠ .assumption := by
      intro e; rw [e] at hm; simp [Just.toFitch, FRule.citedLines] at hm
    have r := ruleMatches_not_assumption jl lm.2.2
    obtain ⟨-, fm, fnd, pre⟩ := proposition_20 wf hfl (by rw [r]; exact hm)
    obtain ⟨hmm, hfm⟩ := findFL_some fnd
    have e1 := boxPath_scope wf img hfm
    have e2 := boxPath_scope wf img hfl
    rw [hmm] at e1
    rw [lm.1] at e2
    rw [e1, e2]
    exact filter_sorted_prefix (fun x hx => pre.subset hx)
      (fun a b ha hb nb => scope_prefix_less wf hfm hfl pre ha hb nb) (sorted_isort _)
  unfold scopeError
  rw [this]

theorem badSubCitations_nil
    (h : ∀ l ∈ P, ∀ ac ∈ l.justification.dischargePairs,
      boxPath P l.lineNumber = subLevel P ac) : badSubCitations P = [] := by
  unfold badSubCitations
  rw [List.flatten_eq_nil_iff]
  intro xs hxs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hxs
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro ac hac
  simp [h l hl ac hac]

theorem image_subScopeError (corr : lemmonCorrect P) (wf : fitchWF G) (img : fitchImage G P) :
    subScopeError P = none := by
  have : badSubCitations P = [] := by
    apply badSubCitations_nil
    rintro l hl ⟨a, c⟩ d
    have jl : l.justification ≠ .assumption := by
      intro e; rw [e] at d; simp [Just.dischargePairs] at d
    obtain ⟨fl, hfl, lm⟩ := img.1 l hl
    have r := ruleMatches_not_assumption jl lm.2.2
    have sr := citationOK_subs wf hfl (s := (a, c)) (by rw [r, citedSubs_toFitch]; exact d)
    obtain ⟨⟨f, hf⟩, -⟩ := subrefs_lines wf sr
    have box : (a, c) ∈ boxesOf P :=
      List.mem_flatten.2 ⟨_, List.mem_map_of_mem hl, d⟩
    have earlier := (dischargePairs_earlier corr hl d).2
    have na : a ∉ fl.flScope := by
      rw [box_scope_iff wf img box hfl, lm.1]
      simp only at earlier
      omega
    have e1 : boxPath P a
        = (isort ((boxesOf P).map Prod.fst)).filter
            (fun x => decide (x ∈ fl.flScope ++ [a])) := boxPath_scope wf img hf
    have e2 := boxPath_scope wf img hfl
    rw [lm.1] at e2
    rw [e2, subLevel]
    simp only
    rw [e1, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x = a
    · subst hx; simp [na]
    · simp [hx]
  unfold subScopeError
  rw [this]

/-- Every positional image passes the direct translation's tests other than the two
on undischarged assumptions. -/
theorem image_passes_box_tests (corr : lemmonCorrect P) (wf : fitchWF G)
    (pos : positionalImage G P) :
    boxOrderError P = none ∧ boxHeadError P = none ∧ nestingError P = none ∧
      scopeError P = none ∧ subScopeError P = none := by
  have img := positionalImage_fitchImage pos
  exact ⟨image_boxOrderError wf img, image_boxHeadError wf img, image_nestingError wf img,
    image_scopeError wf img, image_subScopeError corr wf img⟩

end

/-! ## The premise tests -/

/-- If the undischarged assumptions come first, no box contains one of them. -/
theorem premiseError_from_order {P : LemmonProof} (corr : lemmonCorrect P)
    (po : premiseOrderError P = none) : premiseError P = none := by
  have : P.filter (fun l => l.justification == .assumption &&
      !(dischargedAssumps P).contains l.lineNumber &&
      !(boxPath P l.lineNumber).isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl h
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨ja, nd⟩, bp⟩ := h
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa using bp)
    obtain ⟨c, box, xl, -⟩ := mem_boxPath.1 hx
    obtain ⟨la, hla, nla⟩ := (boxesOf_lines corr box).1
    have nd' : l.lineNumber ∉ dischargedAssumps P := by simpa using nd
    have pl : isPremiseLine P l = true := by
      simp [isPremiseLine, ja, nd']
    have npla : isPremiseLine P la = false := by
      have : x ∈ dischargedAssumps P := List.mem_map_of_mem (f := Prod.fst) box
      simp [isPremiseLine, nla, this]
    have lt : l ∈ P.takeWhile (isPremiseLine P) := by
      have := List.takeWhile_append_dropWhile (p := isPremiseLine P) (l := P)
      rw [← this] at hl
      rcases List.mem_append.1 hl with h | h
      · exact h
      · have := premiseOrderError_none po l h; rw [pl] at this; contradiction
    have ld : la ∈ P.dropWhile (isPremiseLine P) := by
      have := List.takeWhile_append_dropWhile (p := isPremiseLine P) (l := P)
      rw [← this] at hla
      rcases List.mem_append.1 hla with h | h
      · have := prop_of_mem_takeWhile h; rw [npla] at this; contradiction
      · exact h
    have srt := corr.1
    rw [← List.takeWhile_append_dropWhile (p := isPremiseLine P) (l := P), List.map_append,
      List.pairwise_append] at srt
    have := srt.2.2 _ (List.mem_map_of_mem lt) _ (List.mem_map_of_mem ld)
    omega
  unfold premiseError
  rw [this]

/-! ## Completeness -/

theorem direct_complete {P : LemmonProof} {G : FitchProof} (corr : lemmonCorrect P)
    (po : premiseOrderError P = none) (wf : fitchWF G) (pos : positionalImage G P) :
    lemmonToFitchDirect P = .inr (buildItems (boxesOf P) P) := by
  have img := positionalImage_fitchImage pos
  simp [lemmonToFitchDirect, corr, image_boxOrderError wf img, image_boxHeadError wf img,
    image_nestingError wf img, premiseError_from_order corr po, image_scopeError wf img,
    image_subScopeError corr wf img, po]

theorem positional_image_iff_direct {P : LemmonProof} (corr : lemmonCorrect P)
    (po : premiseOrderError P = none) :
    (∃ G, fitchWF G ∧ positionalImage G P) ↔ ∃ F, lemmonToFitchDirect P = .inr F := by
  constructor
  · rintro ⟨G, wf, pos⟩
    exact ⟨_, direct_complete corr po wf pos⟩
  · rintro ⟨F, h⟩
    exact ⟨F, lemmonToFitchDirect_fitchWF h, direct_positionalImage h⟩

end LF
