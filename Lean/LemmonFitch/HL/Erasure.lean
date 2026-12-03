/-
Port of LF_HLW_Erasure.thy, part 1: what the erasure δH makes of an emitted Fitch proof —
the flattened shape, canonical order, dependency closure, and structural correctness.
Isabelle's `sorted_wrt (<)` is `List.Pairwise (· < ·)`.
-/
import LemmonFitch.HL.Fresh
import LemmonFitch.HL.Theorem10

namespace LF
open HlLine

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ite_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by simp [h]

/-! ## The erasure preserves the flattened shape -/

theorem hlFlattenFitch_numbers : ∀ F : HlFitchProof, (hlFlattenFitch F).map (·.1) = hlFitchLineNumbers F
  | [] => rfl
  | .line n p r :: F => by simp [hlFlattenFitch_numbers F]
  | .sub a p body :: F => by simp [hlFlattenFitch_numbers body, hlFlattenFitch_numbers F]

theorem hlFitchToLemmonFrom_lines : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (hlFitchToLemmonFrom env ls).2.map (fun l => (l.hlLineNumber, l.hlJustification)) =
      ls.map fun t => (t.1, hlToLemmonRule t.2.2)
  | _, [] => rfl
  | env, (n, p, r) :: ls => by simp [hlFitchToLemmonFrom, hlFitchToLemmonFrom_lines _ ls]

theorem hlFitchToLemmonFrom_numbers (env : List (Int × ISet)) (ls : List HlFlatLine) :
    (hlFitchToLemmonFrom env ls).2.map hlLineNumber = ls.map (·.1) := by
  have := congrArg (List.map Prod.fst) (hlFitchToLemmonFrom_lines env ls)
  simpa [List.map_map, Function.comp_def] using this

theorem hlFitchToLemmonFrom_justifications (env : List (Int × ISet)) (ls : List HlFlatLine) :
    (hlFitchToLemmonFrom env ls).2.map hlJustification = ls.map fun t => hlToLemmonRule t.2.2 := by
  have := congrArg (List.map Prod.snd) (hlFitchToLemmonFrom_lines env ls)
  simpa [List.map_map, Function.comp_def] using this

theorem hlFitchToLemmon_numbers (F : HlFitchProof) : (δH F).map hlLineNumber = hlFitchLineNumbers F := by
  rw [hlFitchToLemmon, hlFitchToLemmonFrom_numbers, hlFlattenFitch_numbers]

theorem hlFitchToLemmon_justifications (F : HlFitchProof) :
    (δH F).map hlJustification = (hlFlattenFitch F).map fun t => hlToLemmonRule t.2.2 :=
  hlFitchToLemmonFrom_justifications _ _

/-! ## Canonical order

The erasure renumbers nothing, so the emitter's allocation invariant is already the
Lemmon-side order condition. -/

theorem hlFitchToLemmon_canonicalOrder {F : HlFitchProof} (pos : ∀ n ∈ hlFitchLineNumbers F, 0 < n)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) : hlCanonicalOrder (δH F) := by
  unfold hlCanonicalOrder; rw [hlFitchToLemmon_numbers]; exact ⟨pos, sorted⟩

theorem hlClassifiedDerivationToFitch_canonicalOrder (d : HlDerivation) :
    hlCanonicalOrder (δH (hlDerivationToFitch (hlClassifyAssumptions [] d))) :=
  hlFitchToLemmon_canonicalOrder (hlDerivationToFitch_positive_sorted _).1
    (hlDerivationToFitch_positive_sorted _).2

/-! ## Dependency closure

Every dependency set the erasure computes bottoms out at the `{self}` of a premise or assumption
line. -/

theorem hlDependencyLookup_subset {A : Int → Prop} : ∀ {env : List (Int × ISet)},
    (∀ q ∈ env, ∀ x ∈ q.2, A x) → ∀ n, ∀ x ∈ hlDependencyLookup env n, A x
  | [], _, _, x, hx => absurd hx (ISet.not_mem_empty x)
  | (m, G) :: env, h, n, x, hx => by
      simp only [hlDependencyLookup] at hx
      split at hx
      · exact h (m, G) List.mem_cons_self x hx
      · exact hlDependencyLookup_subset (fun q hq => h q (List.mem_cons_of_mem _ hq)) n x hx

theorem hlFitchDependenciesOf_subset {A : Int → Prop} {look : Int → ISet} {r : HlFRule} {s : Int}
    (look_ok : ∀ n, ∀ x ∈ look n, A x) (self : r = .premise ∨ r = .assume → A s) :
    ∀ x ∈ hlFitchDependenciesOf look r s, A x := by
  intro x hx
  unfold hlFitchDependenciesOf at hx
  split at hx
  · exact self (.inl rfl) |> fun h => (ISet.mem_single.1 hx) ▸ h
  · exact self (.inr rfl) |> fun h => (ISet.mem_single.1 hx) ▸ h
  all_goals simp only [ISet.mem_erase, ISet.mem_union, ISet.mem_sUnion, List.mem_map] at hx
  all_goals first
    | exact look_ok _ x hx.1
    | (obtain ⟨_, ⟨m, -, rfl⟩, hx⟩ := hx; exact look_ok m x hx)
    | (rcases hx with (hx | hx) | hx
       · exact look_ok _ x hx
       · exact look_ok _ x hx.1
       · exact look_ok _ x hx.1)
    | (rcases hx with hx | hx
       · exact look_ok _ x hx
       · exact look_ok _ x hx.1)

theorem hlFitchToLemmonFrom_dependencies {A : Int → Prop} : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (∀ q ∈ env, ∀ x ∈ q.2, A x) → (∀ t ∈ ls, t.2.2 = .premise ∨ t.2.2 = .assume → A t.1) →
    (∀ l ∈ (hlFitchToLemmonFrom env ls).2, ∀ x ∈ l.hlReferences, A x) ∧
      (∀ q ∈ (hlFitchToLemmonFrom env ls).1, ∀ x ∈ q.2, A x)
  | env, [], he, _ => ⟨by simp [hlFitchToLemmonFrom], he⟩
  | env, (n, p, r) :: ls, he, hl => by
      have G := hlFitchDependenciesOf_subset (r := r) (s := n) (hlDependencyLookup_subset he)
        (hl (n, p, r) List.mem_cons_self)
      have ih := hlFitchToLemmonFrom_dependencies ((n, hlFitchDependenciesOf (hlDependencyLookup env) r n) :: env) ls
        (fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact G
          · exact he q hq)
        (fun t ht => hl t (List.mem_cons_of_mem _ ht))
      simp only [hlFitchToLemmonFrom, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨G, ih.1⟩, ih.2⟩

theorem hlToLemmonRule_assumption_iff {r : HlFRule} :
    hlToLemmonRule r = .assumption ↔ r = .premise ∨ r = .assume := by
  cases r <;> simp [hlToLemmonRule] <;> (try rename_i q; try obtain ⟨_, _⟩ := q) <;> simp [hlToLemmonRule]
    <;> (try rename_i q q'; try obtain ⟨_, _⟩ := q; try obtain ⟨_, _⟩ := q') <;> simp [hlToLemmonRule]

theorem hlFitchToLemmon_dependencyClosed (F : HlFitchProof) : hlDependencyClosed (δH F) = true := by
  let A : Int → Prop := fun x => ∃ t ∈ hlFlattenFitch F, t.1 = x ∧ (t.2.2 = .premise ∨ t.2.2 = .assume)
  have D := hlFitchToLemmonFrom_dependencies (A := A) [] (hlFlattenFitch F) (by simp)
    (fun t ht h => ⟨t, ht, rfl, h⟩)
  have L := hlFitchToLemmonFrom_lines [] (hlFlattenFitch F)
  simp only [hlDependencyClosed, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro l hl x hx
  obtain ⟨t, ht, rfl, ha⟩ := D.1 l hl x hx
  have : (t.1, hlToLemmonRule t.2.2) ∈ (δH F).map fun l => (l.hlLineNumber, l.hlJustification) := by
    rw [hlFitchToLemmon, L]; exact List.mem_map_of_mem ht
  obtain ⟨a, ha', e⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at e
  exact ⟨a, ha', by rw [e.2]; exact hlToLemmonRule_assumption_iff.2 ha, e.1⟩

/-! ## Citations point backwards

The Lemmon justification of an erased line cites the ordinary lines the Fitch rule cited,
together with both endpoints of each discharge pair. -/

theorem hlCitedLines_toLemmonRule {r : HlFRule} {m : Int} :
    m ∈ hlCitedLines (hlToLemmonRule r) ↔
      m ∈ hlFitchCitedLines r ∨ ∃ q ∈ hlFitchCitedSubs r, m = q.1 ∨ m = q.2 := by
  cases r with
  | cp q | raa q => obtain ⟨a, c⟩ := q; simp [hlToLemmonRule, hlCitedLines, hlFitchCitedLines, hlFitchCitedSubs]
  | existsE n q => obtain ⟨a, c⟩ := q; simp [hlToLemmonRule, hlCitedLines, hlFitchCitedLines, hlFitchCitedSubs]
  | orE n q q' =>
      obtain ⟨a, c⟩ := q; obtain ⟨a', c'⟩ := q'
      simp [hlToLemmonRule, hlCitedLines, hlFitchCitedLines, hlFitchCitedSubs]; omega
  | _ => simp [hlToLemmonRule, hlCitedLines, hlFitchCitedLines, hlFitchCitedSubs]

/-- Only strict sortedness of the emitted line numbers is needed: everything a line may cite
comes from the ambient visible set or from a preceding item, and both lie below it. -/
theorem hlFitchNestingFrom_backwards : ∀ (F : HlFitchProof) {d : Nat} {v : ISet} {b : List HlSubref},
    hlFitchNestingFrom d v b F = true → (hlFitchLineNumbers F).Pairwise (· < ·) →
    (∀ m ∈ v, ∀ k ∈ hlFitchLineNumbers F, m < k) →
    (∀ q ∈ b, ∀ k ∈ hlFitchLineNumbers F, q.1 < k ∧ q.2 < k) →
    ∀ t ∈ hlFlattenFitch F, ∀ m ∈ hlCitedLines (hlToLemmonRule t.2.2), m < t.1
  | [], _, _, _, _, _, _, _, t, ht, _, _ => by simp [hlFlattenFitch] at ht
  | .line n p r :: rest, d, v, b, h, so, hv, hb, t, ht, m, hm => by
      rw [hlNesting_line] at h
      simp only [hlFitchLineNumbers_line, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at so hv hb
      simp only [hlFlattenFitch_line, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rcases hlCitedLines_toLemmonRule.1 hm with hm | ⟨q, hq, e⟩
        · exact (hv m (h.1.2.2.1 m hm)).1
        · have := (hb q (h.1.2.2.2 q hq)).1
          rcases e with rfl | rfl
          · exact this.1
          · exact this.2
      · exact hlFitchNestingFrom_backwards rest h.2 so.2
          (fun x hx k hk => by
            rcases ISet.mem_insert.1 hx with rfl | hx
            · exact so.1 k hk
            · exact (hv x hx).2 k hk)
          (fun q hq k hk => (hb q hq).2 k hk) t ht m hm
  | .sub a p body :: rest, d, v, b, h, so, hv, hb, t, ht, m, hm => by
      rw [hlNesting_sub] at h
      simp only [hlFitchLineNumbers_sub, List.pairwise_cons, List.pairwise_append, List.mem_append,
        List.mem_cons, forall_eq_or_imp] at so hv hb
      have aB : ∀ k ∈ hlFitchLineNumbers body, a < k := fun k hk => so.1 k (.inl hk)
      have aR : ∀ k ∈ hlFitchLineNumbers rest, a < k := fun k hk => so.1 k (.inr hk)
      simp only [hlFlattenFitch_sub, List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · simp [hlToLemmonRule, hlCitedLines] at hm
      · exact hlFitchNestingFrom_backwards body h.1.2 so.2.1
          (fun x hx k hk => by
            rcases ISet.mem_insert.1 hx with rfl | hx
            · exact aB k hk
            · exact (hv x hx).2 k (.inl hk))
          (fun q hq => by simp at hq) t ht m hm
      · have last : ∀ k ∈ hlFitchLineNumbers rest, hlSubLastLine a body < k := by
          intro k hk
          rcases List.mem_cons.1 (hlSubLastLine_mem a body) with e | e
          · rw [e]; exact aR k hk
          · exact so.2.2.2 _ e k hk
        exact hlFitchNestingFrom_backwards rest h.2 so.2.2.1
          (fun x hx k hk => (hv x hx).2 k (.inr hk))
          (fun q hq k hk => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨aR k hk, last k hk⟩
            · exact (hb q hq).2 k (.inr hk)) t ht m hm

/-! ## Structural correctness of the erased proof -/

theorem hlFitchToLemmon_pairs_mem {F : HlFitchProof} {l : HlLine} (hl : l ∈ δH F) :
    ∃ t ∈ hlFlattenFitch F, l.hlLineNumber = t.1 ∧ l.hlJustification = hlToLemmonRule t.2.2 := by
  have : (l.hlLineNumber, l.hlJustification) ∈ (hlFlattenFitch F).map fun t => (t.1, hlToLemmonRule t.2.2) := by
    rw [← hlFitchToLemmonFrom_lines]; exact List.mem_map_of_mem hl
  obtain ⟨t, ht, e⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at e
  exact ⟨t, ht, e.1.symm, e.2.symm⟩

theorem hlFitchToLemmon_backwards {F : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) :
    ∀ l ∈ δH F, ∀ m ∈ hlCitedLines l.hlJustification, m < l.hlLineNumber := by
  intro l hl m hm
  obtain ⟨t, ht, e1, e2⟩ := hlFitchToLemmon_pairs_mem hl
  rw [e1]; rw [e2] at hm
  exact hlFitchNestingFrom_backwards F nest sorted (by simp) (by simp) t ht m hm

theorem sorted_wrt_less_distinct {xs : List Int} (h : xs.Pairwise (· < ·)) : xs.Nodup :=
  h.imp Int.ne_of_lt

theorem distinct_map_filter_length {α β : Type} [DecidableEq β] {f : α → β} :
    ∀ {xs : List α} {x : α}, (xs.map f).Nodup → x ∈ xs → (xs.filter fun y => f y = f x).length = 1
  | y :: xs, x, nd, hx => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nd
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2 fun z hz => by
          simpa using fun e => nd.1 z hz e]
        rfl
      · rw [List.filter_cons_of_neg (by simpa using fun e => nd.1 x hx e.symm)]
        exact distinct_map_filter_length nd.2 hx

theorem hlFitchToLemmon_structureOK {F : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) : ∀ l ∈ δH F, hlStructureOK (δH F) l = true := by
  intro l hl
  have nd : ((δH F).map hlLineNumber).Nodup := by
    rw [hlFitchToLemmon_numbers]; exact sorted_wrt_less_distinct sorted
  simp only [hlStructureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨by simpa using distinct_map_filter_length nd hl, hlFitchToLemmon_backwards nest sorted l hl⟩

/-! ## The erasure's environment agrees with the proof it builds

`hlFitchDependenciesOf` consults its lookup only at the lines the rule cites. -/

theorem hlFitchDependenciesOf_cong {look look' : Int → ISet} {r : HlFRule} (s : Int)
    (h : ∀ m ∈ hlCitedLines (hlToLemmonRule r), look m = look' m) :
    hlFitchDependenciesOf look r s = hlFitchDependenciesOf look' r s := by
  cases r with
  | premise | assume => rfl
  | cp q | raa q =>
      obtain ⟨a, c⟩ := q
      simp only [hlFitchDependenciesOf]
      rw [h c (by simp [hlToLemmonRule, hlCitedLines])]
  | existsE n q =>
      obtain ⟨a, c⟩ := q
      simp only [hlFitchDependenciesOf]
      rw [h n (by simp [hlToLemmonRule, hlCitedLines]), h c (by simp [hlToLemmonRule, hlCitedLines])]
  | orE n q q' =>
      obtain ⟨a, c⟩ := q; obtain ⟨a', c'⟩ := q'
      simp only [hlFitchDependenciesOf]
      rw [h n (by simp [hlToLemmonRule, hlCitedLines]), h c (by simp [hlToLemmonRule, hlCitedLines]),
        h c' (by simp [hlToLemmonRule, hlCitedLines])]
  | _ =>
      simp only [hlFitchDependenciesOf]
      congr 1
      all_goals (apply List.map_congr_left; intro m hm; exact h m (hlCitedLines_toLemmonRule.2 (.inl hm)))

theorem hlDependencyLookup_append_miss {m : Int} : ∀ {xs : List (Int × ISet)} (ys : List (Int × ISet)),
    (∀ q ∈ xs, q.1 ≠ m) → hlDependencyLookup (xs ++ ys) m = hlDependencyLookup ys m
  | [], _, _ => rfl
  | (k, G) :: xs, ys, h => by
      simp only [List.cons_append, hlDependencyLookup]
      rw [ite_neg' (h (k, G) List.mem_cons_self)]
      exact hlDependencyLookup_append_miss ys fun q hq => h q (List.mem_cons_of_mem _ hq)

def hlLineRef (k : HlLine) : Int × ISet := (k.hlLineNumber, k.hlReferences)

theorem hlFitchToLemmonFrom_length : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (hlFitchToLemmonFrom env ls).2.length = ls.length
  | _, [] => rfl
  | env, (n, p, r) :: ls => by simp [hlFitchToLemmonFrom, hlFitchToLemmonFrom_length _ ls]

/-- Reading the whole finished proof back as an environment gives, at every line a rule may cite,
the same answer as the partial environment the erasure held when it computed that line. -/
theorem hlFitchToLemmonFrom_refs_zip : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (ls.map (·.1)).Pairwise (· < ·) →
    (∀ t ∈ ls, ∀ m ∈ hlCitedLines (hlToLemmonRule t.2.2), m < t.1) →
    ∀ x ∈ (hlFitchToLemmonFrom env ls).2.zip ls,
      x.1.hlReferences = hlFitchDependenciesOf
        (hlDependencyLookup (((hlFitchToLemmonFrom env ls).2.map hlLineRef).reverse ++ env)) x.2.2.2 x.2.1
  | _, [], _, _, x, hx => by simp [hlFitchToLemmonFrom] at hx
  | env, (n, p, r) :: ls, so, bwd, x, hx => by
      simp only [List.map_cons, List.pairwise_cons, List.mem_map] at so
      let G := hlFitchDependenciesOf (hlDependencyLookup env) r n
      have full : ((hlFitchToLemmonFrom env ((n, p, r) :: ls)).2.map hlLineRef).reverse ++ env =
          ((hlFitchToLemmonFrom ((n, G) :: env) ls).2.map hlLineRef).reverse ++ (n, G) :: env := by
        simp [hlFitchToLemmonFrom, hlLineRef, G]
      rw [full]
      simp only [hlFitchToLemmonFrom, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · dsimp only
        apply hlFitchDependenciesOf_cong
        intro m hm
        have lt : m < n := bwd (n, p, r) List.mem_cons_self m hm
        rw [hlDependencyLookup_append_miss]
        · simp only [hlDependencyLookup]; rw [ite_neg' (by omega)]
        · intro q hq
          simp only [List.mem_reverse, List.mem_map] at hq
          obtain ⟨k, hk, rfl⟩ := hq
          have : k.hlLineNumber ∈ ls.map (·.1) := by
            rw [← hlFitchToLemmonFrom_numbers ((n, G) :: env) ls]; exact List.mem_map_of_mem hk
          obtain ⟨u, hu, e⟩ := List.mem_map.1 this
          have := so.1 _ ⟨u, hu, rfl⟩
          simp only [hlLineRef]; omega
      · exact hlFitchToLemmonFrom_refs_zip ((n, G) :: env) ls so.2
          (fun t ht => bwd t (List.mem_cons_of_mem _ ht)) x hx

/-! ## The dependency equation every rule demands -/

theorem hlDependencyLookup_mem {m : Int} {G : ISet} : ∀ {xs : List (Int × ISet)},
    (xs.map (·.1)).Nodup → (m, G) ∈ xs → hlDependencyLookup xs m = G
  | (k, H) :: xs, nd, h => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
      simp only [hlDependencyLookup]
      rcases List.mem_cons.1 h with e | h
      · simp only [Prod.mk.injEq] at e; rw [ite_pos' e.1.symm, e.2]
      · rw [ite_neg' fun e => nd.1 ⟨(m, G), h, e.symm⟩]; exact hlDependencyLookup_mem nd.2 h

theorem hlDependencyLookup_not_mem {m : Int} : ∀ {xs : List (Int × ISet)},
    m ∉ xs.map (·.1) → hlDependencyLookup xs m = ∅
  | [], _ => rfl
  | (k, H) :: xs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [hlDependencyLookup]
      rw [ite_neg' fun e => h.1 e.symm]; exact hlDependencyLookup_not_mem h.2

theorem hlLookupLine_SomeD {m : Int} {l : HlLine} : ∀ {P : HlProof},
    hlLookupLine P m = some l → l ∈ P ∧ l.hlLineNumber = m
  | k :: P, h => by
      simp only [hlLookupLine] at h
      split at h
      · cases h; exact ⟨List.mem_cons_self, by assumption⟩
      · have := hlLookupLine_SomeD h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem hlLookupLine_NoneD {m : Int} : ∀ {P : HlProof}, hlLookupLine P m = none → m ∉ P.map hlLineNumber
  | [], _ => by simp
  | k :: P, h => by
      simp only [hlLookupLine] at h
      split at h
      · cases h
      · rename_i hne
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun e => hne e.symm, hlLookupLine_NoneD h⟩

theorem hlDependencyLookup_proof {P : HlProof} (nd : (P.map hlLineNumber).Nodup) (m : Int) :
    hlDependencyLookup ((P.map hlLineRef).reverse) m = hlRefsF P m := by
  unfold hlRefsF
  split
  · rename_i l hl
    obtain ⟨hlP, e⟩ := hlLookupLine_SomeD hl
    apply hlDependencyLookup_mem
    · simp only [List.map_reverse, List.map_map, Function.comp_def, hlLineRef]; exact List.pairwise_reverse.2 (nd.imp fun h e => h e.symm)
    · rw [← e]; simpa [hlLineRef] using ⟨l, hlP, rfl, rfl⟩
  · rename_i hl
    apply hlDependencyLookup_not_mem
    simpa [List.map_reverse, List.map_map, Function.comp_def, hlLineRef] using hlLookupLine_NoneD hl

/-- Every erased line's dependency set is exactly the union its Lemmon rule prescribes, read
off the finished proof: the dependency half of `hlRuleOK`, for all twenty-one rules at once. -/
theorem hlFitchToLemmon_references {F : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) :
    ∀ x ∈ (δH F).zip (hlFlattenFitch F),
      x.1.hlReferences = hlFitchDependenciesOf (hlRefsF (δH F)) x.2.2.2 x.2.1 := by
  have bwd : ∀ t ∈ hlFlattenFitch F, ∀ m ∈ hlCitedLines (hlToLemmonRule t.2.2), m < t.1 :=
    hlFitchNestingFrom_backwards F nest sorted (by simp) (by simp)
  have sortedF : ((hlFlattenFitch F).map (·.1)).Pairwise (· < ·) := by rw [hlFlattenFitch_numbers]; exact sorted
  have nd : ((δH F).map hlLineNumber).Nodup := by
    rw [hlFitchToLemmon_numbers]; exact sorted_wrt_less_distinct sorted
  intro x hx
  have := hlFitchToLemmonFrom_refs_zip [] (hlFlattenFitch F) sortedF bwd x hx
  rw [List.append_nil] at this
  rw [this]
  exact congrArg (fun look => hlFitchDependenciesOf look x.2.2.2 x.2.1)
    (funext fun m => hlDependencyLookup_proof nd m)

/-! ## Reading a line of the erased proof off the Fitch side -/

theorem hlFitchToLemmonFrom_triples : ∀ (env : List (Int × ISet)) (ls : List HlFlatLine),
    (hlFitchToLemmonFrom env ls).2.map (fun l => (l.hlLineNumber, l.hlFormula, l.hlJustification)) =
      ls.map fun t => (t.1, t.2.1, hlToLemmonRule t.2.2)
  | _, [] => rfl
  | env, (n, p, r) :: ls => by simp [hlFitchToLemmonFrom, hlFitchToLemmonFrom_triples _ ls]

theorem hlFitchToLemmon_triples (F : HlFitchProof) :
    (δH F).map (fun l => (l.hlLineNumber, l.hlFormula, l.hlJustification)) =
      (hlFlattenFitch F).map fun t => (t.1, t.2.1, hlToLemmonRule t.2.2) :=
  hlFitchToLemmonFrom_triples _ _

theorem hlLookupLine_self {l : HlLine} : ∀ {P : HlProof}, (P.map hlLineNumber).Nodup → l ∈ P →
    hlLookupLine P l.hlLineNumber = some l
  | k :: P, nd, h => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
      simp only [hlLookupLine]
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · rw [ite_neg' fun e => nd.1 ⟨l, h, e.symm⟩]; exact hlLookupLine_self nd.2 h

/-- Every flattened Fitch line has a counterpart in the erased proof with the same number, the
same formula, and the translated rule. -/
theorem hlFitchToLemmon_lookup {F : HlFitchProof} (nd : (hlFitchLineNumbers F).Nodup)
    {t : HlFlatLine} (ht : t ∈ hlFlattenFitch F) :
    ∃ l, hlLookupLine (δH F) t.1 = some l ∧ l.hlFormula = t.2.1 ∧ l.hlJustification = hlToLemmonRule t.2.2 := by
  have ndP : ((δH F).map hlLineNumber).Nodup := by rw [hlFitchToLemmon_numbers]; exact nd
  have : (t.1, t.2.1, hlToLemmonRule t.2.2) ∈
      (δH F).map (fun l => (l.hlLineNumber, l.hlFormula, l.hlJustification)) := by
    rw [hlFitchToLemmon_triples]; exact List.mem_map_of_mem (f := fun t => (t.1, t.2.1, hlToLemmonRule t.2.2)) ht
  obtain ⟨l, hl, e⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at e
  exact ⟨l, e.1 ▸ hlLookupLine_self ndP hl, e.2.1, e.2.2⟩

/-! ## The number an emitted fragment returns names its own formula

A non-empty fragment ends on the line carrying its conclusion; an empty one is a leaf that
returns a line already in the environment. -/

theorem hlFlattenFitch_mem_line {n : Int} {p : HlFormula} {r : HlFRule} : ∀ {F : HlFitchProof},
    .line n p r ∈ F → (n, p, r) ∈ hlFlattenFitch F
  | .line _ _ _ :: F, h => by
      rcases List.mem_cons.1 h with e | h
      · cases e; simp
      · simp [hlFlattenFitch_mem_line h]
  | .sub _ _ _ :: F, h => by
      rcases List.mem_cons.1 h with e | h
      · cases e
      · simp [hlFlattenFitch_mem_line h]

theorem hlEmitDerivationFuel_returns_formula {fuel : List Unit} {base : Nat} {env : HlLayoutEnvironment}
    {scope : List HlFormula} {first : Int} {count : Nat} {d : HlDerivation} {look : Int → Option HlFormula}
    (enough : hlDerivationSize d < fuel.length)
    (envF : ∀ nf ∈ hlOpenAssumptions d, look (hlEnvironmentLine env nf.1) = some nf.2)
    (itemsF : ∀ t ∈ hlFlattenFitch (hlEmitDerivationFuel fuel base env scope first count d).1,
      look t.1 = some t.2.1) :
    look (hlEmitDerivationFuel fuel base env scope first count d).2.1 = some d.formula := by
  rcases hlEmitDerivationFuel_last fuel base env scope first count d with h | ⟨j, h, -⟩
  · have ne : fuel ≠ [] := by rintro rfl; simp at enough
    obtain ⟨i, hi, e⟩ := hlEmitDerivationFuel_empty ne base env scope first count d h
    rw [show (hlEmitDerivationFuel fuel base env scope first count d).2.1 = hlEnvironmentLine env i by rw [e]]
    obtain ⟨phi, rule⟩ := d
    simp only [HlDerivation.rule] at hi
    rcases hi with rfl | rfl <;> exact envF (i, phi) (by simp [hlOpenAssumptions, hlRuleOpen])
  · exact itemsF _ (hlFlattenFitch_mem_line (List.mem_of_getLast? h))

/-! ## Per-rule interfaces to `hlRuleOK`

Each turns the shape facts the emitter supplies into the corresponding branch of `hlRuleOK`. -/

theorem hlRuleOK_Assumption {P : HlProof} {l : HlLine} (hj : l.hlJustification = .assumption)
    (hr : l.hlReferences = ISet.single l.hlLineNumber) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, hr]

theorem hlRuleOK_MP {P : HlProof} {l lm ln : HlLine} {m n : Int} (hj : l.hlJustification = .mp m n)
    (hm : hlLookupLine P m = some lm) (hn : hlLookupLine P n = some ln)
    (hf : lm.hlFormula = .impl ln.hlFormula l.hlFormula)
    (hr : l.hlReferences = lm.hlReferences ∪ ln.hlReferences) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, hm, hn, hf, hr]

theorem hlRuleOK_DN {P : HlProof} {l lm : HlLine} {m : Int} (hj : l.hlJustification = .dn m)
    (hm : hlLookupLine P m = some lm)
    (hf : lm.hlFormula = .neg (.neg l.hlFormula) ∨ l.hlFormula = .neg (.neg lm.hlFormula))
    (hr : l.hlReferences = lm.hlReferences) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, hm, hf, hr]

theorem hlRuleOK_AndIntro {P : HlProof} {l lm ln : HlLine} {m n : Int} (hj : l.hlJustification = .andIntro m n)
    (hm : hlLookupLine P m = some lm) (hn : hlLookupLine P n = some ln)
    (hf : l.hlFormula = .conj lm.hlFormula ln.hlFormula ∨ l.hlFormula = .conj ln.hlFormula lm.hlFormula)
    (hr : l.hlReferences = lm.hlReferences ∪ ln.hlReferences) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, hm, hn, hf, hr]

theorem hlRuleOK_AndElim {P : HlProof} {l lm : HlLine} {m : Int} (hj : l.hlJustification = .andElim m)
    (hm : hlLookupLine P m = some lm)
    (hf : ∃ p q, lm.hlFormula = .conj p q ∧ (l.hlFormula = p ∨ l.hlFormula = q))
    (hr : l.hlReferences = lm.hlReferences) : hlRuleOK P l = true := by
  obtain ⟨p, q, e, h⟩ := hf
  simp [hlRuleOK, hj, hm, e, h, hr]

theorem hlRuleOK_OrIntro {P : HlProof} {l lm : HlLine} {m : Int} (hj : l.hlJustification = .orIntro m)
    (hm : hlLookupLine P m = some lm)
    (hf : ∃ p q, l.hlFormula = .disj p q ∧ (lm.hlFormula = p ∨ lm.hlFormula = q))
    (hr : l.hlReferences = lm.hlReferences) : hlRuleOK P l = true := by
  obtain ⟨p, q, e, h⟩ := hf
  simp [hlRuleOK, hj, hm, e, h, hr]

theorem hlRuleOK_CP {P : HlProof} {l la lc : HlLine} {a c : Int} (hj : l.hlJustification = .cp a c)
    (ha : hlLookupLine P a = some la) (hc : hlLookupLine P c = some lc)
    (hja : la.hlJustification = .assumption) (hf : l.hlFormula = .impl la.hlFormula lc.hlFormula)
    (hr : l.hlReferences = lc.hlReferences.erase la.hlLineNumber) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, ha, hc, hja, hf, hr]

theorem hlRuleOK_RAA {P : HlProof} {l la lc : HlLine} {a c : Int} (hj : l.hlJustification = .raa a c)
    (ha : hlLookupLine P a = some la) (hc : hlLookupLine P c = some lc)
    (hja : la.hlJustification = .assumption) (hf : l.hlFormula = .neg la.hlFormula)
    (hk : hlContradiction lc.hlFormula = true)
    (hr : l.hlReferences = lc.hlReferences.erase la.hlLineNumber) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, ha, hc, hja, hf, hk, hr]

theorem hlRuleOK_OrElim {P : HlProof} {l ld la1 lc1 la2 lc2 : HlLine} {d a1 c1 a2 c2 : Int}
    (hj : l.hlJustification = .orElim d a1 c1 a2 c2) (hd : hlLookupLine P d = some ld)
    (h1 : hlLookupLine P a1 = some la1) (h2 : hlLookupLine P c1 = some lc1)
    (h3 : hlLookupLine P a2 = some la2) (h4 : hlLookupLine P c2 = some lc2)
    (j1 : la1.hlJustification = .assumption) (j2 : la2.hlJustification = .assumption)
    (f1 : lc1.hlFormula = l.hlFormula) (f2 : lc2.hlFormula = l.hlFormula)
    (fd : ld.hlFormula = .disj la1.hlFormula la2.hlFormula ∨ ld.hlFormula = .disj la2.hlFormula la1.hlFormula)
    (hr : l.hlReferences = ld.hlReferences ∪ lc1.hlReferences.erase la1.hlLineNumber ∪
      lc2.hlReferences.erase la2.hlLineNumber) : hlRuleOK P l = true := by
  rcases fd with fd | fd <;> simp [hlRuleOK, hj, hd, h1, h2, h3, h4, j1, j2, f1, f2, fd, hr]

theorem hlRuleOK_LEM {P : HlProof} {l : HlLine} (hj : l.hlJustification = .lem)
    (h : hlExcludedMiddle l.hlFormula = true) : hlRuleOK P l = true := by
  simp [hlRuleOK, hj, h]

end LF
