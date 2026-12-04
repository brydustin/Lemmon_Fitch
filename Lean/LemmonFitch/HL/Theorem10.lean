/-
Port of LF_HLW_Theorem10.thy: Theorem 10 and Conjectures 27/28 at the exact HL types.
-/
import LemmonFitch.HL.Examples
import LemmonFitch.HL.Conclusion

namespace LF
open HlFormula

/-! ## The spans of the boxes of a Fitch proof

A discharging rule cites a pair of line numbers; `hlFitchNestingFrom` admits such a citation
only when the pair is a box that has already closed at the citing line's own level. -/

mutual
def hlBoxSpans : HlFitchProof → List HlSubref
  | [] => []
  | i :: is => hlBoxSpansItem i ++ hlBoxSpans is
def hlBoxSpansItem : HlFItem → List HlSubref
  | .line _ _ _ => []
  | .sub a _ body => (a, hlSubLastLine a body) :: hlBoxSpans body
end

@[simp] theorem hlBoxSpans_line (n : Int) (p : HlFormula) (r : HlFRule) (rest : HlFitchProof) :
    hlBoxSpans (.line n p r :: rest) = hlBoxSpans rest := by simp [hlBoxSpans, hlBoxSpansItem]
@[simp] theorem hlBoxSpans_sub (a : Int) (p : HlFormula) (body rest : HlFitchProof) :
    hlBoxSpans (.sub a p body :: rest) = (a, hlSubLastLine a body) :: (hlBoxSpans body ++ hlBoxSpans rest) := by
  simp [hlBoxSpans, hlBoxSpansItem]
theorem hlFitchNestingFrom_citedSubs : ∀ (F : HlFitchProof) {d : Nat} {v : ISet} {b : List HlSubref}
    {t : HlFlatLine} {s : HlSubref}, hlFitchNestingFrom d v b F = true → t ∈ hlFlattenFitch F →
      s ∈ hlFitchCitedSubs t.2.2 → s ∈ b ∨ s ∈ hlBoxSpans F
  | [], _, _, _, _, _, _, ht, _ => by simp [hlFlattenFitch] at ht
  | .line n p r :: rest, _, _, _, t, s, h, ht, hs => by
      rw [hlNesting_line] at h
      rw [hlFlattenFitch_line, List.mem_cons] at ht
      rw [hlBoxSpans_line]
      rcases ht with rfl | ht
      · exact .inl (h.1.2.2.2 s hs)
      · exact hlFitchNestingFrom_citedSubs rest h.2 ht hs
  | .sub a p body :: rest, _, _, _, t, s, h, ht, hs => by
      rw [hlNesting_sub] at h
      rw [hlFlattenFitch_sub, List.mem_cons, List.mem_append] at ht
      simp only [hlBoxSpans_sub, List.mem_cons, List.mem_append]
      rcases ht with rfl | ht | ht
      · simp [hlFitchCitedSubs] at hs
      · rcases hlFitchNestingFrom_citedSubs body h.1.2 ht hs with h' | h'
        · simp at h'
        · exact .inr (.inr (.inl h'))
      · rcases hlFitchNestingFrom_citedSubs rest h.2 ht hs with h' | h'
        · rcases List.mem_cons.1 h' with h' | h'
          · exact .inr (.inl h')
          · exact .inl h'
        · exact .inr (.inr (.inr h'))

/-! ## A box occupies a contiguous block of the line numbers -/

theorem hlSubLastLine_spec (a : Int) (body : HlFitchProof) :
    (a :: hlFitchLineNumbers body).getLast? = some (hlSubLastLine a body) := by
  unfold hlSubLastLine
  cases h : (hlFitchLineNumbers body).getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 h]
  | some n => simp [List.getLast?_cons, h]

theorem hlSubLastLine_mem (a : Int) (body : HlFitchProof) :
    hlSubLastLine a body ∈ a :: hlFitchLineNumbers body :=
  List.mem_of_getLast? (hlSubLastLine_spec a body)

theorem hlBoxSpans_segment : ∀ {F : HlFitchProof} {a c : Int}, (a, c) ∈ hlBoxSpans F →
    ∃ pre B post, hlFitchLineNumbers F = pre ++ (a :: B) ++ post ∧ (a :: B).getLast? = some c
  | [], _, _, h => by simp [hlBoxSpans] at h
  | .line n p r :: rest, a, c, h => by
      rw [hlBoxSpans_line] at h
      obtain ⟨pre, B, post, e, l⟩ := hlBoxSpans_segment h
      exact ⟨n :: pre, B, post, by simp [e], l⟩
  | .sub b q body :: rest, a, c, h => by
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at h
      rcases h with e | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨[], hlFitchLineNumbers body, hlFitchLineNumbers rest, by simp, hlSubLastLine_spec _ _⟩
      · obtain ⟨pre, B, post, e, l⟩ := hlBoxSpans_segment h
        exact ⟨b :: pre, B, post ++ hlFitchLineNumbers rest, by simp [e], l⟩
      · obtain ⟨pre, B, post, e, l⟩ := hlBoxSpans_segment h
        exact ⟨b :: (hlFitchLineNumbers body ++ pre), B, post, by simp [e], l⟩

/-! ## Boxes nest, so their spans never cross -/

theorem hlBoxSpans_mem : ∀ {F : HlFitchProof} {a c : Int}, (a, c) ∈ hlBoxSpans F →
    a ∈ hlFitchLineNumbers F ∧ c ∈ hlFitchLineNumbers F
  | [], _, _, h => by simp [hlBoxSpans] at h
  | .line n p r :: rest, a, c, h => by
      rw [hlBoxSpans_line] at h
      have := hlBoxSpans_mem h
      simp [this]
  | .sub b q body :: rest, a, c, h => by
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at h
      rw [hlFitchLineNumbers_sub]
      rcases h with e | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        refine ⟨List.mem_cons_self, ?_⟩
        rcases List.mem_cons.1 (hlSubLastLine_mem a body) with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      · have := hlBoxSpans_mem h
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ this.1),
          List.mem_cons_of_mem _ (List.mem_append_left _ this.2)⟩
      · have := hlBoxSpans_mem h
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ this.1),
          List.mem_cons_of_mem _ (List.mem_append_right _ this.2)⟩

theorem pairwise_lt_le_last {xs : List Int} {x l : Int} (h : xs.Pairwise (· < ·)) (hx : x ∈ xs)
    (hl : xs.getLast? = some l) : x ≤ l := by
  have ne : xs ≠ [] := List.ne_nil_of_mem hx
  rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at hl
  subst hl
  have e := List.dropLast_concat_getLast ne
  rw [← e] at h hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Int.le_of_lt (List.pairwise_append.1 h |>.2.2 x hx _ (by simp))
  · simp at hx; omega

/-- Everything in a box lies at or below its last line. -/
theorem hlSubLastLine_ge {b : Int} {body : HlFitchProof}
    (h : (b :: hlFitchLineNumbers body).Pairwise (· < ·)) :
    ∀ x ∈ b :: hlFitchLineNumbers body, x ≤ hlSubLastLine b body :=
  fun _ hx => pairwise_lt_le_last h hx (hlSubLastLine_spec b body)

theorem sorted_sub {b : Int} {body rest : HlFitchProof}
    (h : (hlFitchLineNumbers (.sub b q body :: rest)).Pairwise (· < ·)) :
    (b :: hlFitchLineNumbers body).Pairwise (· < ·) ∧ (hlFitchLineNumbers body).Pairwise (· < ·) ∧
      (hlFitchLineNumbers rest).Pairwise (· < ·) ∧
      ∀ x ∈ b :: hlFitchLineNumbers body, ∀ y ∈ hlFitchLineNumbers rest, x < y := by
  rw [hlFitchLineNumbers_sub, ← List.cons_append, List.pairwise_append] at h
  exact ⟨h.1, (List.pairwise_cons.1 h.1).2, h.2.1, h.2.2⟩

theorem hlBoxSpans_nested : ∀ {F : HlFitchProof} {a c a' c' : Int}, (hlFitchLineNumbers F).Pairwise (· < ·) →
    (a, c) ∈ hlBoxSpans F → (a', c') ∈ hlBoxSpans F → a < a' → a' ≤ c → c' ≤ c
  | [], _, _, _, _, _, h, _, _, _ => by simp [hlBoxSpans] at h
  | .line n p r :: rest, _, _, _, _, s, h1, h2, h3, h4 => by
      rw [hlFitchLineNumbers_line, List.pairwise_cons] at s
      rw [hlBoxSpans_line] at h1 h2
      exact hlBoxSpans_nested s.2 h1 h2 h3 h4
  | .sub b q body :: rest, a, c, a', c', s, h1, h2, h3, h4 => by
      obtain ⟨sbL, sL, sR, LR⟩ := sorted_sub s
      have bL : ∀ x ∈ hlFitchLineNumbers body, b < x := (List.pairwise_cons.1 sbL).1
      have lastm := hlSubLastLine_mem b body
      have lastge := hlSubLastLine_ge sbL
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at h1 h2
      rcases h1 with e | h1 | h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rcases h2 with e' | h2 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'; omega
        · exact lastge _ (List.mem_cons_of_mem _ (hlBoxSpans_mem h2).2)
        · have := LR _ lastm _ (hlBoxSpans_mem h2).1; omega
      · have am := (hlBoxSpans_mem h1).1
        have cm := (hlBoxSpans_mem h1).2
        rcases h2 with e' | h2 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'; have := bL _ am; omega
        · exact hlBoxSpans_nested sL h1 h2 h3 h4
        · have := LR _ (List.mem_cons_of_mem _ cm) _ (hlBoxSpans_mem h2).1; omega
      · have am := (hlBoxSpans_mem h1).1
        rcases h2 with e' | h2 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'; have := LR _ List.mem_cons_self _ am; omega
        · have := LR _ (List.mem_cons_of_mem _ (hlBoxSpans_mem h2).1) _ am; omega
        · exact hlBoxSpans_nested sR h1 h2 h3 h4

/-! ## Two boxes never share a last line

Nesting requires every body to conclude at top level, so a box's last line is the final line
item of its body, and a box nested in another ends strictly before it. -/

mutual
def hlBodiesConcludeAtTop : HlFitchProof → Bool
  | [] => true
  | i :: rest => hlBodiesConcludeAtTopItem i && hlBodiesConcludeAtTop rest
def hlBodiesConcludeAtTopItem : HlFItem → Bool
  | .line _ _ _ => true
  | .sub _ _ body => hlConcludesAtTop body && hlBodiesConcludeAtTop body
end

theorem hlBodies_line {n : Int} {p : HlFormula} {r : HlFRule} {rest : HlFitchProof} :
    hlBodiesConcludeAtTop (.line n p r :: rest) = hlBodiesConcludeAtTop rest := by
  simp [hlBodiesConcludeAtTop, hlBodiesConcludeAtTopItem]

theorem hlBodies_sub {a : Int} {p : HlFormula} {body rest : HlFitchProof} :
    hlBodiesConcludeAtTop (.sub a p body :: rest) = true ↔
      hlConcludesAtTop body = true ∧ hlBodiesConcludeAtTop body = true ∧ hlBodiesConcludeAtTop rest = true := by
  simp [hlBodiesConcludeAtTop, hlBodiesConcludeAtTopItem, and_assoc]

theorem hlFitchNestingFrom_bodies : ∀ {F : HlFitchProof} {d : Nat} {v : ISet} {b : List HlSubref},
    hlFitchNestingFrom d v b F = true → hlBodiesConcludeAtTop F = true
  | [], _, _, _, _ => rfl
  | .line n p r :: rest, _, _, _, h => by
      rw [hlNesting_line] at h; rw [hlBodies_line]; exact hlFitchNestingFrom_bodies h.2
  | .sub a p body :: rest, _, _, _, h => by
      rw [hlNesting_sub] at h
      exact hlBodies_sub.2 ⟨h.1.1, hlFitchNestingFrom_bodies h.1.2, hlFitchNestingFrom_bodies h.2⟩

theorem hlFitchLineNumbers_ne {F : HlFitchProof} (h : F ≠ []) : hlFitchLineNumbers F ≠ [] := by
  match F, h with
  | .line _ _ _ :: _, _ => simp
  | .sub _ _ _ :: _, _ => simp

theorem hlConcludesAtTop_tail {x : HlFItem} {rest : HlFitchProof} (h : hlConcludesAtTop (x :: rest) = true)
    (ne : rest ≠ []) : hlConcludesAtTop rest = true := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne
  simpa [hlConcludesAtTop, List.getLast?_cons_cons] using h

theorem hlConcludesAtTop_sub_rest {a : Int} {p : HlFormula} {body rest : HlFitchProof}
    (h : hlConcludesAtTop (.sub a p body :: rest) = true) : rest ≠ [] := by
  rintro rfl; simp [hlConcludesAtTop] at h

theorem getLast?_cons_of_ne {x : Int} {xs : List Int} (ne : xs ≠ []) : (x :: xs).getLast? = xs.getLast? := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil ne; simp [List.getLast?_cons_cons]

theorem hlBoxSpans_last_lt : ∀ {F : HlFitchProof} {a c k : Int}, hlBodiesConcludeAtTop F = true →
    hlConcludesAtTop F = true → (hlFitchLineNumbers F).Pairwise (· < ·) → (a, c) ∈ hlBoxSpans F →
      (hlFitchLineNumbers F).getLast? = some k → c < k
  | [], _, _, _, _, _, _, h, _ => by simp [hlBoxSpans] at h
  | .line n p r :: rest, a, c, k, hb, ht, s, h, hk => by
      rw [hlBoxSpans_line] at h
      rw [hlBodies_line] at hb
      rw [hlFitchLineNumbers_line, List.pairwise_cons] at s
      have rne : rest ≠ [] := by rintro rfl; simp [hlBoxSpans] at h
      rw [hlFitchLineNumbers_line, getLast?_cons_of_ne (hlFitchLineNumbers_ne rne)] at hk
      exact hlBoxSpans_last_lt hb (hlConcludesAtTop_tail ht rne) s.2 h hk
  | .sub b q body :: rest, a, c, k, hb, ht, s, h, hk => by
      obtain ⟨-, -, hbr⟩ := hlBodies_sub.1 hb
      obtain ⟨sbL, sL, sR, LR⟩ := sorted_sub s
      have rne := hlConcludesAtTop_sub_rest ht
      have rnums := hlFitchLineNumbers_ne rne
      rw [hlFitchLineNumbers_sub, ← List.cons_append, List.getLast?_append, List.getLast?_eq_some_getLast rnums]
        at hk
      simp only [Option.some_or, Option.some.injEq] at hk
      subst hk
      have kR := List.getLast_mem rnums
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at h
      rcases h with e | h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact LR _ (hlSubLastLine_mem _ _) _ kR
      · exact LR _ (List.mem_cons_of_mem _ (hlBoxSpans_mem h).2) _ kR
      · exact hlBoxSpans_last_lt hbr (hlConcludesAtTop_tail ht rne) sR h (List.getLast?_eq_some_getLast rnums)

theorem hlBoxSpans_same_last : ∀ {F : HlFitchProof} {a b c : Int}, hlBodiesConcludeAtTop F = true →
    (hlFitchLineNumbers F).Pairwise (· < ·) → (a, c) ∈ hlBoxSpans F → (b, c) ∈ hlBoxSpans F → a = b
  | [], _, _, _, _, _, h, _ => by simp [hlBoxSpans] at h
  | .line n p r :: rest, _, _, _, hb, s, h1, h2 => by
      rw [hlBodies_line] at hb
      rw [hlFitchLineNumbers_line, List.pairwise_cons] at s
      rw [hlBoxSpans_line] at h1 h2
      exact hlBoxSpans_same_last hb s.2 h1 h2
  | .sub x q body :: rest, a, b, c, hb, s, h1, h2 => by
      obtain ⟨topb, hbb, hbr⟩ := hlBodies_sub.1 hb
      obtain ⟨sbL, sL, sR, LR⟩ := sorted_sub s
      have inner : ∀ d, (d, c) ∈ hlBoxSpans body → c = hlSubLastLine x body → False := by
        intro d hs e
        have bne : body ≠ [] := by rintro rfl; simp [hlBoxSpans] at hs
        have nne := hlFitchLineNumbers_ne bne
        have spec := hlSubLastLine_spec x body
        rw [getLast?_cons_of_ne nne] at spec
        have := hlBoxSpans_last_lt hbb topb sL hs spec
        omega
      have crossBR : ∀ d e, (d, c) ∈ hlBoxSpans body → (e, c) ∈ hlBoxSpans rest → False := fun d e h h' => by
        have := LR _ (List.mem_cons_of_mem _ (hlBoxSpans_mem h).2) _ (hlBoxSpans_mem h').2; omega
      have crossXR : ∀ d, c = hlSubLastLine x body → (d, c) ∈ hlBoxSpans rest → False := fun d e h' => by
        have := LR _ (e ▸ hlSubLastLine_mem x body) _ (hlBoxSpans_mem h').2; omega
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at h1 h2
      rcases h1 with e1 | h1 | h1 <;> rcases h2 with e2 | h2 | h2
      · obtain ⟨rfl, -⟩ := Prod.mk.inj e1; obtain ⟨rfl, -⟩ := Prod.mk.inj e2; rfl
      · exact (inner _ h2 (Prod.mk.inj e1).2).elim
      · exact (crossXR _ (Prod.mk.inj e1).2 h2).elim
      · exact (inner _ h1 (Prod.mk.inj e2).2).elim
      · exact hlBoxSpans_same_last hbb sL h1 h2
      · exact (crossBR _ _ h1 h2).elim
      · exact (crossXR _ (Prod.mk.inj e2).2 h1).elim
      · exact (crossBR _ _ h2 h1).elim
      · exact hlBoxSpans_same_last hbr sR h1 h2

/-! ## Nothing outside a box may cite into it -/

theorem hlFitchNestingFrom_cited_in : ∀ (F : HlFitchProof) {d : Nat} {v : ISet} {b : List HlSubref}
    {t : HlFlatLine} {m : Int}, hlFitchNestingFrom d v b F = true → t ∈ hlFlattenFitch F →
      m ∈ hlFitchCitedLines t.2.2 → m ∈ v ∨ m ∈ hlFitchLineNumbers F
  | [], _, _, _, _, _, _, ht, _ => by simp [hlFlattenFitch] at ht
  | .line n p r :: rest, _, v, _, t, m, h, ht, hm => by
      rw [hlNesting_line] at h
      rw [hlFlattenFitch_line, List.mem_cons] at ht
      rw [hlFitchLineNumbers_line, List.mem_cons]
      rcases ht with rfl | ht
      · exact .inl (h.1.2.2.1 m hm)
      · rcases hlFitchNestingFrom_cited_in rest h.2 ht hm with h' | h'
        · rcases ISet.mem_insert.1 h' with h' | h'
          · exact .inr (.inl h')
          · exact .inl h'
        · exact .inr (.inr h')
  | .sub a p body :: rest, _, v, _, t, m, h, ht, hm => by
      rw [hlNesting_sub] at h
      rw [hlFlattenFitch_sub, List.mem_cons, List.mem_append] at ht
      rw [hlFitchLineNumbers_sub, List.mem_cons, List.mem_append]
      rcases ht with rfl | ht | ht
      · simp [hlFitchCitedLines] at hm
      · rcases hlFitchNestingFrom_cited_in body h.1.2 ht hm with h' | h'
        · rcases ISet.mem_insert.1 h' with h' | h'
          · exact .inr (.inl h')
          · exact .inl h'
        · exact .inr (.inr (.inl h'))
      · rcases hlFitchNestingFrom_cited_in rest h.2 ht hm with h' | h'
        · exact .inl h'
        · exact .inr (.inr (.inr h'))

theorem hlFlattenFitch_num_mem : ∀ {F : HlFitchProof} {t : HlFlatLine}, t ∈ hlFlattenFitch F →
    t.1 ∈ hlFitchLineNumbers F
  | [], _, h => by simp [hlFlattenFitch] at h
  | .line n p r :: rest, t, h => by
      rw [hlFlattenFitch_line, List.mem_cons] at h
      rw [hlFitchLineNumbers_line, List.mem_cons]
      rcases h with rfl | h
      · exact .inl rfl
      · exact .inr (hlFlattenFitch_num_mem h)
  | .sub a p body :: rest, t, h => by
      rw [hlFlattenFitch_sub, List.mem_cons, List.mem_append] at h
      rw [hlFitchLineNumbers_sub, List.mem_cons, List.mem_append]
      rcases h with rfl | h | h
      · exact .inl rfl
      · exact .inr (.inl (hlFlattenFitch_num_mem h))
      · exact .inr (.inr (hlFlattenFitch_num_mem h))

theorem hlFitchNestingFrom_no_cite_into_box : ∀ (F : HlFitchProof) {d : Nat} {v : ISet} {b : List HlSubref}
    {a c m : Int} {t : HlFlatLine}, hlFitchNestingFrom d v b F = true →
      (hlFitchLineNumbers F).Pairwise (· < ·) → (∀ x ∈ v, ∀ k ∈ hlFitchLineNumbers F, x < k) →
      (a, c) ∈ hlBoxSpans F → t ∈ hlFlattenFitch F → c < t.1 → m ∈ hlFitchCitedLines t.2.2 →
      a < m → m ≤ c → False
  | [], _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [hlBoxSpans] at h
  | .line n p r :: rest, _, v, _, a, c, m, t, h, s, below, hs, ht, hct, hm, ham, hmc => by
      rw [hlNesting_line] at h
      rw [hlFitchLineNumbers_line, List.pairwise_cons] at s
      rw [hlBoxSpans_line] at hs
      have cm := (hlBoxSpans_mem hs).2
      rw [hlFlattenFitch_line, List.mem_cons] at ht
      rcases ht with rfl | ht
      · have := s.1 _ cm; simp only at hct; omega
      · refine hlFitchNestingFrom_no_cite_into_box rest h.2 s.2 (fun x hx k hk => ?_) hs ht hct hm ham hmc
        rcases ISet.mem_insert.1 hx with rfl | hx
        · exact s.1 _ hk
        · exact below x hx k (by simp [hk])
  | .sub b q body :: rest, _, v, _, a, c, m, t, h, s, below, hs, ht, hct, hm, ham, hmc => by
      rw [hlNesting_sub] at h
      obtain ⟨sbL, sL, sR, LR⟩ := sorted_sub s
      have bL : ∀ x ∈ hlFitchLineNumbers body, b < x := (List.pairwise_cons.1 sbL).1
      have lastm := hlSubLastLine_mem b body
      have lastge := hlSubLastLine_ge sbL
      rw [hlFlattenFitch_sub, List.mem_cons, List.mem_append] at ht
      rw [hlBoxSpans_sub, List.mem_cons, List.mem_append] at hs
      rcases hs with e | hs | hs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rcases ht with rfl | ht | ht
        · simp only at hct; have := lastge _ List.mem_cons_self; omega
        · have := lastge _ (List.mem_cons_of_mem _ (hlFlattenFitch_num_mem ht)); omega
        · rcases hlFitchNestingFrom_cited_in rest h.2 ht hm with h' | h'
          · have := below m h' a (by simp); omega
          · have := LR _ lastm _ h'; omega
      · have am := (hlBoxSpans_mem hs).1
        have cm := (hlBoxSpans_mem hs).2
        rcases ht with rfl | ht | ht
        · simp only at hct; have := bL _ cm; omega
        · refine hlFitchNestingFrom_no_cite_into_box body h.1.2 sL (fun x hx k hk => ?_) hs ht hct hm ham hmc
          rcases ISet.mem_insert.1 hx with rfl | hx
          · exact bL _ hk
          · exact below x hx k (by simp [hk])
        · rcases hlFitchNestingFrom_cited_in rest h.2 ht hm with h' | h'
          · have := below m h' a (by simp [am]); omega
          · have := LR _ (List.mem_cons_of_mem _ cm) _ h'; omega
      · have cr := (hlBoxSpans_mem hs).2
        rcases ht with rfl | ht | ht
        · simp only at hct; have := LR _ List.mem_cons_self _ cr; omega
        · have := LR _ (List.mem_cons_of_mem _ (hlFlattenFitch_num_mem ht)) _ cr; omega
        · exact hlFitchNestingFrom_no_cite_into_box rest h.2 sR (fun x hx k hk => below x hx k (by simp [hk]))
            hs ht hct hm ham hmc

/-! ## Fitch images at the exact types

A Fitch line images a Lemmon line when it carries the same number, the same formula, and the
rule that erases to that line's justification. -/

def hlLineMatches (t : HlFlatLine) (l : HlLine) : Prop :=
  t.1 = l.hlLineNumber ∧ t.2.1 = l.hlFormula ∧ hlToLemmonRule t.2.2 = l.hlJustification

def hlFitchImage (F : HlFitchProof) (P : HlProof) : Prop :=
  (∀ l ∈ P, ∃ t ∈ hlFlattenFitch F, hlLineMatches t l) ∧ (∀ t ∈ hlFlattenFitch F, ∃ l ∈ P, hlLineMatches t l)

theorem hlToLemmonRule_CP_inv {r : HlFRule} {a c : Int} (h : hlToLemmonRule r = .cp a c) : r = .cp (a, c) := by
  cases r <;> simp only [hlToLemmonRule] at h <;> (try split at h) <;> (try simp_all)
  exact Prod.ext h.1 h.2

/-- Every discharge pair a rule names is one its Fitch counterpart cites. -/
theorem hlFitchCitedSubs_toLemmonRule {r : HlFRule} {a c : Int}
    (h : (a, c) ∈ hlDischargePairs (hlToLemmonRule r)) : (a, c) ∈ hlFitchCitedSubs r := by
  cases r with
  | cp s | raa s => obtain ⟨x, y⟩ := s; simpa [hlToLemmonRule, hlDischargePairs, hlFitchCitedSubs] using h
  | existsE m s => obtain ⟨x, y⟩ := s; simpa [hlToLemmonRule, hlDischargePairs, hlFitchCitedSubs] using h
  | orE d s1 s2 =>
      obtain ⟨x1, y1⟩ := s1; obtain ⟨x2, y2⟩ := s2
      simpa [hlToLemmonRule, hlDischargePairs, hlFitchCitedSubs] using h
  | _ => simp [hlToLemmonRule, hlDischargePairs] at h

theorem hlFitchImage_discharge_box {F : HlFitchProof} {P : HlProof} {l : HlLine} {a c : Int}
    (nest : hlFitchNestingFrom 0 ∅ [] F = true) (img : hlFitchImage F P) (hl : l ∈ P)
    (d : (a, c) ∈ hlDischargePairs l.hlJustification) : (a, c) ∈ hlBoxSpans F := by
  obtain ⟨t, ht, m⟩ := img.1 l hl
  rw [← m.2.2] at d
  rcases hlFitchNestingFrom_citedSubs F nest ht (hlFitchCitedSubs_toLemmonRule d) with h | h
  · simp at h
  · exact h

theorem hlFitchImage_CP_box {F : HlFitchProof} {P : HlProof} {l : HlLine} {a c : Int}
    (nest : hlFitchNestingFrom 0 ∅ [] F = true) (img : hlFitchImage F P) (hl : l ∈ P)
    (j : l.hlJustification = .cp a c) : (a, c) ∈ hlBoxSpans F :=
  hlFitchImage_discharge_box nest img hl (by simp [j, hlDischargePairs])

/-! ## Theorem 10 at the exact types

Example 11 makes assumption 1 first and discharges it first: an image would need a box from
1 to 3 and another from 2 to 4, and boxes nest. -/

theorem hl_theorem_10_ex11 : ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F hl_ex11 := by
  rintro ⟨F, wf, img⟩
  have b1 := hlFitchImage_CP_box wf.1 img (l := ⟨4, impl hlP (conj hlP hlQ), .cp 1 3, ⟪2⟫⟩)
    (by simp [hl_ex11]) rfl
  have b2 := hlFitchImage_CP_box wf.1 img (l := ⟨5, impl hlQ (impl hlP (conj hlP hlQ)), .cp 2 4, ∅⟩)
    (by simp [hl_ex11]) rfl
  have := hlBoxSpans_nested wf.2.2.2.1 b1 b2 (by decide) (by decide)
  omega

/-! ## Conjectures 27 and 28 at the exact types

The third obstruction: two discharges naming the same last line from different assumption
lines.  In an image each would be a box, and two boxes never share a last line. -/

def hlSharedDischarge (P : HlProof) : Prop :=
  ∃ l1 ∈ P, ∃ l2 ∈ P, ∃ a b c, (a, c) ∈ hlDischargePairs l1.hlJustification ∧
    (b, c) ∈ hlDischargePairs l2.hlJustification ∧ a ≠ b

theorem hlSharedDischarge_no_image {P : HlProof} (sh : hlSharedDischarge P) :
    ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F P := by
  rintro ⟨F, wf, img⟩
  obtain ⟨l1, h1, l2, h2, a, b, c, p1, p2, ab⟩ := sh
  exact ab (hlBoxSpans_same_last (hlFitchNestingFrom_bodies wf.1) wf.2.2.2.1
    (hlFitchImage_discharge_box wf.1 img h1 p1) (hlFitchImage_discharge_box wf.1 img h2 p2))

theorem hl_c27_shared : hlSharedDischarge hl_c27 :=
  ⟨⟨4, impl hlP (conj hlP hlQ), .cp 1 3, ⟪2⟫⟩, by simp [hl_c27],
   ⟨5, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩, by simp [hl_c27],
   1, 2, 3, by simp [hlDischargePairs], by simp [hlDischargePairs], by decide⟩

theorem hl_c27_no_image : ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F hl_c27 :=
  hlSharedDischarge_no_image hl_c27_shared

/-- Conjecture 28 asks for an image with no duplicated line; for the correct source `hl_c27`
no image exists at all. -/
theorem hl_conjecture_28_false :
    ¬ ∀ P, hlVerifiedCorrect P →
      ∃ F, hlFitchCorrect F ∧ hlFitchImage F P ∧ (hlFlattenFitch F).length = P.length := by
  intro C
  obtain ⟨F, cor, img, -⟩ := C hl_c27 hl_c27_correct
  exact hl_c27_no_image ⟨F, cor.1.2.2.1, img⟩

/-! Example 12 is a second, independent obstruction: line 3 lies inside the box from 2 to 5,
and line 6 cites it from past the box's last line. -/

theorem hlToLemmonRule_AndIntro_inv {r : HlFRule} {m n : Int} (h : hlToLemmonRule r = .andIntro m n) :
    r = .andI m n := by
  cases r <;> simp only [hlToLemmonRule] at h <;> (try split at h) <;> (try simp_all)

theorem hl_theorem_10_ex12 : ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F hl_ex12 := by
  rintro ⟨F, wf, img⟩
  have box := hlFitchImage_CP_box wf.1 img (l := ⟨5, impl hlQ (conj hlQ hlQ), .cp 2 4, ∅⟩)
    (by simp [hl_ex12]) rfl
  obtain ⟨t, ht, m⟩ := img.1 ⟨6, conj (disj hlP hlR) (impl hlQ (conj hlQ hlQ)), .andIntro 3 5, ⟪1⟫⟩
    (by simp [hl_ex12])
  have r := hlToLemmonRule_AndIntro_inv m.2.2
  exact hlFitchNestingFrom_no_cite_into_box F wf.1 wf.2.2.2.1 (by simp) box ht
    (by rw [m.1]; decide) (m := 3) (by rw [r]; simp [hlFitchCitedLines]) (by decide) (by decide)

/-- Theorem 10: two correct Lemmon proofs with no positional Fitch image. -/
theorem hl_theorem_10 :
    (hlVerifiedCorrect hl_ex11 ∧ ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F hl_ex11) ∧
    (hlVerifiedCorrect hl_ex12 ∧ ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlFitchImage F hl_ex12) :=
  ⟨⟨hl_correct_sources.2.1, hl_theorem_10_ex11⟩, ⟨hl_correct_sources.2.2.1, hl_theorem_10_ex12⟩⟩

/-! ## Conjecture 27 at the exact types

Sharing a discharge is a property of the proof, not of the page: renumbering cannot destroy it. -/

def hlRenumberJust (r : Int → Int) : HlJust → HlJust
  | .assumption => .assumption
  | .mp i j => .mp (r i) (r j)
  | .mt i j => .mt (r i) (r j)
  | .dn i => .dn (r i)
  | .cp i j => .cp (r i) (r j)
  | .andIntro i j => .andIntro (r i) (r j)
  | .andElim i => .andElim (r i)
  | .orIntro i => .orIntro (r i)
  | .orElim d a1 c1 a2 c2 => .orElim (r d) (r a1) (r c1) (r a2) (r c2)
  | .raa i j => .raa (r i) (r j)
  | .forallElim i => .forallElim (r i)
  | .existsIntro i => .existsIntro (r i)
  | .forallIntro i => .forallIntro (r i)
  | .existsElim m a c => .existsElim (r m) (r a) (r c)
  | .eqIntro => .eqIntro
  | .eqElim i j => .eqElim (r i) (r j)
  | .lem => .lem
  | .propTaut ms => .propTaut (ms.map r)
  | .iffIntro i j => .iffIntro (r i) (r j)
  | .iffElim i j => .iffElim (r i) (r j)
  | .qn i => .qn (r i)

theorem hlDischargePairs_renumber (r : Int → Int) (j : HlJust) :
    hlDischargePairs (hlRenumberJust r j) = (hlDischargePairs j).map fun ac => (r ac.1, r ac.2) := by
  cases j <;> rfl

def hlRelabel (r : Int → Int) (l : HlLine) : HlLine :=
  ⟨r l.hlLineNumber, l.hlFormula, hlRenumberJust r l.hlJustification, l.hlReferences.map r⟩

def hlPermuteProof (r : Int → Int) (P : HlProof) : HlProof := hlSortKey HlLine.hlLineNumber (P.map (hlRelabel r))

theorem mem_hlPermuteProof {r : Int → Int} {P : HlProof} {l : HlLine} (h : l ∈ P) :
    hlRelabel r l ∈ hlPermuteProof r P :=
  mem_hlSortKey.2 (List.mem_map_of_mem h)

theorem hlSharedDischarge_permute {P : HlProof} {r : Int → Int} (sh : hlSharedDischarge P)
    (inj : Function.Injective r) : hlSharedDischarge (hlPermuteProof r P) := by
  obtain ⟨l1, h1, l2, h2, a, b, c, p1, p2, ab⟩ := sh
  refine ⟨_, mem_hlPermuteProof h1, _, mem_hlPermuteProof h2, r a, r b, r c, ?_, ?_, fun e => ab (inj e)⟩
  · simp only [hlRelabel, hlDischargePairs_renumber, List.mem_map]; exact ⟨_, p1, rfl⟩
  · simp only [hlRelabel, hlDischargePairs_renumber, List.mem_map]; exact ⟨_, p2, rfl⟩

/-- Conjecture 27 asks for a positional image: the flattened Fitch lines are the source's lines,
in order. -/
def hlListAll2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ hlListAll2 R xs ys
  | _, _ => False

def hlPositionalImage (F : HlFitchProof) (P : HlProof) : Prop := hlListAll2 hlLineMatches (hlFlattenFitch F) P

theorem forall₂_both {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, hlListAll2 R xs ys →
    (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, R x y)
  | [], [], _ => ⟨by simp, by simp⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | x :: xs, y :: ys, ⟨h, hs⟩ => by
      have ih := forall₂_both hs
      refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
      · rcases List.mem_cons.1 hx' with rfl | hx'
        · exact ⟨y, List.mem_cons_self, h⟩
        · obtain ⟨y'', hy, hr⟩ := ih.1 x' hx'; exact ⟨y'', List.mem_cons_of_mem _ hy, hr⟩
      · rcases List.mem_cons.1 hy' with rfl | hy'
        · exact ⟨x, List.mem_cons_self, h⟩
        · obtain ⟨x'', hx, hr⟩ := ih.2 y' hy'; exact ⟨x'', List.mem_cons_of_mem _ hx, hr⟩

theorem hlPositionalImage_fitchImage {F : HlFitchProof} {P : HlProof} (h : hlPositionalImage F P) :
    hlFitchImage F P :=
  ⟨(forall₂_both h).2, (forall₂_both h).1⟩

theorem hl_no_permutation_of_c27_works {r : Int → Int} (inj : Function.Injective r) :
    ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlPositionalImage F (hlPermuteProof r hl_c27) := fun ⟨F, wf, img⟩ =>
  hlSharedDischarge_no_image (hlSharedDischarge_permute hl_c27_shared inj) ⟨F, wf, hlPositionalImage_fitchImage img⟩

theorem hl_c27_no_positional_image : ¬ ∃ F, hlFitchNestedWellFormed F ∧ hlPositionalImage F hl_c27 :=
  fun ⟨F, wf, img⟩ => hl_c27_no_image ⟨F, wf, hlPositionalImage_fitchImage img⟩

/-- **Conjecture 27** (every correct Lemmon proof can be permuted into one with a positional
Fitch image) is false at the exact types: no renumbering of `hl_c27` helps. -/
theorem hl_conjecture_27_false :
    ¬ ∀ P, hlVerifiedCorrect P → ∃ r : Int → Int, Function.Injective r ∧
      hlVerifiedCorrect (hlPermuteProof r P) ∧
      ∃ F, hlFitchNestedWellFormed F ∧ hlPositionalImage F (hlPermuteProof r P) := by
  intro C
  obtain ⟨r, inj, -, F, wf, img⟩ := C hl_c27 hl_c27_correct
  exact hl_no_permutation_of_c27_works inj ⟨F, wf, img⟩

end LF
