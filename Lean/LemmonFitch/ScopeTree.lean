/-
The scope tree of a Fitch proof (Definition 19) and Proposition 20, corrected.
The scope tree is a rooted tree, and the citation graph is a DAG.  A cited
line is visible to the citing line.  A cited subproof is a child of the node
the citing line belongs to, and its lines are not visible: Proposition 20 as
stated fails on the Section 2 proof.  Scope is the device Lemmon lacks.  A
line of a closed subproof cannot be cited again, while every Lemmon line can.
-/
import LemmonFitch.CitationGraph

namespace LF

open Graph

/-! ## Subproofs and their nesting -/

mutual
theorem subs_heads_item : ∀ (it : FItem) (path : List Nat),
    ((subsItem it path).map (fun sp => sp.1.a)).Sublist ((flatItem it path).map FLine.flNum)
  | .line _ _ _, _ => by simp [subsItem]
  | .sub a fa body, path => by
      simp only [subsItem, flatItem, List.map_cons]
      exact (subs_heads_items body (path ++ [a])).cons_cons a
theorem subs_heads_items : ∀ (its : List FItem) (path : List Nat),
    ((subsItems its path).map (fun sp => sp.1.a)).Sublist ((flatItems its path).map FLine.flNum)
  | [], _ => by simp [subsItems, flatItems]
  | it :: its, path => by
      simp only [subsItems, flatItems, List.map_append]
      exact (subs_heads_item it path).append (subs_heads_items its path)
end

/-- Distinct subproofs open at distinct lines. -/
theorem subs_heads_nodup {F : FitchProof} (wf : fitchWF F) : ((subs F).map (fun sp => sp.1.a)).Nodup :=
  (subs_heads_items F []).nodup (fitchWF_nodup wf)

mutual
theorem subs_parent_item : ∀ (it : FItem) (path : List Nat) (s : Sub) (p : List Nat),
    (s, p) ∈ subsItem it path → p = path ∨ ∃ s' p', (s', p') ∈ subsItem it path ∧ p = p' ++ [s'.a]
  | .line _ _ _, _, _, _, h => by simp [subsItem] at h
  | .sub a fa body, path, s, p, h => by
      simp only [subsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact Or.inl rfl
      · right
        rcases subs_parent_items body (path ++ [a]) s p h with rfl | ⟨s', p', h', e⟩
        · exact ⟨⟨a, fa, body⟩, path, by simp [subsItem], rfl⟩
        · exact ⟨s', p', by simp [subsItem, h'], e⟩
theorem subs_parent_items : ∀ (its : List FItem) (path : List Nat) (s : Sub) (p : List Nat),
    (s, p) ∈ subsItems its path → p = path ∨ ∃ s' p', (s', p') ∈ subsItems its path ∧ p = p' ++ [s'.a]
  | [], _, _, _, h => by simp [subsItems] at h
  | it :: its, path, s, p, h => by
      simp only [subsItems, List.mem_append] at h
      rcases h with h | h
      · rcases subs_parent_item it path s p h with e | ⟨s', p', h', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨s', p', by simp [subsItems, h'], e⟩
      · rcases subs_parent_items its path s p h with e | ⟨s', p', h', e⟩
        · exact Or.inl e
        · exact Or.inr ⟨s', p', by simp [subsItems, h'], e⟩
end

/-- A subproof sits at the top level or immediately inside another subproof. -/
theorem subs_parent {F : FitchProof} {s : Sub} {p : List Nat} (h : (s, p) ∈ subs F) :
    p = [] ∨ ∃ s' p', (s', p') ∈ subs F ∧ p = p' ++ [s'.a] :=
  subs_parent_items F [] s p h

/-! ## Definition 19 -/

/-- **Definition 19.** The scope tree of a Fitch proof.  The root `[]` stands for the
whole proof.  Each subproof is named by the assumption lines of the subproofs around it
and then its own.  An edge runs from each node to the subproofs immediately inside it. -/
def scopeTree (F : FitchProof) : Graph (List Nat) :=
  ⟨[] :: (subs F).map (fun sp => sp.2 ++ [sp.1.a]), (subs F).map (fun sp => (sp.2, sp.2 ++ [sp.1.a]))⟩

/-- **Definition 19.** A line belongs to the node its scope names.  Line `m` is visible
to line `n` when the node `m` belongs to lies on the path from the root to the node `n`
belongs to. -/
def Visible (F : FitchProof) (m n : FLine) : Prop :=
  ∃ p, (scopeTree F).PathFromTo [] n.flScope p ∧ m.flScope ∈ p

theorem mem_scopeTree_nodes {F : FitchProof} {q : List Nat} :
    q ∈ (scopeTree F).nodes ↔ q = [] ∨ ∃ s p, (s, p) ∈ subs F ∧ q = p ++ [s.a] := by
  simp only [scopeTree, List.mem_cons, List.mem_map, Prod.exists]
  constructor
  · rintro (h | ⟨s, p, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, p, h, rfl⟩
  · rintro (h | ⟨s, p, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, p, h, rfl⟩

theorem mem_scopeTree_edges {F : FitchProof} {e : List Nat × List Nat} :
    e ∈ (scopeTree F).edges ↔ ∃ s p, (s, p) ∈ subs F ∧ e = (p, p ++ [s.a]) := by
  simp only [scopeTree, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨s, p, h, rfl⟩; exact ⟨s, p, h, rfl⟩
  · rintro ⟨s, p, h, rfl⟩; exact ⟨s, p, h, rfl⟩

theorem scopeTree_closed (F : FitchProof) : (scopeTree F).Closed := by
  intro e he
  obtain ⟨s, p, h, rfl⟩ := mem_scopeTree_edges.1 he
  refine ⟨?_, mem_scopeTree_nodes.2 (Or.inr ⟨s, p, h, rfl⟩)⟩
  rcases subs_parent h with rfl | ⟨s', p', h', rfl⟩
  · exact mem_scopeTree_nodes.2 (Or.inl rfl)
  · exact mem_scopeTree_nodes.2 (Or.inr ⟨s', p', h', rfl⟩)

theorem scopeTree_root_reaches (F : FitchProof) : (scopeTree F).Reaches [] [] :=
  ⟨[[]], isPath_single.2 (mem_scopeTree_nodes.2 (Or.inl rfl)), rfl, rfl⟩

theorem scopeTree_reach {F : FitchProof} (n : Nat) : ∀ s p, (s, p) ∈ subs F → p.length = n →
    (scopeTree F).Reaches [] (p ++ [s.a]) := by
  induction n with
  | zero =>
      intro s p h hn
      have : p = [] := List.eq_nil_of_length_eq_zero hn
      subst this
      exact reaches_edge (scopeTree_root_reaches F) (mem_scopeTree_edges.2 ⟨s, [], h, rfl⟩)
        (mem_scopeTree_nodes.2 (Or.inr ⟨s, [], h, rfl⟩))
  | succ k ih =>
      intro s p h hn
      rcases subs_parent h with rfl | ⟨s', p', h', rfl⟩
      · simp at hn
      · have hp := ih s' p' h' (by simp at hn; omega)
        exact reaches_edge hp (mem_scopeTree_edges.2 ⟨s, _, h, rfl⟩)
          (mem_scopeTree_nodes.2 (Or.inr ⟨s, _, h, rfl⟩))

/-- **Proposition 20**, first half.  The scope tree of a well-formed Fitch proof is a
rooted tree. -/
theorem scopeTree_rooted {F : FitchProof} (wf : fitchWF F) : (scopeTree F).IsRootedTree [] where
  dag := by
    apply dag_of_rank_lt List.length
    intro e he
    obtain ⟨s, p, -, rfl⟩ := mem_scopeTree_edges.1 he
    simp
  root_mem := mem_scopeTree_nodes.2 (Or.inl rfl)
  one_parent := by
    intro q hq hne
    rcases mem_scopeTree_nodes.1 hq with rfl | ⟨s, p, h, rfl⟩
    · exact absurd rfl hne
    · unfold parentCount inEdges
      rw [← List.countP_eq_length_filter]
      have hcount := (subs_heads_nodup wf).count (a := s.a)
      rw [ite_eq_left (List.mem_map_of_mem (f := fun sp => sp.1.a) h)] at hcount
      rw [List.count_eq_countP] at hcount
      apply Nat.le_antisymm
      · refine Nat.le_trans ?_ (Nat.le_of_eq hcount)
        simp only [scopeTree, List.countP_map]
        apply List.countP_mono_left
        intro sp _ hsp
        simp only [Function.comp_def, beq_iff_eq] at hsp ⊢
        have := congrArg List.getLast? hsp
        simpa using this
      · exact List.countP_pos_iff.2 ⟨_, mem_scopeTree_edges.2 ⟨s, p, h, rfl⟩, by simp⟩
  reach := by
    intro q hq
    rcases mem_scopeTree_nodes.1 hq with rfl | ⟨s, p, h, rfl⟩
    · exact scopeTree_root_reaches F
    · exact scopeTree_reach p.length s p h rfl

/-! ## Visibility is the prefix order on scopes -/

theorem scopeTree_edge_prefix {F : FitchProof} {u v : List Nat} (he : (u, v) ∈ (scopeTree F).edges) :
    ∃ a, v = u ++ [a] := by
  obtain ⟨s, p, -, e⟩ := mem_scopeTree_edges.1 he
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨s.a, rfl⟩

/-- Every node on a path is a prefix of the last. -/
theorem path_prefix {F : FitchProof} : ∀ (p : List (List Nat)) (y : List Nat),
    (scopeTree F).IsPath p → p.getLast? = some y → ∀ x ∈ p, x <+: y
  | [], _, hp, _, _, _ => by simp [IsPath] at hp
  | [u], y, _, hl, x, hx => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      simp only [List.mem_singleton] at hx
      subst hl hx; exact List.prefix_refl _
  | u :: v :: rest, y, hp, hl, x, hx => by
      obtain ⟨-, huv, hp'⟩ := isPath_cons_cons.1 hp
      have ih := path_prefix (v :: rest) y hp' (by simpa using hl)
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨a, rfl⟩ := scopeTree_edge_prefix huv
        exact (List.prefix_append x [a]).trans (ih _ (by simp))
      · exact ih x hx

/-- A prefix of the last node between the first and the last lies on the path. -/
theorem prefix_on_path {F : FitchProof} : ∀ (p : List (List Nat)) (u y x : List Nat),
    (scopeTree F).IsPath p → p.head? = some u → p.getLast? = some y → u <+: x → x <+: y → x ∈ p
  | [], _, _, _, hp, _, _, _, _ => by simp [IsPath] at hp
  | [a], u, y, x, _, hh, hl, hux, hxy => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hh hl
      have := hux.eq_of_length (Nat.le_antisymm hux.length_le hxy.length_le)
      simp [this]
  | a :: b :: rest, u, y, x, hp, hh, hl, hux, hxy => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      by_cases hx : x = a
      · simp [hx]
      · obtain ⟨-, hab, hp'⟩ := isPath_cons_cons.1 hp
        obtain ⟨c, rfl⟩ := scopeTree_edge_prefix hab
        have hlen : (a ++ [c]).length ≤ x.length := by
          have h1 := hux.length_le
          have h2 : x.length ≠ a.length := fun e => hx (hux.eq_of_length e.symm).symm
          simp; omega
        have hby : a ++ [c] <+: y := path_prefix ((a ++ [c]) :: rest) y hp' (by simpa using hl) _ (by simp)
        have hbx : a ++ [c] <+: x := List.prefix_of_prefix_length_le hby hxy hlen
        exact List.mem_cons_of_mem _ (prefix_on_path ((a ++ [c]) :: rest) (a ++ [c]) y x hp' rfl
          (by simpa using hl) hbx hxy)

theorem scope_last_eq {F : FitchProof} {fl : FLine} (wf : fitchWF F) (hfl : fl ∈ flatten F)
    {A : List Nat} {x : Nat} (hs : fl.flScope = A ++ [x]) :
    ∃ s q, (s, q) ∈ subs F ∧ s.a = x ∧ q = A := by
  have hx : x ∈ fl.flScope := by rw [hs]; simp
  obtain ⟨s, q, h, ha, hf⟩ := scope_mem_sub_items F [] hfl hx (by simp)
  refine ⟨s, q, h, ha, ?_⟩
  have pre := flatSub_scope hf
  rw [hs, ha] at pre
  have srt := flScope_sorted wf hfl
  rw [hs, List.pairwise_append] at srt
  have xA : x ∉ A := fun h => Nat.lt_irrefl x (srt.2.2 x h x (by simp))
  by_cases hl : (q ++ [x]).length = (A ++ [x]).length
  · have := pre.eq_of_length hl
    simpa using this
  · have hle : (q ++ [x]).length ≤ A.length := by have := pre.length_le; simp at this hl ⊢; omega
    have := List.prefix_of_prefix_length_le pre (List.prefix_append A [x]) hle
    exact absurd (this.subset (by simp)) xA

/-- The scope of a line names a node of the scope tree. -/
theorem flScope_node {F : FitchProof} {fl : FLine} (wf : fitchWF F) (hfl : fl ∈ flatten F) :
    fl.flScope ∈ (scopeTree F).nodes := by
  rcases List.eq_nil_or_concat fl.flScope with h | ⟨A, x, h⟩
  · exact mem_scopeTree_nodes.2 (Or.inl h)
  · rw [List.concat_eq_append] at h
    obtain ⟨s, q, hsq, ha, rfl⟩ := scope_last_eq wf hfl h
    exact mem_scopeTree_nodes.2 (Or.inr ⟨s, q, hsq, by rw [h, ha]⟩)

/-- **Visibility is the prefix order.** Line `m` is visible to line `n` exactly when the
scope of `m` is a prefix of the scope of `n`. -/
theorem visible_iff {F : FitchProof} (wf : fitchWF F) {fm fl : FLine} (hfl : fl ∈ flatten F) :
    Visible F fm fl ↔ fm.flScope <+: fl.flScope := by
  constructor
  · rintro ⟨p, ⟨hp, -, hl⟩, hx⟩
    exact path_prefix p _ hp hl _ hx
  · intro hpre
    obtain ⟨p, hp⟩ := (scopeTree_rooted wf).reach fl.flScope (flScope_node wf hfl)
    exact ⟨p, hp, prefix_on_path p [] fl.flScope fm.flScope hp.1 hp.2.1 hp.2.2 (List.nil_prefix) hpre⟩

/-! ## Proposition 20, corrected -/

/-- The citation graph of a Fitch proof: an edge `m → n` for each line `m` that line `n`
cites, a subproof citation `a–c` citing lines `a` and `c`. -/
def fitchCitationGraph (F : FitchProof) : Graph Nat :=
  ⟨(flatten F).map FLine.flNum,
   (flatten F).flatMap (fun fl =>
     (fl.flRule.citedLines ++ fl.flRule.citedSubs.flatMap (fun s => [s.1, s.2])).map (fun m => (m, fl.flNum)))⟩

theorem citedSubs_lt {F : FitchProof} {fl : FLine} {s : Subref} (wf : fitchWF F) (hfl : fl ∈ flatten F)
    (hs : s ∈ fl.flRule.citedSubs) : s.1 ≤ s.2 ∧ s.2 < fl.flNum := by
  have cok : citationOK F fl = true := List.all_eq_true.1 wf.2.2.2.2.2.2 fl hfl
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cok
  refine ⟨?_, (cok.2 s hs).1⟩
  obtain ⟨a, c⟩ := s
  obtain ⟨t, tp, ta, tc⟩ := subrefs_subs_proof (citationOK_subs wf hfl hs)
  have := sub_head_le_last wf tp
  simp only at ta tc ⊢; omega

/-- **Proposition 20, corrected.** For a well-formed Fitch proof: the scope tree is a
rooted tree and the citation graph is a DAG; every cited line is visible to the citing
line; and every cited subproof is a child of the node the citing line belongs to. -/
theorem proposition_20_graph {F : FitchProof} (wf : fitchWF F) :
    (scopeTree F).IsRootedTree [] ∧ (fitchCitationGraph F).IsDAG ∧
    (∀ fl ∈ flatten F, ∀ m ∈ fl.flRule.citedLines, ∃ fm ∈ flatten F, fm.flNum = m ∧ Visible F fm fl) ∧
    (∀ fl ∈ flatten F, ∀ s ∈ fl.flRule.citedSubs, (fl.flScope, fl.flScope ++ [s.1]) ∈ (scopeTree F).edges) := by
  refine ⟨scopeTree_rooted wf, ?_, ?_, ?_⟩
  · apply dag_of_rank_lt id
    intro e he
    simp only [fitchCitationGraph, List.mem_flatMap, List.mem_map, List.mem_append] at he
    obtain ⟨fl, hfl, m, hm, rfl⟩ := he
    show m < fl.flNum
    rcases hm with hm | ⟨s, hs, hm⟩
    · exact (proposition_20 wf hfl hm).1
    · have := citedSubs_lt wf hfl hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      omega
  · intro fl hfl m hm
    obtain ⟨-, fm, hf, pre⟩ := proposition_20 wf hfl hm
    obtain ⟨fln, hfm⟩ := findFL_some hf
    exact ⟨fm, hfm, fln, (visible_iff wf hfl).2 pre⟩
  · intro fl hfl s hs
    obtain ⟨a, c⟩ := s
    obtain ⟨t, tp, ta, -⟩ := subrefs_subs_proof (citationOK_subs wf hfl hs)
    exact mem_scopeTree_edges.2 ⟨t, _, tp, by simp [ta]⟩

/-- Proposition 20 as stated fails: `CP 2–3` in the Section 2 proof cites line 3, which
belongs to the closed subproof and is not visible to line 4. -/
theorem proposition_20_literal_fails :
    fitchWF sec2Fitch ∧ (3, 4) ∈ (fitchCitationGraph sec2Fitch).edges ∧
    ∃ fm ∈ flatten sec2Fitch, ∃ fl ∈ flatten sec2Fitch, fm.flNum = 3 ∧ fl.flNum = 4 ∧
      ¬ Visible sec2Fitch fm fl := by
  have wf : fitchWF sec2Fitch := by decide +kernel
  refine ⟨wf, by decide +kernel, ⟨3, .conj Pf Qf, .andIntro 1 2, [2]⟩, by decide +kernel,
    ⟨4, .impl Qf (.conj Pf Qf), .cp (2, 3), []⟩, by decide +kernel, rfl, rfl, ?_⟩
  rw [visible_iff wf (by decide +kernel)]
  decide

/-- Scope is the device Lemmon lacks.  Line 3 of the Section 2 proof cannot be cited by
a new last line in Fitch; in the Lemmon proof it can (Proposition 18). -/
theorem fitch_line_unavailable :
    fitchCorrect sec2Fitch ∧
    ¬ fitchCorrect (sec2Fitch ++ [.line 5 (.disj (.conj Pf Qf) Rf) (.orIntroL 3)]) ∧
    lemmonCorrect (sec2Lemmon ++ [⟨5, .disj (.conj Pf Qf) Rf, .orIntroL 3, ⦃1, 2⦄⟩]) := by
  decide +kernel

end LF
