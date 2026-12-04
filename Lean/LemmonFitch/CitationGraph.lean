/-
The citation graph of a Lemmon proof (Definition 17).  It is a DAG, and every
line is available to every later line (Proposition 18).  The derivation that
the unfolding translation builds is the unfolding of this graph from the last
line, once two corrections are made.  A citation counts once per argument
position (line 4 of Example 12 cites line 2 twice).  The citation of a
discharged assumption, the `2` of `2,4 CP`, is left out, since it binds
rather than supplies a subderivation.
-/
import LemmonFitch.Graph
import LemmonFitch.RoundTrip

namespace LF

open Graph

/-! ## Definition 17 and Proposition 18 -/

/-- **Definition 17.** The citation graph of a Lemmon proof: the lines, with an edge
`m → n` for each citation of line `m` by line `n`. -/
def citationGraph (P : LemmonProof) : Graph Nat :=
  ⟨P.map PLine.lineNumber,
   P.flatMap (fun l => l.justification.citedLines.map (fun m => (m, l.lineNumber)))⟩

theorem mem_citationGraph_edges {P : LemmonProof} {e : Nat × Nat} :
    e ∈ (citationGraph P).edges ↔ ∃ l ∈ P, ∃ m ∈ l.justification.citedLines, e = (m, l.lineNumber) := by
  simp only [citationGraph, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨l, hl, m, hm, rfl⟩; exact ⟨l, hl, m, hm, rfl⟩
  · rintro ⟨l, hl, m, hm, rfl⟩; exact ⟨l, hl, m, hm, rfl⟩

/-- **Proposition 18**, first half.  The citation graph of a correct Lemmon proof is a
DAG whose edges join lines of the proof. -/
theorem citationGraph_dag {P : LemmonProof} (corr : lemmonCorrect P) :
    (citationGraph P).IsDAG ∧ (citationGraph P).Closed := by
  constructor
  · apply dag_of_rank_lt id
    intro e he
    obtain ⟨l, hl, m, hm, rfl⟩ := mem_citationGraph_edges.1 he
    exact (proposition_18 corr hl hm).1
  · intro e he
    obtain ⟨l, hl, m, hm, rfl⟩ := mem_citationGraph_edges.1 he
    refine ⟨?_, List.mem_map_of_mem hl⟩
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (proposition_18 corr hl hm).2
    obtain ⟨e1, e2⟩ := lookupLine_some hl'
    exact List.mem_map.2 ⟨l', e2, e1⟩

theorem checkFromGen_append (A : AsmSrc) (l : PLine) :
    ∀ (E P : LemmonProof), checkFromGen A E (P ++ [l]) = (checkFromGen A E P && lineOKGen A (E ++ P) l)
  | E, [] => by simp [checkFromGen]
  | E, x :: P => by
      simp only [List.cons_append, checkFromGen, checkFromGen_append A l (E ++ [x]) P,
        List.append_assoc, List.nil_append, Bool.and_assoc]

/-- **Proposition 18**, second half.  Any line of a correct Lemmon proof may be cited by
a new last line; nothing in the notation makes a line unavailable. -/
theorem lemmon_line_available {P : LemmonProof} (corr : lemmonCorrect P) {l : PLine} (hl : l ∈ P)
    {N : Nat} (hN : ∀ l' ∈ P, l'.lineNumber < N) (ψ : Fm) :
    lemmonCorrect (P ++ [⟨N, .disj l.formula ψ, .orIntroL l.lineNumber,
      depsOf (depsAt P) (.orIntroL l.lineNumber) N⟩]) := by
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨corr.1, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 ha
    rw [hb]; exact hN l' hl'
  · unfold checkFrom
    rw [checkFromGen_append, List.nil_append]
    simp only [corr.2, Bool.true_and]
    simp [lineOKGen, Just.citedLines, ruleOK, fmAt, lookupLine_mem nd hl]

/-! ## The graph the derivation unfolds -/

/-- The lines a justification takes as subderivations: its citations, less those of
the assumptions it discharges, in order. -/
def Just.premCites : Just → List Nat
  | .cp _ c | .raa _ c => [c]
  | .orElim d _ c1 _ c2 => [d, c1, c2]
  | .existsElim m _ c => [m, c]
  | j => j.citedLines

theorem premCites_sublist (j : Just) : j.premCites.Sublist j.citedLines := by
  cases j <;> simp [Just.premCites, Just.citedLines]

/-- A citation that is not a subderivation is a discharged assumption. -/
theorem mem_citedLines {j : Just} {m : Nat} :
    m ∈ j.citedLines ↔ m ∈ j.premCites ∨ m ∈ j.dischargePairs.map Prod.fst := by
  cases j <;> simp [Just.premCites, Just.citedLines, Just.dischargePairs] <;> omega

/-- The subderivations of line `n`. -/
def premSucc (P : LemmonProof) (n : Nat) : List Nat :=
  ((lookupLine P n).map (fun l => l.justification.premCites)).getD []

/-- The graph the derivation unfolds: each line points to its subderivations, once per
argument position.  It is Definition 17's graph turned round, without the citations of
discharged assumptions. -/
def derivGraph (P : LemmonProof) : Graph Nat := ofSucc (P.map PLine.lineNumber) (premSucc P)

theorem flatMap_congr_mem {β γ : Type} {L : List β} {f g : β → List γ} (h : ∀ x ∈ L, f x = g x) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem flatMap_sublist {β γ : Type} {L : List β} {f g : β → List γ}
    (h : ∀ x ∈ L, (f x).Sublist (g x)) : (L.flatMap f).Sublist (L.flatMap g) := by
  induction L with
  | nil => simp
  | cons x L ih =>
      simp only [List.flatMap_cons]
      exact (h x (by simp)).append (ih (fun y hy => h y (by simp [hy])))

theorem derivGraph_edges {P : LemmonProof} (nd : (P.map PLine.lineNumber).Nodup) :
    (derivGraph P).edges =
      P.flatMap (fun l => l.justification.premCites.map (fun m => (l.lineNumber, m))) := by
  simp only [derivGraph, ofSucc, List.flatMap_map]
  apply flatMap_congr_mem
  intro l hl
  simp [premSucc, lookupLine_mem nd hl]

/-- The derivation graph is a sublist of the citation graph turned round. -/
theorem derivGraph_sublist {P : LemmonProof} (nd : (P.map PLine.lineNumber).Nodup) :
    (derivGraph P).edges.Sublist (citationGraph P).reverse.edges := by
  rw [derivGraph_edges nd]
  simp only [citationGraph, reverse, List.map_flatMap, List.map_map]
  apply flatMap_sublist
  intro l _
  exact ((premCites_sublist l.justification).map _).trans (by simp [Function.comp_def])

/-! ## The unfolding theorem -/

/-- A derivation as a tree of formulas, children in order. -/
def Deriv.toTree : Deriv → RTree Fm
  | .assume φ _ | .premise φ _ | .eqIntro φ => .node φ []
  | .mp φ d1 d2 | .botI φ d1 d2 | .andIntro φ d1 d2 | .iffIntro φ d1 d2 | .eqElim φ d1 d2 =>
      .node φ [d1.toTree, d2.toTree]
  | .cp φ _ _ d1 | .raa φ _ _ d1 | .dn φ d1 | .andElimL φ d1 | .andElimR φ d1 | .orIntroL φ d1
  | .orIntroR φ d1 | .iffElimL φ d1 | .iffElimR φ d1 | .forallElim φ d1 | .forallIntro φ d1
  | .existsIntro φ d1 | .reit φ d1 => .node φ [d1.toTree]
  | .orElim φ d0 _ _ d1 _ _ d2 => .node φ [d0.toTree, d1.toTree, d2.toTree]
  | .existsElim φ d0 _ _ d1 => .node φ [d0.toTree, d1.toTree]

/-- The formula of line `n`. -/
def fmOf (P : LemmonProof) (n : Nat) : Fm := (fmAt P n).getD .bot

/-- One step of unfolding builds a node whose children are the subderivations. -/
theorem mkNode_tree {P : LemmonProof} {n : Nat} {l : PLine} {rec : Nat → Option Deriv} {d : Deriv}
    (h : mkNode P n l rec = some d) :
    ∃ ds : List Deriv, l.justification.premCites.map rec = ds.map some ∧
      d.toTree = .node l.formula (ds.map Deriv.toTree) := by
  unfold mkNode at h
  cases hj : l.justification <;> rw [hj] at h <;> simp only [Just.premCites, Just.citedLines] <;>
    simp [Option.bind_eq_some_iff] at h
  all_goals first
    | (obtain ⟨a, ha, b, hb, c, hc, d', hd, e, he, rfl⟩ := h
       refine ⟨[a, c, e], ?_, ?_⟩ <;> simp [ha, hc, he, Deriv.toTree]
       done)
    | (obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
       refine ⟨[a, c], ?_, ?_⟩ <;> simp [ha, hc, Deriv.toTree]
       done)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := h
       refine ⟨[b], ?_, ?_⟩ <;> simp [hb, Deriv.toTree]
       done)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := h
       refine ⟨[a, b], ?_, ?_⟩ <;> simp [ha, hb, Deriv.toTree]
       done)
    | (obtain ⟨a, ha, rfl⟩ := h
       refine ⟨[a], ?_, ?_⟩ <;> simp [ha, Deriv.toTree]
       done)
    | (subst h
       refine ⟨[], rfl, ?_⟩
       split <;> simp [Deriv.toTree]
       done)
    | (subst h
       exact ⟨[], rfl, rfl⟩)

theorem map_some_eq {β γ ε : Type} {f : β → Option γ} {g : γ → ε} {h : β → ε} :
    ∀ {L : List β} {ds : List γ}, L.map f = ds.map some →
      (∀ m ∈ L, ∀ d, f m = some d → g d = h m) → ds.map g = L.map h
  | [], [], _, _ => rfl
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
  | m :: L, d :: ds, e, H => by
      simp only [List.map_cons, List.cons.injEq] at e ⊢
      exact ⟨H m (by simp) d e.1, map_some_eq e.2 (fun m' hm' => H m' (by simp [hm']))⟩

theorem unfoldD_tree {P : LemmonProof} (nd : (P.map PLine.lineNumber).Nodup) :
    ∀ k n d, unfoldD k P n = some d → d.toTree = ((derivGraph P).unfold k n).map (fmOf P)
  | 0, n, d, h => by simp [unfoldD] at h
  | k + 1, n, d, h => by
      simp only [unfoldD, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hm⟩ := h
      obtain ⟨ln, lm⟩ := lookupLine_some hl
      have hs : (derivGraph P).succ n = l.justification.premCites := by
        rw [derivGraph, succ_ofSucc nd (by rw [← ln]; exact List.mem_map_of_mem lm)]
        simp [premSucc, hl]
      have hf : fmOf P n = l.formula := by simp [fmOf, fmAt, hl]
      obtain ⟨ds, hds, ht⟩ := mkNode_tree hm
      rw [ht, Graph.unfold, RTree.map_node, hs, hf, List.map_map]
      congr 1
      exact map_some_eq hds (fun m _ d hd => unfoldD_tree nd k m d hd)

/-- **The unfolding theorem.** The derivation of a correct Lemmon proof is the unfolding
of its derivation graph from the last line, each node carrying its line's formula. -/
theorem toDerivation_unfolds {P : LemmonProof} {d : Deriv} (h : toDerivation P = .inr d) :
    d.toTree = ((derivGraph P).unfold (rootLine P + 1) (rootLine P)).map (fmOf P) := by
  unfold toDerivation at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, Decidable.not_not] at hc
    have nd : (P.map PLine.lineNumber).Nodup := hc.2.1.imp Nat.ne_of_lt
    split at h
    · cases h
    · rename_i d' hd'
      cases h
      exact unfoldD_tree nd _ _ _ hd'

/-! ## The two corrections, on the paper's examples -/

/-- The derivation the unfolding translation builds, as a tree of formulas. -/
def derivTree (P : LemmonProof) : RTree Fm :=
  match toDerivation P with
  | .inr d => d.toTree
  | .inl _ => .node .bot []

/-- Line 4 of Example 12 cites line 2 twice, and the derivation has two copies of it:
seven nodes.  With each edge listed once, the unfolding has six. -/
theorem ex12_needs_multiplicity :
    (derivTree ex12).size = 7 ∧
    ((derivGraph ex12).unfold (rootLine ex12 + 1) (rootLine ex12)).size = 7 ∧
    ((derivGraph ex12).simple.unfold (rootLine ex12 + 1) (rootLine ex12)).size = 6 := by
  decide +kernel

/-- In `2,3 CP` the `2` binds: it is not a subderivation.  With it as an edge, the
unfolding of the Section 2 proof has five nodes; the derivation has four. -/
theorem sec2_binder_not_child :
    (derivTree sec2Lemmon).size = 4 ∧
    ((citationGraph sec2Lemmon).reverse.unfold (rootLine sec2Lemmon + 1) (rootLine sec2Lemmon)).size = 5 := by
  decide +kernel

/-- Definitions 16 and 17 as written (edges as a set, every citation an edge) unfold
neither example into its derivation. -/
theorem literal_unfolding_fails :
    (((citationGraph sec2Lemmon).reverse.simple.unfold (rootLine sec2Lemmon + 1)
      (rootLine sec2Lemmon)).map (fmOf sec2Lemmon)).labels ≠ (derivTree sec2Lemmon).labels ∧
    (((citationGraph ex12).reverse.simple.unfold (rootLine ex12 + 1)
      (rootLine ex12)).map (fmOf ex12)).labels ≠ (derivTree ex12).labels := by
  decide +kernel

end LF
