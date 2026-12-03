/-
Port of LF_HLW_Theorem4.thy: Propositions 5 and 18, Theorem 4 (forward), and Corollary 6
at the exact types.
-/
import LemmonFitch.HL.ConstructCorrect
import LemmonFitch.HL.FitchSemantics

namespace LF
open HlFormula HlTerm HlLine

/-! ## Proposition 18: citations point backwards to existing lines -/

theorem hl_proposition_18 {P : HlProof} {l : HlLine} {m : Int} (correct : hlCorrect P = true) (hl : l ∈ P)
    (hm : m ∈ hlCitedLines l.hlJustification) : m < l.hlLineNumber ∧ (hlLookupLine P m).isSome = true := by
  have ok : hlLineOK P l = true := List.all_eq_true.1 correct l hl
  simp only [hlLineOK, hlStructureOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.2 m hm, hlRuleOKG_cited_exists (src := hlDepSrc) ?_ hm⟩
  rw [hlRuleOKG_hlDepSrc]; exact ok.2

/-! ## Proposition 5: reconstructed dependencies lie within scope -/

/-- A box that concludes at the top records its last line at the box's own scope. -/
theorem hlFitchScopeRecord_last_line {T : ISet} {F : HlFitchProof} {c : Int} (top : hlConcludesAtTop F = true)
    (hc : (hlFitchLineNumbers F).getLast? = some c) : (c, T) ∈ hlFitchScopeRecord T F := by
  unfold hlConcludesAtTop at top
  split at top
  · cases top
  · rename_i hne
    rcases h : F.getLast? with _ | i
    · rw [List.getLast?_eq_none_iff.1 h] at hc; cases hc
    · obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.1 h
      cases i with
      | sub a p b => exact absurd h (hne a p b)
      | line n p r =>
          simp [hlFitchLineNumbers, hlFitchItemLineNumbers] at hc
          subst hc
          simp [hlFitchScopeRecord_append, hlFitchScopeRecord, hlFitchScopeRecordItem]

theorem hlFitchNestingFrom_deps_in_scope (D : Int → ISet) :
    ∀ (F : HlFitchProof) (depth : Nat) (visible : ISet) (boxes : List HlSubref) (S : ISet),
    hlFitchNestingFrom depth visible boxes F = true →
    (∀ t ∈ hlFlattenFitch F, D t.1 = hlFitchDependenciesOf D t.2.2 t.1) →
    (∀ m ∈ visible, ∀ x ∈ D m, x ∈ S) → (∀ q ∈ boxes, ∀ x ∈ (D q.2).erase q.1, x ∈ S) →
    (depth = 0 → ∀ n ∈ hlFitchPremiseNumbers F, n ∈ S) →
    ∀ q ∈ hlFitchScopeRecord S F, ∀ x ∈ D q.1, x ∈ q.2
  | [], _, _, _, _, _, _, _, _, _ => by simp [hlFitchScopeRecord]
  | .line n p r :: rest, depth, visible, boxes, S, nest, fix, vis, bx, pre => by
      rw [hlNesting_line] at nest
      obtain ⟨⟨na, np, cits, subs⟩, tail⟩ := nest
      have eq : D n = hlFitchDependenciesOf D r n := fix (n, p, r) (by simp [hlFlattenFitch, hlFlattenFitchItem])
      have line : ∀ x ∈ D n, x ∈ S := by
        intro x hx
        rw [eq] at hx
        cases r with
        | assume => exact absurd rfl na
        | premise =>
            rw [hlFitchDependenciesOf, ISet.mem_single] at hx; rw [hx]
            exact pre (np rfl) n (by simp [hlFitchPremiseNumbers])
        | cp s | raa s =>
            obtain ⟨a, c⟩ := s
            simp only [hlFitchDependenciesOf] at hx
            exact bx (a, c) (subs (a, c) (by simp [hlFitchCitedSubs])) x hx
        | orE d s1 s2 =>
            obtain ⟨a1, c1⟩ := s1; obtain ⟨a2, c2⟩ := s2
            simp only [hlFitchDependenciesOf, ISet.mem_union] at hx
            rcases hx with (h | h) | h
            · exact vis d (cits d (by simp [hlFitchCitedLines])) x h
            · exact bx (a1, c1) (subs _ (by simp [hlFitchCitedSubs])) x h
            · exact bx (a2, c2) (subs _ (by simp [hlFitchCitedSubs])) x h
        | existsE m s =>
            obtain ⟨a, c⟩ := s
            simp only [hlFitchDependenciesOf, ISet.mem_union] at hx
            rcases hx with h | h
            · exact vis m (cits m (by simp [hlFitchCitedLines])) x h
            · exact bx (a, c) (subs _ (by simp [hlFitchCitedSubs])) x h
        | _ =>
            simp only [hlFitchDependenciesOf, ISet.mem_sUnion, List.mem_map] at hx
            obtain ⟨s, ⟨m, hm, rfl⟩, h⟩ := hx
            exact vis m (cits m hm) x h
      have IH := hlFitchNestingFrom_deps_in_scope D rest depth (visible.insert n) boxes S tail
        (fun t ht => fix t (by simp [hlFlattenFitch, hlFlattenFitchItem, ht]))
        (fun m hm => by
          rw [ISet.mem_insert] at hm
          rcases hm with rfl | hm
          · exact line
          · exact vis m hm) bx
        (fun h0 k hk => pre h0 k (by
          simp only [hlFitchPremiseNumbers]; split <;> simp [hk]))
      intro q hq
      simp only [hlFitchScopeRecord, hlFitchScopeRecordItem, List.cons_append, List.nil_append,
        List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact line
      · exact IH q hq
  | .sub a p body :: rest, depth, visible, boxes, S, nest, fix, vis, bx, pre => by
      rw [hlNesting_sub] at nest
      obtain ⟨⟨top, nb⟩, tail⟩ := nest
      have head : D a = ISet.single a := by
        have := fix (a, p, .assume) (by simp [hlFlattenFitch, hlFlattenFitchItem])
        simpa [hlFitchDependenciesOf] using this
      have IHb := hlFitchNestingFrom_deps_in_scope D body (depth + 1) (visible.insert a) [] (S.insert a) nb
        (fun t ht => fix t (by simp [hlFlattenFitch, hlFlattenFitchItem, ht]))
        (fun m hm x hx => by
          rw [ISet.mem_insert] at hm ⊢
          rcases hm with rfl | hm
          · rw [head, ISet.mem_single] at hx; exact .inl hx
          · exact .inr (vis m hm x hx))
        (by simp) (fun h => absurd h (Nat.succ_ne_zero _))
      have last : ∀ x ∈ (D (hlSubLastLine a body)).erase a, x ∈ S := by
        intro x hx
        rw [ISet.mem_erase] at hx
        unfold hlSubLastLine at hx
        split at hx
        · rw [head, ISet.mem_single] at hx; exact absurd hx.1 hx.2
        · rename_i c hc
          have := IHb _ (hlFitchScopeRecord_last_line top hc) x hx.1
          rw [ISet.mem_insert] at this
          exact this.resolve_left hx.2
      have IHr := hlFitchNestingFrom_deps_in_scope D rest depth visible ((a, hlSubLastLine a body) :: boxes) S tail
        (fun t ht => fix t (by simp [hlFlattenFitch, hlFlattenFitchItem, ht])) vis
        (fun q hq => by
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact last
          · exact bx q hq)
        (fun h0 k hk => pre h0 k (by simpa [hlFitchPremiseNumbers] using hk))
      intro q hq
      simp only [hlFitchScopeRecord, hlFitchScopeRecordItem, List.cons_append, List.mem_cons,
        List.mem_append] at hq
      rcases hq with rfl | hq | hq
      · intro x hx; rw [head, ISet.mem_single] at hx; simp [hx]
      · exact IHb q hq
      · exact IHr q hq
termination_by F => sizeOf F

theorem hl_proposition_5 {F : HlFitchProof} (wf : hlFitchNestedWellFormed F) {l : HlLine} (hl : l ∈ δH F) :
    ∀ x ∈ l.hlReferences, x ∈ hlFitchScopeOf F l.hlLineNumber := by
  obtain ⟨nest, -, -, sorted, -⟩ := wf
  have nd := sorted.imp Int.ne_of_lt
  have ndQ : ((δH F).map hlLineNumber).Nodup := by rw [hlFitchToLemmon_numbers]; exact nd
  have fix := (hlFitchToLemmon_itemsCtx nest sorted (G := F) fun _ h => h).2.2
  have inscope := hlFitchNestingFrom_deps_in_scope (hlRefsF (δH F)) F 0 ∅ [] _ nest fix (by simp) (by simp)
    (fun _ n hn => ISet.mem_ofList.2 hn)
  have : l.hlLineNumber ∈ (hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) F).map (·.1) := by
    rw [hlFitchScopeRecord_numbers, ← hlFitchToLemmon_numbers]; exact List.mem_map_of_mem hl
  obtain ⟨⟨m, T⟩, hq, rfl⟩ := List.mem_map.1 this
  rw [hlFitchScopeOf_record nd hq]
  intro x hx
  refine inscope _ hq x ?_
  simp [hlRefsF, hlLookupLine_self ndQ hl, hx]

/-! ## Theorem 4, forward -/

/-- A Fitch proof checked on its own terms: nested well-formed, and every line passes its
rule with the eigenconstant conditions read against the assumptions in scope. -/
def hlFitchScopeCorrect (F : HlFitchProof) : Prop :=
  hlFitchNestedWellFormed F ∧ hlCorrectG (hlScopeSrc F) (δH F) = true

theorem hlRuleEigenConstants_dep_scope {F : HlFitchProof} (wf : hlFitchNestedWellFormed F) {l : HlLine}
    (hl : l ∈ δH F) :
    ∀ x ∈ hlRuleEigenConstants hlDepSrc (δH F) l, x ∈ hlRuleEigenConstants (hlScopeSrc F) (δH F) l := by
  unfold hlRuleEigenConstants
  split
  · exact hlAssumptionConstants_mono (hl_proposition_5 wf hl)
  · split
    · rename_i la lc _ hlc
      refine hlReferencedConstants_mono fun x hx => ?_
      simp only [hlDepSrc, hlScopeSrc, ISet.mem_erase] at hx ⊢
      exact ⟨hl_proposition_5 wf (hlLookupLine_in_set hlc) x hx.1, hx.2⟩
    · simp
  · simp

theorem hl_theorem_4_forward {F : HlFitchProof} (h : hlFitchScopeCorrect F) : hlVerifiedCorrect (δH F) := by
  obtain ⟨wf, scope⟩ := h
  have correct : hlCorrect (δH F) = true := by
    simp only [hlCorrect, List.all_eq_true]
    intro l hl
    have ok := List.all_eq_true.1 scope l hl
    simp only [hlLineOKG, Bool.and_eq_true] at ok
    have dep := hlRuleOKG_eigen_antitone ok.2 (hlRuleEigenConstants_dep_scope wf hl)
    rw [hlRuleOKG_hlDepSrc] at dep
    simp [hlLineOK, ok.1, dep]
  exact ⟨correct, hlFitchToLemmon_dependencyClosed F, hlFitchToLemmon_canonicalOrder wf.2.2.1 wf.2.2.2.1⟩

/-! ## The displayed premises bound the sequent -/

theorem hlFitchPremiseNumbers_flatten {n : Int} : ∀ {F : HlFitchProof}, n ∈ hlFitchPremiseNumbers F →
    ∃ p, (n, p, .premise) ∈ hlFlattenFitch F ∧ p ∈ hlFitchPremises F
  | [], h => by simp [hlFitchPremiseNumbers] at h
  | .line m q r :: F, h => by
      simp only [hlFitchPremiseNumbers] at h
      split at h
      · rename_i hr
        subst hr
        rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨q, by simp [hlFlattenFitch, hlFlattenFitchItem], by simp [hlFitchPremises]⟩
        · obtain ⟨p, h1, h2⟩ := hlFitchPremiseNumbers_flatten h
          exact ⟨p, by simp [hlFlattenFitch, hlFlattenFitchItem, h1], by simp [hlFitchPremises, h2]⟩
      · rename_i hr
        obtain ⟨p, h1, h2⟩ := hlFitchPremiseNumbers_flatten h
        exact ⟨p, by simp [hlFlattenFitch, hlFlattenFitchItem, h1], by simp [hlFitchPremises, hr, h2]⟩
  | .sub a q b :: F, h => by
      obtain ⟨p, h1, h2⟩ := hlFitchPremiseNumbers_flatten (F := F) (by simpa [hlFitchPremiseNumbers] using h)
      exact ⟨p, by simp [hlFlattenFitch, hlFlattenFitchItem, h1], by simp [hlFitchPremises, h2]⟩

theorem hlNodup_map_fst {β : Type} {k : Int} {p' : β} : ∀ {L : List (Int × β)}, (L.map (·.1)).Nodup →
    ∀ {t : Int × β}, t ∈ L → (k, p') ∈ L → t.1 = k → t.2 = p'
  | [], _, _, h, _, _ => by cases h
  | u :: L, nd, t, ht, hk, e => by
      rw [List.map_cons, List.nodup_cons] at nd
      rw [List.mem_cons] at ht hk
      rcases ht with rfl | ht <;> rcases hk with hk | hk
      · rw [← hk]
      · exact absurd (e ▸ List.mem_map_of_mem (f := (·.1)) hk) nd.1
      · exact absurd (hk ▸ e ▸ List.mem_map_of_mem (f := (·.1)) ht) nd.1
      · exact hlNodup_map_fst nd.2 ht hk e

theorem hlFitchNestedWellFormed_premiseClosed {F : HlFitchProof} (wf : hlFitchNestedWellFormed F) :
    hlFitchPremiseClosed F = true := by
  have nd := wf.2.2.2.1.imp Int.ne_of_lt
  have ndQ : ((δH F).map hlLineNumber).Nodup := by rw [hlFitchToLemmon_numbers]; exact nd
  simp only [hlFitchPremiseClosed, List.all_eq_true, decide_eq_true_eq]
  intro p hp
  unfold hlOpenPremises at hp
  split at hp
  · simp at hp
  rename_i last hlast
  have lastin : last ∈ δH F := List.mem_of_getLast? hlast
  have lastnum : (hlFitchLineNumbers F).getLast? = some last.hlLineNumber := by
    rw [← hlFitchToLemmon_numbers, List.getLast?_map, hlast]; rfl
  have scope : hlFitchScopeOf F last.hlLineNumber = ISet.ofList (hlFitchPremiseNumbers F) :=
    hlFitchScopeOf_record nd (hlFitchScopeRecord_last_line wf.2.2.2.2 lastnum)
  have deps := hl_proposition_5 wf lastin
  rw [scope] at deps
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨l, ⟨hl, lr, -⟩, rfl⟩ := hp
  obtain ⟨p', flat, hp'⟩ := hlFitchPremiseNumbers_flatten (ISet.mem_ofList.1 (deps _ lr))
  have trip : (l.hlLineNumber, l.hlFormula, l.hlJustification) ∈
      (hlFlattenFitch F).map fun t => (t.1, t.2.1, hlToLemmonRule t.2.2) := by
    rw [← hlFitchToLemmon_triples]; exact List.mem_map_of_mem hl
  obtain ⟨t, ht, et⟩ := List.mem_map.1 trip
  have ndF : ((hlFlattenFitch F).map (·.1)).Nodup := by rw [hlFlattenFitch_numbers]; exact nd
  simp only [Prod.mk.injEq] at et
  have := hlNodup_map_fst ndF ht flat et.1
  rw [← et.2.1, show t.2.1 = p' from congrArg Prod.fst this]; exact hp'

/-! ## The two guards of `hlFitchCorrect` are redundant -/

theorem hlFitchCorrect_iff_scopeCorrect (F : HlFitchProof) : hlFitchCorrect F ↔ hlFitchScopeCorrect F := by
  constructor
  · rintro ⟨⟨-, -, wf, -, -⟩, g⟩; exact ⟨wf, g⟩
  · intro sc
    exact ⟨⟨hlFitchNestingFrom_scope F sc.1.1 (fun x hx => hx), sc.1.2.2.2.2, sc.1,
      hlFitchNestedWellFormed_premiseClosed sc.1, hl_theorem_4_forward sc⟩, sc.2⟩

theorem hlFitchScopeCorrect_sound {α : Type} {F : HlFitchProof} {M : HlInterp α} {asg : HlName → α}
    {goal : HlFormula} (h : hlFitchScopeCorrect F) (standard : hlStandardInterpretation M)
    (conclusion : hlFitchConclusion F = some goal) (premises_true : ∀ p ∈ hlFitchPremises F, hlSatisfies M asg p) :
    hlSatisfies M asg goal :=
  hlFitchCorrect_sound ((hlFitchCorrect_iff_scopeCorrect F).2 h) standard conclusion premises_true

/-! ## Corollary 6: the erasure is not injective

Two correct Fitch proofs with one erasure.  The first encloses line 3 in a subproof that no
rule discharges; the second writes that assumption as a premise.  The containment of
Proposition 5 is proper at line 3 of the first. -/

def hl_cor6_wide : HlFitchProof :=
  [.line 1 hlP .premise, .sub 2 hlQ [.line 3 (disj hlP (pred "R" [])) (.orI 1)],
   .line 4 (disj hlP (pred "R" [])) (.orI 1)]

def hl_cor6_narrow : HlFitchProof :=
  [.line 1 hlP .premise, .line 2 hlQ .premise, .line 3 (disj hlP (pred "R" [])) (.orI 1),
   .line 4 (disj hlP (pred "R" [])) (.orI 1)]

theorem hl_corollary_6 :
    hlFitchCorrect hl_cor6_wide ∧ hlFitchCorrect hl_cor6_narrow ∧ hl_cor6_wide ≠ hl_cor6_narrow ∧
      δH hl_cor6_wide = δH hl_cor6_narrow := by
  decide +kernel

theorem hl_proposition_5_proper :
    (δH hl_cor6_wide)[2]?.map (·.hlReferences) = some (ISet.single 1) ∧ hlFitchScopeOf hl_cor6_wide 3 = ISet.ofList [1, 2] := by
  decide +kernel

end LF
