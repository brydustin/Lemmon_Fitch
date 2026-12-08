/-
Port of LF_HLW_Construct.thy, part 1: the premise environment is functional, reading the erased
proof back at a flattened line, the root name bound, and the scope record of an emitted proof.
-/
import LemmonFitch.HL.ErasureRules
import LemmonFitch.HL.RuleTransfer
import LemmonFitch.HL.Faithful

namespace LF
open HlFormula HlTerm HlLine

/-! ## The premise environment is functional -/

/-- No source carries two different formulas among the open assumptions. -/
def hlAssumptionsFunctional (d : HlDerivation) : Prop :=
  ∀ nf ∈ hlOpenAssumptions d, ∀ mg ∈ hlOpenAssumptions d, nf.1 = mg.1 → nf.2 = mg.2

theorem hlNumberPremises_mem {s n : Int} {p : HlFormula} :
    ∀ {k : Int} {G : List (Int × HlFormula)}, (s, n, p) ∈ hlNumberPremises k G → (s, p) ∈ G
  | _, [], h => by simp [hlNumberPremises] at h
  | k, (a, b) :: G, h => by
      simp only [hlNumberPremises, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, -, rfl⟩ | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (hlNumberPremises_mem h)

theorem hlNumberPremises_mem_rev {s : Int} {p : HlFormula} :
    ∀ {k : Int} {G : List (Int × HlFormula)}, (s, p) ∈ G → ∃ n, (s, n, p) ∈ hlNumberPremises k G
  | _, [], h => by simp at h
  | k, (a, b) :: G, h => by
      simp only [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨k, by simp [hlNumberPremises]⟩
      · obtain ⟨n, hn⟩ := hlNumberPremises_mem_rev (k := k + 1) h
        exact ⟨n, by simp only [hlNumberPremises, List.mem_cons]; exact .inr hn⟩

theorem hlNumberPremises_fst : ∀ (k : Int) (G : List (Int × HlFormula)),
    (hlNumberPremises k G).map (·.1) = G.map (·.1)
  | _, [] => rfl
  | k, (a, b) :: G => by simp [hlNumberPremises, hlNumberPremises_fst (k + 1) G]

theorem hlNumberPremises_below {s n : Int} {p : HlFormula} :
    ∀ {k : Int} {G : List (Int × HlFormula)}, (s, n, p) ∈ hlNumberPremises k G → k ≤ n ∧ n < k + G.length
  | _, [], h => by simp [hlNumberPremises] at h
  | k, (a, b) :: G, h => by
      simp only [hlNumberPremises, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨-, rfl, -⟩ | h
      · simp only [List.length_cons]; omega
      · have := hlNumberPremises_below h
        simp only [List.length_cons]; omega

theorem hlEnvironmentLine_unique {s n : Int} {p : HlFormula} :
    ∀ {env : HlLayoutEnvironment}, (s, n, p) ∈ env → (env.map (·.1)).Nodup → hlEnvironmentLine env s = n
  | [], h, _ => by simp at h
  | (a, m, q) :: env, h, nd => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
      simp only [hlEnvironmentLine]
      rcases List.mem_cons.1 h with e | h
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; simp
      · have ne : a ≠ s := fun e => nd.1 ⟨_, h, e.symm⟩
        simp only [ne, ite_false]
        exact hlEnvironmentLine_unique h nd.2

theorem hlInsortKey_perm {β : Type} (f : β → Int) (x : β) : ∀ ys : List β, (hlInsortKey f x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
      unfold hlInsortKey
      split
      · exact .refl _
      · exact ((hlInsortKey_perm f x ys).cons y).trans (.swap x y ys)

theorem hlSortKey_perm {β : Type} (f : β → Int) : ∀ xs : List β, (hlSortKey f xs).Perm xs
  | [] => .refl _
  | x :: xs => by
      unfold hlSortKey
      simp only [List.foldr_cons]
      exact (hlInsortKey_perm f x _).trans ((hlSortKey_perm f xs).cons x)

theorem remdupsI_nodup {α : Type} [DecidableEq α] : ∀ xs : List α, (remdupsI xs).Nodup
  | [] => .nil
  | x :: xs => by
      unfold remdupsI
      split
      · exact remdupsI_nodup xs
      · rename_i h
        exact List.nodup_cons.2 ⟨fun m => h (hl_mem_remdupsI.1 m), remdupsI_nodup xs⟩

theorem hlPremiseEnvironment_distinct_fst {d : HlDerivation} (fn : hlAssumptionsFunctional d)
    (root : ∀ nf, nf ∈ hlPremisesOf d ↔ nf ∈ hlOpenAssumptions d) :
    ((hlPremiseEnvironment d).map (·.1)).Nodup := by
  unfold hlPremiseEnvironment
  rw [hlNumberPremises_fst]
  have perm := hlSortKey_perm Prod.fst (remdupsI (hlPremisesOf d))
  have nd : (hlSortKey Prod.fst (remdupsI (hlPremisesOf d))).Nodup := perm.nodup_iff.2 (remdupsI_nodup _)
  have mem : ∀ q, q ∈ hlSortKey Prod.fst (remdupsI (hlPremisesOf d)) → q ∈ hlOpenAssumptions d :=
    fun q h => (root q).1 (hl_mem_remdupsI.1 (perm.mem_iff.1 h))
  rw [List.Nodup, List.pairwise_map]
  refine (List.Pairwise.and_mem.1 nd).imp fun {q r} h e => h.2.2 ?_
  exact Prod.ext e (fn q (mem q h.1) r (mem r h.2.1) e)

theorem hlPremiseEnvironment_line {d : HlDerivation} (fn : hlAssumptionsFunctional d)
    (root : ∀ nf, nf ∈ hlPremisesOf d ↔ nf ∈ hlOpenAssumptions d) {nf : Int × HlFormula}
    (h : nf ∈ hlOpenAssumptions d) :
    ∃ n, (nf.1, n, nf.2) ∈ hlPremiseEnvironment d ∧ hlEnvironmentLine (hlPremiseEnvironment d) nf.1 = n ∧
      1 ≤ n ∧ n < 1 + (hlPremiseEnvironment d).length := by
  have m : (nf.1, nf.2) ∈ hlSortKey Prod.fst (remdupsI (hlPremisesOf d)) :=
    (hlSortKey_perm _ _).mem_iff.2 (hl_mem_remdupsI.2 ((root nf).2 h))
  obtain ⟨n, hn⟩ := hlNumberPremises_mem_rev (k := 1) m
  have b := hlNumberPremises_below hn
  refine ⟨n, hn, hlEnvironmentLine_unique hn (hlPremiseEnvironment_distinct_fst fn root), b.1, ?_⟩
  simp only [hlPremiseEnvironment, hlNumberPremises_length]; exact b.2

theorem hlPremiseEnvironment_below (d : HlDerivation) :
    hlEnvBelow (hlPremiseEnvironment d) (1 + (hlPremiseEnvironment d).length) := by
  intro q hq
  obtain ⟨s, n, p⟩ := q
  have := hlNumberPremises_below (k := 1) hq
  simp only [hlPremiseEnvironment, hlNumberPremises_length] at this ⊢
  exact this.2

/-! ## Reading the erased proof back at a flattened line -/

theorem hlFitchToLemmon_itemsDeps {F : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) {t : HlFlatLine} (ht : t ∈ hlFlattenFitch F) :
    hlRefsF (δH F) t.1 = hlFitchDependenciesOf (hlRefsF (δH F)) t.2.2 t.1 := by
  have nd := sorted_wrt_less_distinct sorted
  have ndP : ((δH F).map hlLineNumber).Nodup := by rw [hlFitchToLemmon_numbers]; exact nd
  have len : (δH F).length = (hlFlattenFitch F).length := by
    have := congrArg List.length (hlFitchToLemmon_numbers F)
    rw [← hlFlattenFitch_numbers] at this; simpa using this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hi' : i < (δH F).length := len ▸ hi
  have num : (δH F)[i].hlLineNumber = (hlFlattenFitch F)[i].1 := by
    have := congrArg (·[i]?) (hlFitchToLemmon_numbers F)
    rw [← hlFlattenFitch_numbers] at this
    simpa [List.getElem?_map, hi, hi'] using this
  have look : hlLookupLine (δH F) (hlFlattenFitch F)[i].1 = some (δH F)[i] := by
    rw [← num]; exact hlLookupLine_self ndP (List.getElem_mem hi')
  have pair : ((δH F)[i], (hlFlattenFitch F)[i]) ∈ (δH F).zip (hlFlattenFitch F) := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  have := hlFitchToLemmon_references nest sorted _ pair
  simp only [hlRefsF, look]
  exact this

theorem hlFitchToLemmon_itemsCtx {F G : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) (sub : ∀ t ∈ hlFlattenFitch G, t ∈ hlFlattenFitch F) :
    hlItemsCtx (δH F) G := by
  have nd := sorted_wrt_less_distinct sorted
  refine ⟨fun t ht => ?_, fun t ht l hl => ?_, fun t ht => hlFitchToLemmon_itemsDeps nest sorted (sub t ht)⟩
  · obtain ⟨l, h1, h2, -⟩ := hlFitchToLemmon_lookup nd (sub t ht)
    simp [hlLookF, h1, h2]
  · obtain ⟨l', h1, -, h3⟩ := hlFitchToLemmon_lookup nd (sub t ht)
    rw [h1] at hl; cases hl; exact h3

theorem hlPremiseFitchLines_flatten : ∀ env : HlLayoutEnvironment,
    hlFlattenFitch (hlPremiseFitchLines env) = env.map fun e => (e.2.1, e.2.2, .premise)
  | [] => rfl
  | e :: env => by
      simp only [hlPremiseFitchLines, List.map_cons, hlFlattenFitch, hlFlattenFitchItem, List.singleton_append]
      exact congrArg _ (hlPremiseFitchLines_flatten env)

theorem hlPremiseLine_erased {F : HlFitchProof} (nest : hlFitchNestingFrom 0 ∅ [] F = true)
    (sorted : (hlFitchLineNumbers F).Pairwise (· < ·)) {n : Int} {p : HlFormula}
    (ht : (n, p, .premise) ∈ hlFlattenFitch F) :
    ∃ l, hlLookupLine (δH F) n = some l ∧ l.hlFormula = p ∧ l.hlJustification = .assumption ∧
      l.hlReferences = ISet.single n := by
  obtain ⟨l, h1, h2, h3⟩ := hlFitchToLemmon_lookup (sorted_wrt_less_distinct sorted) ht
  have := hlFitchToLemmon_itemsDeps nest sorted ht
  simp only [hlRefsF, h1, hlFitchDependenciesOf] at this
  exact ⟨l, h1, h2, by simpa [hlToLemmonRule] using h3, this⟩

theorem hlFitchPremiseNumbers_append : ∀ F G : HlFitchProof,
    hlFitchPremiseNumbers (F ++ G) = hlFitchPremiseNumbers F ++ hlFitchPremiseNumbers G
  | [], _ => rfl
  | .line n p r :: F, G => by
      simp only [List.cons_append, hlFitchPremiseNumbers, hlFitchPremiseNumbers_append F G]
      split <;> rfl
  | .sub a p b :: F, G => by simp only [List.cons_append, hlFitchPremiseNumbers, hlFitchPremiseNumbers_append F G]

theorem hlFitchPremiseNumbers_premiseFitchLines : ∀ env : HlLayoutEnvironment,
    hlFitchPremiseNumbers (hlPremiseFitchLines env) = env.map (·.2.1)
  | [] => rfl
  | e :: env => by
      simp only [hlPremiseFitchLines, List.map_cons, hlFitchPremiseNumbers, ite_true]
      exact congrArg _ (hlFitchPremiseNumbers_premiseFitchLines env)

theorem hlNoPremiseLines_numbers : ∀ {F : HlFitchProof}, hlNoPremiseLines F → hlFitchPremiseNumbers F = []
  | [], _ => rfl
  | .line n p r :: F, h => by
      have h' := h
      simp only [hlNoPremiseLines, hlFlattenFitch, hlFlattenFitchItem, List.singleton_append, List.mem_cons,
        forall_eq_or_imp] at h'
      simp only [hlFitchPremiseNumbers, h'.1, ite_false]
      exact hlNoPremiseLines_numbers h'.2
  | .sub a p b :: F, h => by
      simp only [hlFitchPremiseNumbers]
      refine hlNoPremiseLines_numbers fun t ht => h t ?_
      simp [hlFlattenFitch, ht]

/-! ## The root name bound -/

theorem hlNamesBelow_root (d : HlDerivation) :
    HlNamesBelow (maxlen (sortedSet (hlDerivationConstants d)) + 1) 0 d := fun c hc => by
  have := maxlen_ge (mem_sortedSet.2 hc); omega

/-! ## The scope record of an emitted proof -/

theorem hlFitchScopeRecord_append (S : ISet) : ∀ F G : HlFitchProof,
    hlFitchScopeRecord S (F ++ G) = hlFitchScopeRecord S F ++ hlFitchScopeRecord S G
  | [], _ => rfl
  | i :: F, G => by simp [hlFitchScopeRecord, hlFitchScopeRecord_append S F G]

mutual
theorem hlFitchScopeRecord_numbers : ∀ (S : ISet) (F : HlFitchProof),
    (hlFitchScopeRecord S F).map (·.1) = hlFitchLineNumbers F
  | _, [] => rfl
  | S, i :: F => by
      simp [hlFitchScopeRecord, hlFitchLineNumbers, hlFitchScopeRecordItem_numbers S i,
        hlFitchScopeRecord_numbers S F]
theorem hlFitchScopeRecordItem_numbers : ∀ (S : ISet) (i : HlFItem),
    (hlFitchScopeRecordItem S i).map (·.1) = hlFitchItemLineNumbers i
  | _, .line n p r => rfl
  | S, .sub a p b => by
      simp [hlFitchScopeRecordItem, hlFitchItemLineNumbers, hlFitchScopeRecord_numbers (S.insert a) b]
end

theorem list_lookup_of_mem {β : Type} {a : Int} {b : β} :
    ∀ {L : List (Int × β)}, (L.map (·.1)).Nodup → (a, b) ∈ L → L.lookup a = some b
  | [], _, h => by simp at h
  | (x, y) :: L, nd, h => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nd
      simp only [List.lookup]
      rcases List.mem_cons.1 h with e | h
      · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp
      · have ne : a ≠ x := fun e => nd.1 ⟨_, h, e⟩
        have : (a == x) = false := by simpa using ne
        rw [this]; exact list_lookup_of_mem nd.2 h

theorem hlFitchScopeOf_record {F : HlFitchProof} (nd : (hlFitchLineNumbers F).Nodup) {m : Int} {T : ISet}
    (mem : (m, T) ∈ hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) F) : hlFitchScopeOf F m = T := by
  have nd' : ((hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) F).map (·.1)).Nodup := by
    rw [hlFitchScopeRecord_numbers]; exact nd
  simp [hlFitchScopeOf, list_lookup_of_mem nd' mem]

/-! ## Eigenconstants against a scope rather than a dependency set

The scope of a line is larger than its dependencies, so the scope check does not follow from
`hlRuleOK` by antitonicity.  It holds because every inferred witness is a constant of the premise
that abstraction removes from the conclusion. -/

theorem hlAbstractMany_removes : ∀ {ps : List (HlName × HlName)} {p q : HlFormula},
    hlAbstractMany ps p = some q → ∀ c, c ∈ hlConstantsInFormula q ↔
      c ∈ hlConstantsInFormula p ∧ c ∉ ps.map Prod.snd
  | [], p, q, h, c => by simp only [hlAbstractMany, Option.some.injEq] at h; subst h; simp
  | (x, a) :: ps, p, q, h, c => by
      simp only [hlAbstractMany] at h
      split at h
      · cases h
      · rename_i r hr
        rw [hlAbstractMany_removes h c, hlAbstractConstantFree_constants hr]
        simp only [List.mem_filter, decide_eq_true_eq, List.map_cons, List.mem_cons, not_or]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem hlInferWitnessConstsK_constants {xs : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName}
    (h : hlInferWitnessConstsK xs p k q = some cs) : ∀ c ∈ cs, c = "" ∨ c ∈ hlConstantsInFormula q :=
  hlWitnessLists_constants (hlInferWitnessConstsK_witness h)

/-- A nonempty inferred witness is a constant of the premise and not of the abstracted result. -/
theorem hlWitness_removed {ys : List HlName} {cs : List HlName} {q r : HlFormula} {k : Nat} {xs : List HlName}
    {t : HlFormula} (inf : hlInferWitnessConstsK xs t k q = some cs)
    (abst : hlAbstractMany ((ys.zip cs).filter fun xc => xc.2 ≠ "") q = some r)
    {w : HlName × HlName} (hw : w ∈ (ys.zip cs).filter fun xc => xc.2 ≠ "") :
    w.2 ∈ hlConstantsInFormula q ∧ w.2 ∉ hlConstantsInFormula r := by
  have hw' := List.mem_filter.1 hw
  have ne : w.2 ≠ "" := by simpa using hw'.2
  have inc := (hlInferWitnessConstsK_constants inf w.2 (List.of_mem_zip hw'.1).2).resolve_left ne
  refine ⟨inc, fun h => ((hlAbstractMany_removes abst _).1 h).2 (List.mem_map_of_mem hw)⟩

/-- An attempt of ∀ Intro stays successful for any forbidden list that avoids the constants
it generalises, which are constants of the source and not of the core. -/
theorem hlForallAttempt_scope {F F' : List HlName} {src core : HlFormula} {xs : List HlName} {t : Nat}
    (h : hlForallAttempt F src xs core t = true)
    (disj : ∀ c ∈ hlConstantsInFormula src, c ∉ hlConstantsInFormula core → c ∉ F') :
    hlForallAttempt F' src xs core t = true := by
  unfold hlForallAttempt at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i cs inf
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, fun w hw => ?_⟩
    obtain ⟨inc, nr⟩ := hlWitness_removed inf h.1 hw
    exact disj _ inc (by rwa [hlPrefixForalls_constants] at nr)
  · cases h

theorem hlForallIntroStep_scope {src goal : HlFormula} {G H : List HlFormula}
    (step : hlForallIntroStep src goal G = true)
    (disj : ∀ c ∈ hlConstantsInFormula src, c ∉ hlConstantsInFormula goal → c ∉ hlConstantsInScope H) :
    hlForallIntroStep src goal H = true := by
  unfold hlForallIntroStep at step ⊢
  simp only [Bool.and_eq_true, List.any_eq_true] at step ⊢
  obtain ⟨hne, t, ht, ha⟩ := step
  exact ⟨hne, t, ht, hlForallAttempt_scope ha fun c hc nc =>
    disj c hc (by rwa [hlCollectForalls_constants] at nc)⟩

theorem hlExistsElimStep_scope {src asm goal : HlFormula} {G H : List HlFormula}
    (step : hlExistsElimStep src asm goal G = true)
    (disj : ∀ c ∈ hlConstantsInFormula asm, c ∉ hlConstantsInFormula src → c ∉ hlConstantsInFormula goal →
      c ∉ hlConstantsInScope H) :
    hlExistsElimStep src asm goal H = true := by
  unfold hlExistsElimStep at step ⊢
  simp only [Bool.and_eq_true] at step ⊢
  refine ⟨step.1, ?_⟩
  have s2 := step.2
  split at s2
  · split at s2
    · rename_i k _ cs inf
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s2 ⊢
      refine ⟨s2.1, fun w hw => ⟨(s2.2 w hw).1, ?_⟩⟩
      obtain ⟨inc, nr⟩ := hlWitness_removed inf s2.1 hw
      exact disj _ inc (by rw [← hlCollectExists_constants src, ← hlPrefixExists_constants (hlCollectExists asm).1]; exact nr)
        (s2.2 w hw).1
    · cases s2
  · cases s2

theorem hlRuleOKG_ForallIntro {src : HlAsmSrc} {P : HlProof} {l lm : HlLine} {m : Int} {G : List HlFormula}
    (j : l.hlJustification = .forallIntro m) (lu : hlLookupLine P m = some lm)
    (step : hlForallIntroStep lm.hlFormula l.hlFormula G = true)
    (sub : ∀ c ∈ hlAssumptionConstants P (src P l.hlLineNumber lm.hlReferences), c ∈ hlConstantsInScope G)
    (refs : l.hlReferences = lm.hlReferences) : hlRuleOKG src P l = true := by
  unfold hlForallIntroStep at step
  simp only [hlRuleOKG, j, lu, refs, Bool.and_eq_true, decide_true, List.any_eq_true,
    decide_eq_true_eq, and_true] at step ⊢
  obtain ⟨hne, t, ht, ha⟩ := step
  exact ⟨hne, t, ht, hlForallAttempt_mono ha sub⟩

theorem hlRuleOKG_ExistsElim {src : HlAsmSrc} {P : HlProof} {l lm la lc : HlLine} {m x c : Int}
    {G : List HlFormula} (j : l.hlJustification = .existsElim m x c) (hm : hlLookupLine P m = some lm)
    (hx : hlLookupLine P x = some la) (hc : hlLookupLine P c = some lc) (asm : la.hlJustification = .assumption)
    (step : hlExistsElimStep lm.hlFormula la.hlFormula lc.hlFormula G = true)
    (sub : ∀ w ∈ hlReferencedConstants P ((src P lc.hlLineNumber lc.hlReferences).erase la.hlLineNumber),
      w ∈ hlConstantsInScope G)
    (fm : l.hlFormula = lc.hlFormula)
    (refs : l.hlReferences = lm.hlReferences ∪ lc.hlReferences.erase la.hlLineNumber) :
    hlRuleOKG src P l = true := by
  unfold hlExistsElimStep at step
  simp only [hlRuleOKG, j, hm, hx, hc, fm, refs, asm, Bool.and_eq_true, decide_eq_true_eq, and_true] at step ⊢
  refine ⟨step.1, ?_⟩
  have s2 := step.2
  split at s2
  · rename_i k hk
    simp only [hk]
    split at s2
    · rename_i cs inf
      simp only [inf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s2 ⊢
      exact ⟨⟨s2.1, fun w hw => ⟨(s2.2 w hw).1, fun h => (s2.2 w hw).2 (sub _ h)⟩⟩, by simp⟩
    · cases s2
  · cases s2

theorem hlRuleOKG_of_hlRuleOK {src : HlAsmSrc} {P : HlProof} {l : HlLine} (ok : hlRuleOK P l = true)
    (nf : ∀ m, l.hlJustification ≠ .forallIntro m) (ne : ∀ m a c, l.hlJustification ≠ .existsElim m a c) :
    hlRuleOKG src P l = true := by
  rw [hlRuleOKG_non_eigen_independent (dst := hlDepSrc) nf ne, hlRuleOKG_hlDepSrc]; exact ok

theorem hlToLemmonRule_ForallIntro {r : HlFRule} {m : Int} (h : hlToLemmonRule r = .forallIntro m) :
    r = .forallI m := by
  cases r <;> simp_all [hlToLemmonRule]

theorem hlToLemmonRule_ExistsElim {r : HlFRule} {m a c : Int} (h : hlToLemmonRule r = .existsElim m a c) :
    r = .existsE m (a, c) := by
  cases r <;> simp_all [hlToLemmonRule, Prod.ext_iff]

/-! ## The repair empties the conclusion's new constants of scope constants -/

def hlScopeBelow (base cnt : Nat) (scope : List HlFormula) : Prop :=
  ∀ c ∈ hlConstantsInScope scope, c.length < base + cnt

theorem hlScopeBelow_mono {base cnt cnt' : Nat} {scope : List HlFormula} (h : hlScopeBelow base cnt scope)
    (le : cnt ≤ cnt') : hlScopeBelow base cnt' scope := fun c hc => by have := h c hc; omega

theorem hlScopeBelow_cons {base cnt : Nat} {scope : List HlFormula} {p : HlFormula}
    (h : hlScopeBelow base cnt scope) (hp : ∀ c ∈ hlConstantsInFormula p, c.length < base + cnt) :
    hlScopeBelow base cnt (p :: scope) := fun c hc => by
  simp only [hlConstantsInScope, List.flatMap_cons, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hp c hc
  · exact h c hc

theorem hlRenamePairsFormula_constants_sub : ∀ {pairs : List (HlName × HlName)} {f : HlFormula} {c : HlName},
    c ∈ hlConstantsInFormula (hlRenamePairsFormula pairs f) → c ∈ hlConstantsInFormula f ∨ c ∈ pairs.map Prod.snd
  | [], f, c, h => .inl h
  | (old, new) :: pairs, f, c, h => by
      simp only [hlRenamePairsFormula] at h
      rcases hlRenamePairsFormula_constants_sub h with h | h
      · rw [hlRenameFormula_constants] at h
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
        unfold hlRenameName
        split
        · exact .inr (by simp)
        · exact .inl hd
      · exact .inr (by simp [h])

theorem hlRenamePairsFormula_removes : ∀ {pairs : List (HlName × HlName)} {f : HlFormula},
    (∀ op ∈ pairs, ∀ oq ∈ pairs, op.2 ≠ oq.1) →
    ∀ op ∈ pairs, op.1 ∉ hlConstantsInFormula (hlRenamePairsFormula pairs f)
  | [], _, _, op, h => by simp at h
  | (old, new) :: pairs, f, nc, op, hop => by
      have ne : new ≠ old := nc (old, new) List.mem_cons_self (old, new) List.mem_cons_self
      simp only [hlRenamePairsFormula]
      rcases List.mem_cons.1 hop with rfl | hop
      · intro h
        rcases hlRenamePairsFormula_constants_sub h with h | h
        · rw [hlRenameFormula_constants] at h
          obtain ⟨d, -, e⟩ := List.mem_map.1 h
          unfold hlRenameName at e
          split at e
          · exact ne e
          · exact (by assumption : ¬ d = old) e
        · obtain ⟨oq, hoq, e⟩ := List.mem_map.1 h
          exact nc oq (List.mem_cons_of_mem _ hoq) (old, new) List.mem_cons_self e
      · exact hlRenamePairsFormula_removes
          (fun a ha b hb => nc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) op hop

theorem hlRepairDerivation_pairs_fresh (base : Nat) : ∀ (count : Nat) (bad : List HlName) (e : HlDerivation),
    ∀ op ∈ (hlRepairDerivation base count bad e).2.1, ∃ k, count ≤ k ∧ op.2 = hlFreshIndex base k
  | _, [], _, op, h => by simp [hlRepairDerivation] at h
  | count, old :: olds, e, op, h => by
      simp only [hlRepairDerivation, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨count, Nat.le_refl _, rfl⟩
      · obtain ⟨k, hk, e⟩ := hlRepairDerivation_pairs_fresh base (count + 1) olds _ op h
        exact ⟨k, by omega, e⟩

theorem hlRepairDerivation_pairs_nlen {base count : Nat} {bad : List HlName} {e : HlDerivation}
    {op : HlName × HlName} (h : op ∈ (hlRepairDerivation base count bad e).2.1) : base + count ≤ op.2.length := by
  obtain ⟨k, hk, e⟩ := hlRepairDerivation_pairs_fresh base count bad e op h
  rw [e, hlFreshIndex_length]; omega

/-- A repaired formula's constants outside `K` avoid the scope: untouched originals by the choice
of the bad set, fresh names by their length. -/
theorem hlRepair_disjoint {base count : Nat} {bad : List HlName} {e : HlDerivation} {scope : List HlFormula}
    {g : HlFormula} {K : List HlName} (sb : hlScopeBelow base count scope)
    (origin : ∀ c ∈ hlConstantsInFormula g, c ∉ K → c ∈ hlConstantsInScope scope → c ∈ bad)
    (small : ∀ c ∈ bad, c.length < base + count) :
    ∀ c ∈ hlConstantsInFormula (hlRenamePairsFormula (hlRepairDerivation base count bad e).2.1 g), c ∉ K →
      c ∉ hlConstantsInScope scope := by
  have fpairs := hlRepairDerivation_pairs_fst base count bad e
  have noclash : ∀ op ∈ (hlRepairDerivation base count bad e).2.1, ∀ oq ∈ (hlRepairDerivation base count bad e).2.1,
      op.2 ≠ oq.1 := fun op ho oq hq h => by
    have := small _ (hlRepairDerivation_pairs_mem hq)
    have := hlRepairDerivation_pairs_nlen ho
    rw [h] at *; omega
  intro c hc nk sc
  have low := sb c sc
  rcases hlRenamePairsFormula_constants_sub hc with h | h
  · have hb := origin c h nk sc
    rw [← fpairs] at hb
    obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hb
    exact hlRenamePairsFormula_removes noclash op hop hc
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.1 h
    have := hlRepairDerivation_pairs_nlen hop; omega

/-! ## Entering a box, and the proposition-list traversal -/

theorem hlAssumptionConstants_insert {Q : HlProof} (nd : (Q.map hlLineNumber).Nodup) {m : Int} {l : HlLine}
    (look : hlLookupLine Q m = some l) {S : ISet} {c : HlName} (hc : c ∈ hlAssumptionConstants Q (S.insert m)) :
    c ∈ hlAssumptionConstants Q S ∨ c ∈ hlConstantsInFormula l.hlFormula := by
  simp only [hlAssumptionConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Function.comp] at hc ⊢
  obtain ⟨k, ⟨hk, hS, hj⟩, hc⟩ := hc
  by_cases e : k.hlLineNumber = m
  · have := hlLookupLine_self nd hk
    rw [e, look] at this; cases this
    exact .inr hc
  · rw [ISet.mem_insert] at hS
    exact .inl ⟨k, ⟨hk, hS.resolve_left e, hj⟩, hc⟩

theorem hlReferencedConstants_insert {Q : HlProof} (nd : (Q.map hlLineNumber).Nodup) {m : Int} {l : HlLine}
    (look : hlLookupLine Q m = some l) {S : ISet} {c : HlName} (hc : c ∈ hlReferencedConstants Q (S.insert m)) :
    c ∈ hlReferencedConstants Q S ∨ c ∈ hlConstantsInFormula l.hlFormula := by
  simp only [hlReferencedConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Function.comp] at hc ⊢
  obtain ⟨k, ⟨hk, hS⟩, hc⟩ := hc
  by_cases e : k.hlLineNumber = m
  · have := hlLookupLine_self nd hk
    rw [e, look] at this; cases this
    exact .inr hc
  · rw [ISet.mem_insert] at hS
    exact .inl ⟨k, ⟨hk, hS.resolve_left e⟩, hc⟩

/-- The scope record of `items` agrees with `hlFitchScopeOf F`. -/
def hlScopeRecOK (F : HlFitchProof) (S : ISet) (items : HlFitchProof) : Prop :=
  ∀ q ∈ hlFitchScopeRecord S items, hlFitchScopeOf F q.1 = q.2

/-- Every line of `items` passes the scope-based check. -/
def hlItemsOKG (F : HlFitchProof) (Q : HlProof) (items : HlFitchProof) : Prop :=
  ∀ t ∈ hlFlattenFitch items, ∀ l, hlLookupLine Q t.1 = some l → hlRuleOKG (hlScopeSrc F) Q l = true

theorem hlScopeRecOK_append {F : HlFitchProof} {S : ISet} {G H : HlFitchProof} :
    hlScopeRecOK F S (G ++ H) ↔ hlScopeRecOK F S G ∧ hlScopeRecOK F S H := by
  simp only [hlScopeRecOK, hlFitchScopeRecord_append, List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩, fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

theorem hlItemsOKG_append {F : HlFitchProof} {Q : HlProof} {G H : HlFitchProof} :
    hlItemsOKG F Q (G ++ H) ↔ hlItemsOKG F Q G ∧ hlItemsOKG F Q H := by
  simp only [hlItemsOKG, hlFlattenFitch_append, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩, fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

theorem hlScopeOK_emit_list {F : HlFitchProof} {Q : HlProof} {S : ISet}
    (emit : Int → Nat → HlDerivation → HlEmitResult)
    (mono : ∀ fi ct e, fi ≤ (emit fi ct e).2.2.1) (cmono : ∀ fi ct e, ct ≤ (emit fi ct e).2.2.2) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
    (∀ e ∈ ds, ∀ fi ct, first ≤ fi → count ≤ ct → hlItemsCtx Q (emit fi ct e).1 → hlItemsOK Q (emit fi ct e).1 →
      hlScopeRecOK F S (emit fi ct e).1 → hlItemsOKG F Q (emit fi ct e).1) →
    hlItemsCtx Q (hlEmitDerivationsUsing emit first count ds).1 →
    hlItemsOK Q (hlEmitDerivationsUsing emit first count ds).1 →
    hlScopeRecOK F S (hlEmitDerivationsUsing emit first count ds).1 →
    hlItemsOKG F Q (hlEmitDerivationsUsing emit first count ds).1
  | [], _, _, _, _, _, _ => by simp [hlItemsOKG, hlEmitDerivationsUsing, hlFlattenFitch]
  | e :: ds, first, count, each, hc, ho, hr => by
      simp only [hlEmitDerivationsUsing] at hc ho hr ⊢
      rw [hlItemsCtx_append] at hc
      rw [hlItemsOK_append] at ho
      rw [hlScopeRecOK_append] at hr
      rw [hlItemsOKG_append]
      exact ⟨each e List.mem_cons_self first count (Int.le_refl _) (Nat.le_refl _) hc.1 ho.1 hr.1,
        hlScopeOK_emit_list emit mono cmono ds _ _ (fun e' he' fi ct l1 l2 => each e' (List.mem_cons_of_mem _ he')
          fi ct (Int.le_trans (mono first count e) l1) (Nat.le_trans (cmono first count e) l2)) hc.2 ho.2 hr.2⟩

theorem hlForallRepair_disjoint {base count : Nat} {scope : List HlFormula} {phi : HlFormula} {e : HlDerivation}
    (sb : hlScopeBelow base count scope) (nbe : HlNamesBelow base count e) :
    ∀ c ∈ hlConstantsInFormula (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2.formula,
      c ∉ hlConstantsInFormula phi → c ∉ hlConstantsInScope scope := by
  rw [hlDerivationFormula_repair]
  exact hlRepair_disjoint sb (fun c h nk sc => mem_hlForallRepairConstants.2 ⟨h, nk, sc⟩)
    (fun c hc => nbe c (by
      have := (mem_hlForallRepairConstants.1 hc).1
      simp only [hlDerivationConstants, List.mem_flatMap]
      exact ⟨_, hlDerivationFormula_in_formulas e, this⟩))

theorem hlExistsRepair_disjoint {base count : Nat} {scope : List HlFormula} {phi af : HlFormula}
    {src body : HlDerivation} (sb : hlScopeBelow base count scope)
    (nbaf : ∀ c ∈ hlConstantsInFormula af, c.length < base + count) :
    ∀ c ∈ hlConstantsInFormula
        (hlRenamePairsFormula (hlRepairDerivation base count (hlExistsRepairConstants scope af src phi) body).2.1 af),
      c ∉ hlConstantsInFormula src.formula → c ∉ hlConstantsInFormula phi → c ∉ hlConstantsInScope scope :=
  fun c hc ns ng => hlRepair_disjoint (K := hlConstantsInFormula src.formula ++ hlConstantsInFormula phi) sb
    (fun c h nk sc => mem_hlExistsRepairConstants.2 ⟨h, fun x => nk (List.mem_append_left _ x),
      fun x => nk (List.mem_append_right _ x), sc⟩)
    (fun c hc => nbaf c (mem_hlExistsRepairConstants.1 hc).1) c hc
    (by simp only [List.mem_append, not_or]; exact ⟨ns, ng⟩)

theorem hlForallRepair_scope {base count : Nat} {scope : List HlFormula} {phi : HlFormula} {e : HlDerivation}
    {G : List HlFormula} (sb : hlScopeBelow base count scope) (nbe : HlNamesBelow base count e)
    (step : hlForallIntroStep (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2.formula
      phi G = true) :
    hlForallIntroStep (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2.formula
      phi scope = true :=
  hlForallIntroStep_scope step (hlForallRepair_disjoint sb nbe)

theorem hlExistsRepair_scope {base count : Nat} {scope : List HlFormula} {phi af : HlFormula}
    {src body : HlDerivation} {G : List HlFormula} (sb : hlScopeBelow base count scope)
    (nbaf : ∀ c ∈ hlConstantsInFormula af, c.length < base + count)
    (step : hlExistsElimStep src.formula
      (hlRenamePairsFormula (hlRepairDerivation base count (hlExistsRepairConstants scope af src phi) body).2.1 af)
      phi G = true) :
    hlExistsElimStep src.formula
      (hlRenamePairsFormula (hlRepairDerivation base count (hlExistsRepairConstants scope af src phi) body).2.1 af)
      phi scope = true :=
  hlExistsElimStep_scope step (hlExistsRepair_disjoint sb nbaf)

/-! ## The steps rebuilt from the dependency-based check -/

theorem hlRuleOK_ForallIntro_scope {P : HlProof} {l lm : HlLine} {m : Int} {H : List HlFormula}
    (ok : hlRuleOK P l = true) (j : l.hlJustification = .forallIntro m) (lu : hlLookupLine P m = some lm)
    (disj : ∀ c ∈ hlConstantsInFormula lm.hlFormula, c ∉ hlConstantsInFormula l.hlFormula →
      c ∉ hlConstantsInScope H) :
    hlForallIntroStep lm.hlFormula l.hlFormula H = true := by
  simp only [hlRuleOK, j, lu, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
  unfold hlForallIntroStep
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  obtain ⟨⟨hne, t, ht, ha⟩, -⟩ := ok
  exact ⟨hne, t, ht, hlForallAttempt_scope ha fun c hc nc =>
    disj c hc (by rwa [hlCollectForalls_constants] at nc)⟩

theorem hlRuleOK_ExistsElim_scope {P : HlProof} {l lm la lc : HlLine} {m x c : Int} {H : List HlFormula}
    (ok : hlRuleOK P l = true) (j : l.hlJustification = .existsElim m x c) (hm : hlLookupLine P m = some lm)
    (hx : hlLookupLine P x = some la) (hc : hlLookupLine P c = some lc)
    (disj : ∀ w ∈ hlConstantsInFormula la.hlFormula, w ∉ hlConstantsInFormula lm.hlFormula →
      w ∉ hlConstantsInFormula lc.hlFormula → w ∉ hlConstantsInScope H) :
    hlExistsElimStep lm.hlFormula la.hlFormula lc.hlFormula H = true := by
  simp only [hlRuleOK, j, hm, hx, hc, Bool.and_eq_true, decide_eq_true_eq] at ok
  unfold hlExistsElimStep
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨ok.1.1, ?_⟩
  have s2 := ok.2
  split at s2
  · rename_i k hk
    simp only [hk]
    split at s2
    · rename_i cs inf
      simp only [inf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at s2 ⊢
      refine ⟨s2.1.1, fun w hw => ⟨(s2.1.2 w hw).1, ?_⟩⟩
      obtain ⟨inc, nr⟩ := hlWitness_removed inf s2.1.1 hw
      exact disj _ inc (by rw [← hlCollectExists_constants lm.hlFormula,
        ← hlPrefixExists_constants (hlCollectExists la.hlFormula).1]; exact nr) (s2.1.2 w hw).1
    · cases s2
  · cases s2

theorem hlRepairDerivation_pairs_range (base : Nat) : ∀ (count : Nat) (bad : List HlName) (e : HlDerivation),
    ∀ op ∈ (hlRepairDerivation base count bad e).2.1,
      ∃ k, count ≤ k ∧ k < (hlRepairDerivation base count bad e).1 ∧ op.2 = hlFreshIndex base k
  | _, [], _, op, h => by simp [hlRepairDerivation] at h
  | count, old :: olds, e, op, h => by
      have ge := hlRepairDerivation_count_le base (count + 1) olds
        (hlRenameDerivation old (hlFreshIndex base count) e)
      simp only [hlRepairDerivation, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact ⟨count, Nat.le_refl _, by omega, rfl⟩
      · obtain ⟨k, hk, hk', e⟩ := hlRepairDerivation_pairs_range base (count + 1) olds _ op h
        exact ⟨k, by omega, hk', e⟩

theorem hlRenamePairsFormula_below {base count : Nat} {bad : List HlName} {e : HlDerivation} {g : HlFormula}
    (af : ∀ c ∈ hlConstantsInFormula g, c.length < base + count) :
    ∀ c ∈ hlConstantsInFormula (hlRenamePairsFormula (hlRepairDerivation base count bad e).2.1 g),
      c.length < base + (hlRepairDerivation base count bad e).1 := by
  intro c hc
  have le := hlRepairDerivation_count_le base count bad e
  rcases hlRenamePairsFormula_constants_sub hc with h | h
  · have := af c h; omega
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.1 h
    obtain ⟨k, -, hk, e⟩ := hlRepairDerivation_pairs_range base count bad e op hop
    rw [e, hlFreshIndex_length]; omega

end LF
