/-
Port of LF_HLW_Construct.thy, part 3: the emitted Fitch proof erases to a correct Lemmon
proof, passes every check, and the checked translation is total on paper-correct proofs.
-/
import LemmonFitch.HL.ConstructScope

namespace LF
open HlLine

/-! ## The emitted Fitch proof erases to a correct Lemmon proof -/

theorem hlDerivationToFitch_correct {d : HlDerivation} (fn : hlAssumptionsFunctional d)
    (root : ∀ nf, nf ∈ hlPremisesOf d ↔ nf ∈ hlOpenAssumptions d) (ok : hlDerivationOK d = true) :
    hlCorrect (δH (hlDerivationToFitch d)) = true ∧ hlFitchPremiseClosed (hlDerivationToFitch d) = true ∧
      hlCorrectG (hlScopeSrc (hlDerivationToFitch d)) (δH (hlDerivationToFitch d)) = true := by
  have nest := hlDerivationToFitch_nesting (d := d) fun nf h => (root nf).2 h
  have sorted := (hlDerivationToFitch_positive_sorted d).2
  have eline := fun nf (h : nf ∈ hlOpenAssumptions d) => hlPremiseEnvironment_line fn root h
  have ebelow := hlPremiseEnvironment_below d
  have eform := hlPremiseEnvironment_formulas d
  have fprem := hlDerivationToFitch_premises d
  have nb := hlNamesBelow_root d
  have pos : 0 < maxlen (sortedSet (hlDerivationConstants d)) + 1 := Nat.succ_pos _
  have nop := hlEmitDerivation_no_premises (maxlen (sortedSet (hlDerivationConstants d)) + 1)
    (hlPremiseEnvironment d) ((hlPremiseEnvironment d).map (·.2.2)) (1 + (hlPremiseEnvironment d).length) 0 d
  have lst := hlEmitDerivation_last (maxlen (sortedSet (hlDerivationConstants d)) + 1)
    (hlPremiseEnvironment d) ((hlPremiseEnvironment d).map (·.2.2)) (1 + (hlPremiseEnvironment d).length) 0 d
  have FE : hlDerivationToFitch d = hlPremiseFitchLines (hlPremiseEnvironment d) ++
      (hlEmitDerivationFuel (List.replicate (hlDerivationSize d + 1) ()) (maxlen (sortedSet (hlDerivationConstants d)) + 1)
        (hlPremiseEnvironment d) ((hlPremiseEnvironment d).map (·.2.2)) (1 + (hlPremiseEnvironment d).length) 0 d).1 :=
    rfl
  dsimp only [hlEmitDerivation] at nop lst
  generalize hlDerivationToFitch d = F at *
  generalize maxlen (sortedSet (hlDerivationConstants d)) + 1 = base at *
  generalize hlPremiseEnvironment d = env at *
  generalize hR : hlEmitDerivationFuel (List.replicate (hlDerivationSize d + 1) ()) base env (env.map (·.2.2))
    (1 + env.length) 0 d = R at FE nop lst
  have fuel : hlDerivationSize d < (List.replicate (hlDerivationSize d + 1) ()).length := by simp
  have distQ : ((δH F).map HlLine.hlLineNumber).Nodup := by
    rw [hlFitchToLemmon_numbers]; exact sorted.imp Int.ne_of_lt
  have flatF : ∀ t, t ∈ hlFlattenFitch F ↔ t ∈ hlFlattenFitch (hlPremiseFitchLines env) ∨ t ∈ hlFlattenFitch R.1 :=
    fun t => by rw [FE, hlFlattenFitch_append, List.mem_append]
  have preflat : ∀ t, t ∈ hlFlattenFitch (hlPremiseFitchLines env) ↔ ∃ e ∈ env, (e.2.1, e.2.2, .premise) = t :=
    fun t => by rw [hlPremiseFitchLines_flatten, List.mem_map]
  have premise : ∀ e ∈ env, ∃ l, hlLookupLine (δH F) e.2.1 = some l ∧ l.hlFormula = e.2.2 ∧
      l.hlJustification = .assumption ∧ l.hlReferences = ISet.single e.2.1 :=
    fun e he => hlPremiseLine_erased nest sorted ((flatF _).2 (.inl ((preflat _).2 ⟨e, he, rfl⟩)))
  -- A line numbered by a premise is that premise.
  have key : ∀ l ∈ δH F, ∀ e ∈ env, e.2.1 = l.hlLineNumber →
      l.hlFormula = e.2.2 ∧ l.hlJustification = .assumption ∧ l.hlReferences = ISet.single l.hlLineNumber := by
    intro l hl e he en
    obtain ⟨l', h', f', j', r'⟩ := premise e he
    rw [en, hlLookupLine_self distQ hl] at h'
    cases h'; exact ⟨f', j', en ▸ r'⟩
  have ctx : hlEmitCtx (δH F) env (1 + env.length) d := by
    refine ⟨⟨ebelow, fun nf h => ?_, fun nf h => ?_⟩, fun nf h => ?_⟩
    · obtain ⟨n, hm, -⟩ := eline nf h; exact List.mem_map.2 ⟨_, hm, rfl⟩
    · obtain ⟨n, hm, hn, -⟩ := eline nf h
      obtain ⟨l, hl, -, -, lr⟩ := premise _ hm
      rw [hn]; simp only [hlRefsF, hl, lr]
    · obtain ⟨n, hm, hn, -⟩ := eline nf h
      obtain ⟨l, hl, lf, -⟩ := premise _ hm
      rw [hn]; simp only [hlLookF, hl, lf, Option.map_some]
  have ictxB : hlItemsCtx (δH F) R.1 := hlFitchToLemmon_itemsCtx nest sorted fun t h => (flatF t).2 (.inr h)
  have bodyOK : hlItemsOK (δH F) R.1 := by
    have := hlEmitDerivationFuel_ruleOK (δH F) distQ pos _ d fuel env (env.map (·.2.2)) (1 + env.length) 0 ok ctx
      (by rw [hR]; exact ictxB) nb
    rwa [hR] at this
  -- Every erased line comes from a flattened item.
  have source : ∀ l ∈ δH F, ∃ t ∈ hlFlattenFitch F, t.1 = l.hlLineNumber := by
    intro l hl
    have : l.hlLineNumber ∈ (hlFlattenFitch F).map (·.1) := by
      rw [hlFlattenFitch_numbers, ← hlFitchToLemmon_numbers]; exact List.mem_map_of_mem hl
    obtain ⟨t, ht, e⟩ := List.mem_map.1 this; exact ⟨t, ht, e⟩
  have ruleOK : ∀ l ∈ δH F, hlRuleOK (δH F) l = true := by
    intro l hl
    obtain ⟨t, ht, tn⟩ := source l hl
    rcases (flatF t).1 ht with tp | tb
    · obtain ⟨e, he, rfl⟩ := (preflat t).1 tp
      obtain ⟨-, j, r⟩ := key l hl e he tn
      exact hlRuleOK_Assumption j r
    · exact bodyOK t tb l (tn ▸ hlLookupLine_self distQ hl)
  have structOK := hlFitchToLemmon_structureOK nest sorted
  have correct : hlCorrect (δH F) = true := by
    simp only [hlCorrect, List.all_eq_true, hlLineOK, Bool.and_eq_true]
    exact fun l hl => ⟨structOK l hl, ruleOK l hl⟩
  -- The premises of `F` are the environment's formulas.
  have premF : ∀ p, p ∈ hlFitchPremises F ↔ p ∈ env.map (·.2.2) := fun p => by rw [fprem, eform]
  have pclosed : hlFitchPremiseClosed F = true := by
    simp only [hlFitchPremiseClosed, List.all_eq_true, decide_eq_true_eq]
    intro p hp
    unfold hlOpenPremises at hp
    split at hp
    · simp at hp
    rename_i last hlast
    have lastin : last ∈ δH F := List.mem_of_getLast? hlast
    -- The conclusion depends only on premise lines.
    have refs : ∀ x ∈ last.hlReferences, ∃ e ∈ env, e.2.1 = x := by
      rcases lst with e0 | ⟨j, hl, -⟩
      · obtain ⟨t, ht, tn⟩ := source last lastin
        rcases (flatF t).1 ht with tp | tb
        · obtain ⟨e, he, rfl⟩ := (preflat t).1 tp
          intro x hx
          rw [(key last lastin e he tn).2.2, ISet.mem_single] at hx
          exact ⟨e, he, tn.trans hx.symm⟩
        · rw [e0] at tb; simp [hlFlattenFitch] at tb
      · obtain ⟨init, hi⟩ := List.getLast?_eq_some_iff.1 hl
        have lastF : (hlFlattenFitch F).getLast? = some (R.2.1, d.formula, j) := by
          rw [FE, hi]; simp [hlFlattenFitch_append, hlFlattenFitch, hlFlattenFitchItem]
        have num : last.hlLineNumber = R.2.1 := by
          have a : ((δH F).map hlLineNumber).getLast? = some last.hlLineNumber := by
            rw [List.getLast?_map, hlast]; rfl
          rw [hlFitchToLemmon_numbers, ← hlFlattenFitch_numbers, List.getLast?_map, lastF] at a
          exact (Option.some.inj a).symm
        have deps := hlEmitDerivationFuel_deps (δH F) _ base d fuel env (env.map (·.2.2)) (1 + env.length) 0
          ctx.1 (by rw [hR]; exact ictxB.2.2)
        rw [hR] at deps
        have rl : last.hlReferences = hlEnvImage env d := by
          rw [← deps, ← num]; simp [hlRefsF, hlLookupLine_self distQ lastin]
        intro x hx
        rw [rl, mem_hlEnvImage] at hx
        obtain ⟨nf, hnf, rfl⟩ := hx
        obtain ⟨n, hm, hn, -⟩ := eline nf hnf
        exact ⟨_, hm, hn.symm⟩
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨l, ⟨hl, lr, -⟩, rfl⟩ := hp
    obtain ⟨e, he, en⟩ := refs _ lr
    rw [premF, (key l hl e he en).1]
    exact List.mem_map_of_mem he
  -- The scope-based check.
  have Snums : hlFitchPremiseNumbers F = env.map (·.2.1) := by
    rw [FE, hlFitchPremiseNumbers_append, hlFitchPremiseNumbers_premiseFitchLines, hlNoPremiseLines_numbers nop,
      List.append_nil]
  have Sline : ∀ l ∈ δH F, l.hlLineNumber ∈ ISet.ofList (hlFitchPremiseNumbers F) →
      l.hlFormula ∈ env.map (·.2.2) := by
    intro l hl hm
    rw [ISet.mem_ofList, Snums, List.mem_map] at hm
    obtain ⟨e, he, en⟩ := hm
    rw [(key l hl e he en).1]; exact List.mem_map_of_mem he
  have inv : hlScopeInv (δH F) (ISet.ofList (hlFitchPremiseNumbers F)) (env.map (·.2.2)) := by
    constructor <;>
    · intro c hc
      simp only [hlAssumptionConstants, hlReferencedConstants, List.mem_flatMap, List.mem_filter,
        decide_eq_true_eq, Function.comp_apply] at hc
      obtain ⟨l, ⟨hl, hm⟩, hc⟩ := hc
      exact List.mem_flatMap.2 ⟨_, Sline l hl (by first | exact hm.1 | exact hm), hc⟩
  have scopeb : hlScopeBelow base 0 (env.map (·.2.2)) := by
    intro c hc
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨nf, hnf, rfl⟩ := (eform p).1 hp
    exact nb c (List.mem_flatMap.2 ⟨_, hlOpenAssumptions_in_formulas d nf ((root nf).1 hnf), hc⟩)
  have hrec : hlScopeRecOK F (ISet.ofList (hlFitchPremiseNumbers F)) R.1 := by
    rintro ⟨m, T⟩ hq
    have e2 : hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) F =
        hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) (hlPremiseFitchLines env) ++
          hlFitchScopeRecord (ISet.ofList (hlFitchPremiseNumbers F)) R.1 := by
      rw [← hlFitchScopeRecord_append, ← FE]
    exact hlFitchScopeOf_record (sorted.imp Int.ne_of_lt) (by rw [e2]; exact List.mem_append_right _ hq)
  have bodyG : hlItemsOKG F (δH F) R.1 := by
    have := hlEmitDerivationFuel_scopeOK (δH F) F distQ pos _ d fuel env (env.map (·.2.2)) (1 + env.length) 0
      (ISet.ofList (hlFitchPremiseNumbers F)) ok ctx (by rw [hR]; exact ictxB) (by rw [hR]; exact bodyOK) nb scopeb
      (by rw [hR]; exact hrec) inv
    rwa [hR] at this
  have ruleOKG : ∀ l ∈ δH F, hlRuleOKG (hlScopeSrc F) (δH F) l = true := by
    intro l hl
    obtain ⟨t, ht, tn⟩ := source l hl
    rcases (flatF t).1 ht with tp | tb
    · obtain ⟨e, he, rfl⟩ := (preflat t).1 tp
      obtain ⟨-, j, -⟩ := key l hl e he tn
      exact hlRuleOKG_of_hlRuleOK (ruleOK l hl) (fun _ h => by rw [j] at h; cases h)
        (fun _ _ _ h => by rw [j] at h; cases h)
    · exact bodyG t tb l (tn ▸ hlLookupLine_self distQ hl)
  refine ⟨correct, pclosed, ?_⟩
  simp only [hlCorrectG, List.all_eq_true, hlLineOKG, Bool.and_eq_true]
  exact fun l hl => ⟨structOK l hl, ruleOKG l hl⟩

/-! ## Everything `hlFitchVerified` asks of the emitted proof -/

@[simp] theorem hlAssumptionsFunctional_classify (bound : List Int) (d : HlDerivation) :
    hlAssumptionsFunctional (hlClassifyAssumptions bound d) ↔ hlAssumptionsFunctional d := by
  simp [hlAssumptionsFunctional]

theorem hlClassifiedDerivationToFitch_verified {d : HlDerivation} (fn : hlAssumptionsFunctional d)
    (ok : hlDerivationOK d = true) : hlFitchVerified (hlDerivationToFitch (hlClassifyAssumptions [] d)) := by
  have root : ∀ nf, nf ∈ hlPremisesOf (hlClassifyAssumptions [] d) ↔ nf ∈ hlOpenAssumptions (hlClassifyAssumptions [] d) :=
    fun nf => ⟨fun h => by rw [hlClassifyAssumptions_root_premises] at h; simpa using h,
      hlClassified_premises_open d nf⟩
  obtain ⟨correct, pclosed, -⟩ := hlDerivationToFitch_correct ((hlAssumptionsFunctional_classify [] d).2 fn) root
    (by simpa using ok)
  exact ⟨hlClassifiedDerivationToFitch_wellFormed d, hlDerivationToFitch_concludesAtTop _,
    hlClassifiedDerivationToFitch_nestedWellFormed d, pclosed,
    correct, hlFitchToLemmon_dependencyClosed _, hlClassifiedDerivationToFitch_canonicalOrder d⟩

theorem hlClassifiedDerivationToFitch_correct {d : HlDerivation} (fn : hlAssumptionsFunctional d)
    (ok : hlDerivationOK d = true) : hlFitchCorrect (hlDerivationToFitch (hlClassifyAssumptions [] d)) := by
  have root : ∀ nf, nf ∈ hlPremisesOf (hlClassifyAssumptions [] d) ↔ nf ∈ hlOpenAssumptions (hlClassifyAssumptions [] d) :=
    fun nf => ⟨fun h => by rw [hlClassifyAssumptions_root_premises] at h; simpa using h,
      hlClassified_premises_open d nf⟩
  exact ⟨hlClassifiedDerivationToFitch_verified fn ok,
    (hlDerivationToFitch_correct ((hlAssumptionsFunctional_classify [] d).2 fn) root (by simpa using ok)).2.2⟩

/-! ## The construction theorem -/

/-- Source assumptions are functional because `hlLookupLine` is. -/
theorem hlSourceAsm_functional {P : HlProof} {G : ISet} {e : HlDerivation}
    (sub : ∀ nf ∈ hlOpenAssumptions e, hlSourceAsm P G nf) : hlAssumptionsFunctional e := by
  intro nf hnf mg hmg eq
  obtain ⟨-, l, hl, -, lf⟩ := sub nf hnf
  obtain ⟨-, l', hl', -, lf'⟩ := sub mg hmg
  rw [eq, hl'] at hl
  cases hl; rw [← lf, ← lf']

theorem hlToDerivation_functional {P : HlProof} {d : HlDerivation} (h : hlToDerivation P = some d) :
    ∃ raw, d = hlClassifyAssumptions [] raw ∧ hlAssumptionsFunctional raw := by
  unfold hlToDerivation at h
  split at h; · cases h
  rename_i hc
  have ne : P ≠ [] := fun e => hc (.inl e)
  have correct : hlCorrect P = true := (Classical.not_not.1 (not_or.1 hc).2).1
  rw [List.getLast?_eq_some_getLast ne] at h
  simp only [Option.map_some, Option.getD_some, Option.map_eq_some_iff] at h
  obtain ⟨raw, hraw, rfl⟩ := h
  have lookup := hlCorrect_lookup_self correct (List.getLast_mem ne)
  obtain ⟨-, -, op⟩ := hlUnfoldDerivation_represents correct _ _ _ hraw
  exact ⟨raw, rfl, hlSourceAsm_functional op⟩

/-- G6.  Every nonempty paper-correct Lemmon proof is translated, by the checked translation,
to a Fitch proof that passes every check, keeps the conclusion, and asks for no premise the
source did not already have. -/
theorem hlPaperCorrect_toFitch {P : HlProof} (pc : hlPaperCorrect P) (ne : P ≠ []) :
    ∃ route F, hlLemmonToFitchChecked P = .inr (route, F) ∧ hlFitchCorrect F ∧
      (∀ p ∈ hlFitchPremises F, p ∈ hlOpenPremises P) ∧ hlFitchConclusion F = hlConclusion P ∧
      hlConclusion (δH F) = hlConclusion P := by
  obtain ⟨d, td, -, concl, prem⟩ := hlPaperCorrect_toDerivation pc ne
  obtain ⟨raw, rfl, fnraw⟩ := hlToDerivation_functional td
  have okraw : hlDerivationOK raw = true := by
    have := (hlToDerivation_correct td).1; simpa using this
  have fc := hlClassifiedDerivationToFitch_correct fnraw okraw
  have pr : ∀ p ∈ hlFitchPremises (hlDerivationToFitch (hlClassifyAssumptions [] raw)), p ∈ hlOpenPremises P :=
    fun p hp => prem p (by
      obtain ⟨nf, hnf, rfl⟩ := (hlDerivationToFitch_premises _ p).1 hp
      exact List.mem_map_of_mem hnf)
  have fcc : hlFitchConclusion (hlDerivationToFitch (hlClassifyAssumptions [] raw)) = hlConclusion P := by
    rw [hlClassifiedDerivationToFitch_conclusion, concl]; simp
  have cc : hlConclusion (δH (hlDerivationToFitch (hlClassifyAssumptions [] raw))) = hlConclusion P := by
    rw [hlFitchConclusion_delta, fcc]
  have acc : hlTreeAccepted P (hlDerivationToFitch (hlClassifyAssumptions [] raw)) := ⟨fc, pr, cc⟩
  have tree : hlViaTree P = .inr (.viaTree, hlDerivationToFitch (hlClassifyAssumptions [] raw)) := by
    simp only [hlViaTree, td]; simp [acc]
  unfold hlLemmonToFitchChecked
  split
  · rename_i G hG
    split
    · rename_i hc
      exact ⟨_, _, rfl, hc.1, hc.2.1, by rw [← hlFitchConclusion_delta]; exact hc.2.2, hc.2.2⟩
    · exact ⟨_, _, tree, fc, pr, fcc, cc⟩
  · exact ⟨_, _, tree, fc, pr, fcc, cc⟩

end LF
