/-
Port of LF_HLW_Fresh.thy: fresh eigenconstants, and what the emitter's repair does and does not
change.  Isabelle's `nlen` is `String.length` here.
-/
import LemmonFitch.HL.Nesting

namespace LF

/-! ## Name lengths bound the repair counter -/

@[simp] theorem hlFreshIndex_length (base k : Nat) : (hlFreshIndex base k).length = base + k := by
  simp [hlFreshIndex]

theorem hlFreshIndex_nonempty {base : Nat} (k : Nat) (h : 0 < base) : hlFreshIndex base k ≠ "" := by
  intro e
  have := congrArg String.length e
  simp at this; omega

def HlNamesBelow (base cnt : Nat) (d : HlDerivation) : Prop :=
  ∀ c ∈ hlDerivationConstants d, c.length < base + cnt

theorem hlNamesBelow_mono {base cnt cnt' : Nat} {d : HlDerivation} (h : HlNamesBelow base cnt d)
    (le : cnt ≤ cnt') : HlNamesBelow base cnt' d := fun c hc => by have := h c hc; omega

theorem hlNamesBelow_sub {base cnt : Nat} {d e : HlDerivation} (h : HlNamesBelow base cnt d)
    (s : ∀ c ∈ hlDerivationConstants e, c ∈ hlDerivationConstants d) : HlNamesBelow base cnt e :=
  fun c hc => h c (s c hc)

theorem hlNamesBelow_fresh {base cnt : Nat} {d : HlDerivation} (h : HlNamesBelow base cnt d) :
    hlFreshIndex base cnt ∉ hlDerivationConstants d := fun hc => by
  have := h _ hc; simp at this

theorem hlListFormulas_mem {e : HlDerivation} {q : HlFormula} :
    ∀ {ds : List HlDerivation}, e ∈ ds → q ∈ hlDerivationFormulas e → q ∈ hlListFormulas ds
  | d :: ds, he, hq => by
      simp only [hlListFormulas, List.mem_append]
      rcases List.mem_cons.1 he with rfl | he
      · exact .inl hq
      · exact .inr (hlListFormulas_mem he hq)

theorem hlDerivationFormulas_sub {e : HlDerivation} {f : HlFormula} {r : HlDRule} (he : e ∈ hlSubDerivations r)
    {q : HlFormula} (hq : q ∈ hlDerivationFormulas e) : q ∈ hlDerivationFormulas (.mk f r) := by
  cases r <;> simp only [hlSubDerivations, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    first
    | (exact List.mem_cons_of_mem _ (hlListFormulas_mem he hq))
    | (rcases he with rfl | rfl | rfl <;> simp [hlDerivationFormulas, hlRuleFormulas, hq])
    | (rcases he with rfl | rfl <;> simp [hlDerivationFormulas, hlRuleFormulas, hq])
    | (subst he; simp [hlDerivationFormulas, hlRuleFormulas, hq])

theorem hlDerivationConstants_sub {e : HlDerivation} {f : HlFormula} {r : HlDRule} (he : e ∈ hlSubDerivations r) :
    ∀ c ∈ hlDerivationConstants e, c ∈ hlDerivationConstants (.mk f r) := by
  intro c hc
  simp only [hlDerivationConstants, List.mem_flatMap] at hc ⊢
  obtain ⟨q, hq, hcq⟩ := hc
  exact ⟨q, hlDerivationFormulas_sub he hq, hcq⟩

/-! ## The counter never runs backwards -/

theorem hlRepairDerivation_count_le (base : Nat) : ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
    count ≤ (hlRepairDerivation base count bad d).1
  | _, [], _ => Nat.le_refl _
  | count, old :: olds, d => by
      simp only [hlRepairDerivation]
      exact Nat.le_trans (Nat.le_succ _) (hlRepairDerivation_count_le base (count + 1) olds _)

theorem hlCount_emit_list (emit : Int → Nat → HlDerivation → HlEmitResult)
    (step : ∀ fi ct e, ct ≤ (emit fi ct e).2.2.2) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
      count ≤ (hlEmitDerivationsUsing emit first count ds).2.2.2
  | [], _, _ => Nat.le_refl _
  | e :: ds, first, count => by
      simp only [hlEmitDerivationsUsing]
      exact Nat.le_trans (step first count e) (hlCount_emit_list emit step ds _ _)

theorem hlEmitDerivationFuel_count_le : ∀ (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation),
    count ≤ (hlEmitDerivationFuel fuel base env scope first count d).2.2.2
  | [], _, _, _, _, _, _ => Nat.le_refl _
  | _ :: fuel, base, env, scope, first, count, .mk phi rule => by
      have ih := hlEmitDerivationFuel_count_le fuel base
      have L := hlCount_emit_list _ (fun fi ct e => ih env scope fi ct e)
      cases rule <;> simp only [hlEmitDerivationFuel] <;>
        repeat (first
          | exact Nat.le_refl _
          | refine Nat.le_trans ?_ (ih _ _ _ _ _)
          | refine Nat.le_trans ?_ (hlRepairDerivation_count_le _ _ _ _)
          | refine Nat.le_trans ?_ (L _ _ _))

/-! ## What the repair does to open assumptions and constants -/

theorem hlRenamePairsFormula_absent : ∀ {pairs : List (HlName × HlName)} {f : HlFormula},
    (∀ op ∈ pairs, op.1 ∉ hlConstantsInFormula f) → hlRenamePairsFormula pairs f = f
  | [], _, _ => rfl
  | (old, new) :: pairs, f, h => by
      have h0 : old ∉ hlConstantsInFormula f := h (old, new) List.mem_cons_self
      simp only [hlRenamePairsFormula, hlRenameFormula_absent h0]
      exact hlRenamePairsFormula_absent fun op hop => h op (List.mem_cons_of_mem _ hop)

theorem hlRepairDerivation_pairs_fst (base : Nat) : ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
    (hlRepairDerivation base count bad d).2.1.map Prod.fst = bad
  | _, [], _ => rfl
  | count, old :: olds, d => by
      simp only [hlRepairDerivation, List.map_cons, hlRepairDerivation_pairs_fst base (count + 1) olds]

theorem hlRepairDerivation_pairs_mem {base count : Nat} {bad : List HlName} {d : HlDerivation}
    {op : HlName × HlName} (h : op ∈ (hlRepairDerivation base count bad d).2.1) : op.1 ∈ bad := by
  rw [← hlRepairDerivation_pairs_fst base count bad d]; exact List.mem_map_of_mem h

theorem hlOpenAssumptions_repair (base : Nat) : ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
    hlOpenAssumptions (hlRepairDerivation base count bad d).2.2 =
      (hlOpenAssumptions d).map fun nf => (nf.1, hlRenamePairsFormula (hlRepairDerivation base count bad d).2.1 nf.2)
  | _, [], _ => by simp [hlRepairDerivation, hlRenamePairsFormula]
  | count, old :: olds, d => by
      simp only [hlRepairDerivation]
      rw [hlOpenAssumptions_repair base (count + 1) olds, hlOpenAssumptions_rename, List.map_map]
      rfl

/-- Renaming only constants that occur in none of the formulas leaves the list alone. -/
theorem hlRenamePairs_map_id {pairs : List (HlName × HlName)} {bad : List HlName}
    (hp : ∀ op ∈ pairs, op.1 ∈ bad) {G : List (Int × HlFormula)}
    (fresh : ∀ old ∈ bad, old ∉ hlConstantsInScope (G.map (·.2))) :
    (G.map fun nf => (nf.1, hlRenamePairsFormula pairs nf.2)) = G := by
  apply (List.map_congr_left fun nf hnf => ?_).trans (List.map_id _)
  rw [hlRenamePairsFormula_absent fun op hop hc => fresh op.1 (hp op hop) ?_]
  · rfl
  · simp only [hlConstantsInScope, List.mem_flatMap, List.mem_map]
    exact ⟨nf.2, ⟨nf, hnf, rfl⟩, hc⟩

theorem hlOpenAssumptions_repair_unchanged {base count : Nat} {bad : List HlName} {d : HlDerivation}
    (fresh : ∀ old ∈ bad, old ∉ hlConstantsInScope (hlOpenFormulas d)) :
    hlOpenAssumptions (hlRepairDerivation base count bad d).2.2 = hlOpenAssumptions d := by
  rw [hlOpenAssumptions_repair]
  exact hlRenamePairs_map_id (fun _ hop => hlRepairDerivation_pairs_mem hop) fresh

theorem hlNamesBelow_rename {base count : Nat} {d : HlDerivation} (old : HlName) (h : HlNamesBelow base count d) :
    HlNamesBelow base (count + 1) (hlRenameDerivation old (hlFreshIndex base count) d) := by
  intro c hc
  rw [hlRenameDerivation_constants, List.mem_map] at hc
  obtain ⟨u, hu, rfl⟩ := hc
  unfold hlRenameName
  split
  · simp
  · have := h u hu; omega

theorem hlNamesBelow_repair (base : Nat) : ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
    HlNamesBelow base count d →
      HlNamesBelow base (hlRepairDerivation base count bad d).1 (hlRepairDerivation base count bad d).2.2
  | _, [], _, h => h
  | count, old :: olds, d, h => by
      simp only [hlRepairDerivation]
      exact hlNamesBelow_repair base (count + 1) olds _ (hlNamesBelow_rename old h)

theorem hlDerivationOK_repair {base : Nat} (hb : 0 < base) : ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
    hlDerivationOK d = true → HlNamesBelow base count d → (∀ old ∈ bad, old ≠ "") →
      hlDerivationOK (hlRepairDerivation base count bad d).2.2 = true
  | _, [], _, ok, _, _ => ok
  | count, old :: olds, d, ok, nb, ne => by
      simp only [hlRepairDerivation]
      have fr : HlFreshIn (hlFreshIndex base count) (hlDerivationFormulas d) := fun q hq hc =>
        hlNamesBelow_fresh nb (List.mem_flatMap.2 ⟨q, hq, hc⟩)
      exact hlDerivationOK_repair hb (count + 1) olds _
        (hlDerivationOK_rename (ne old List.mem_cons_self) (hlFreshIndex_nonempty count hb) d ok fr)
        (hlNamesBelow_rename old nb) (fun o ho => ne o (List.mem_cons_of_mem _ ho))

/-! ## Abstraction only forgets the constants it abstracts -/

theorem hlAbstractMany_constants : ∀ {ps : List (HlName × HlName)} {p q : HlFormula},
    hlAbstractMany ps p = some q → ∀ c ∈ hlConstantsInFormula p,
      c ∈ hlConstantsInFormula q ∨ c ∈ ps.map Prod.snd
  | [], p, q, h, c, hc => by
      simp only [hlAbstractMany, Option.some.injEq] at h; subst h; exact .inl hc
  | (x, a) :: ps, p, q, h, c, hc => by
      simp only [hlAbstractMany] at h
      split at h
      · cases h
      · rename_i r hr
        by_cases e : c = a
        · exact .inr (by simp [e])
        · have hc' : c ∈ hlConstantsInFormula r := by
            rw [hlAbstractConstantFree_constants hr]; simp [hc, e]
          rcases hlAbstractMany_constants h c hc' with h1 | h1
          · exact .inl h1
          · exact .inr (List.mem_cons_of_mem _ h1)

/-! ## The repair only renames eigenconstants

The constants a repair renames are exactly the ones the rule's own freshness condition already
forbids in the surrounding assumptions. -/

theorem mem_hlForallRepairConstants {scope : List HlFormula} {goal : HlFormula} {d : HlDerivation} {c : HlName} :
    c ∈ hlForallRepairConstants scope goal d ↔
      c ∈ hlConstantsInFormula d.formula ∧ c ∉ hlConstantsInFormula goal ∧ c ∈ hlConstantsInScope scope := by
  simp [hlForallRepairConstants]

theorem mem_hlExistsRepairConstants {scope : List HlFormula} {asm goal : HlFormula} {src : HlDerivation}
    {c : HlName} : c ∈ hlExistsRepairConstants scope asm src goal ↔
      c ∈ hlConstantsInFormula asm ∧ c ∉ hlConstantsInFormula src.formula ∧ c ∉ hlConstantsInFormula goal ∧
        c ∈ hlConstantsInScope scope := by
  simp [hlExistsRepairConstants]

theorem hlForallAttempt_witness {F : List HlName} {src core : HlFormula} {xs : List HlName} {t : Nat}
    {c : HlName} (h : hlForallAttempt F src xs core t = true) (hc : c ∈ hlConstantsInFormula src)
    (nc : c ∉ hlConstantsInFormula core) : c ∉ F ∧ c ≠ "" := by
  simp only [hlForallAttempt] at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨abst, fresh⟩ := h
    rcases hlAbstractMany_constants abst c hc with h | h
    · rw [hlPrefixForalls_constants] at h; exact absurd h nc
    · obtain ⟨xc, hxc, rfl⟩ := List.mem_map.1 h
      exact ⟨fresh xc hxc, by simpa using (List.mem_filter.1 hxc).2⟩
  · simp at h

theorem hlForallIntroStep_witness {src goal : HlFormula} {G : List HlFormula} {c : HlName}
    (step : hlForallIntroStep src goal G = true) (hc : c ∈ hlConstantsInFormula src)
    (nc : c ∉ hlConstantsInFormula goal) : c ∉ hlConstantsInScope G ∧ c ≠ "" := by
  simp only [hlForallIntroStep, Bool.and_eq_true, List.any_eq_true] at step
  obtain ⟨-, t, -, ha⟩ := step
  exact hlForallAttempt_witness ha hc (by rwa [hlCollectForalls_constants])

theorem hlExistsElimStep_witness {src asm goal : HlFormula} {G : List HlFormula} {c : HlName}
    (step : hlExistsElimStep src asm goal G = true) (hc : c ∈ hlConstantsInFormula asm)
    (n1 : c ∉ hlConstantsInFormula src) (n2 : c ∉ hlConstantsInFormula goal) :
    c ∉ hlConstantsInScope G ∧ c ≠ "" := by
  simp only [hlExistsElimStep] at step
  split at step
  · split at step
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at step
      obtain ⟨-, abst, fresh⟩ := step
      rcases hlAbstractMany_constants abst c hc with h | h
      · rw [hlPrefixExists_constants, hlCollectExists_constants] at h; exact absurd h n1
      · obtain ⟨xc, hxc, rfl⟩ := List.mem_map.1 h
        have := fresh xc hxc
        exact ⟨this.2, by simpa using (List.mem_filter.1 hxc).2⟩
    · simp at step
  · simp at step

theorem hlForallRepair_fresh {phi : HlFormula} {e : HlDerivation} (scope : List HlFormula)
    (ok : hlDerivationOK (.mk phi (.forallI e)) = true) :
    ∀ old ∈ hlForallRepairConstants scope phi e, old ∉ hlConstantsInScope (hlOpenFormulas e) ∧ old ≠ "" := by
  intro old mem
  rw [mem_hlForallRepairConstants] at mem
  simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true] at ok
  exact hlForallIntroStep_witness ok.2 mem.1 mem.2.1

theorem hlExistsRepair_fresh {phi af : HlFormula} {src body : HlDerivation} {a : Int} (scope : List HlFormula)
    (ok : hlDerivationOK (.mk phi (.existsE src a af body)) = true) :
    ∀ old ∈ hlExistsRepairConstants scope af src phi,
      old ∉ hlConstantsInScope ((hlDropAssumption a (hlOpenAssumptions body)).map (·.2)) ∧ old ≠ "" := by
  intro old mem
  rw [mem_hlExistsRepairConstants] at mem
  simp only [hlDerivationOK, hlRuleOK', Bool.and_eq_true] at ok
  exact hlExistsElimStep_witness ok.2 mem.1 mem.2.1 mem.2.2.1

/-! ## The repair commutes with the node it is performed under -/

theorem hlRepairDerivation_ForallI (base : Nat) {phi : HlFormula} : ∀ (count : Nat) (bad : List HlName)
    (e : HlDerivation), (∀ old ∈ bad, old ∉ hlConstantsInFormula phi) →
    hlRepairDerivation base count bad (.mk phi (.forallI e)) =
      ((hlRepairDerivation base count bad e).1, (hlRepairDerivation base count bad e).2.1,
        .mk phi (.forallI (hlRepairDerivation base count bad e).2.2))
  | _, [], _, _ => rfl
  | count, old :: olds, e, h => by
      have hp : hlRenameFormula old (hlFreshIndex base count) phi = phi :=
        hlRenameFormula_absent (h old List.mem_cons_self)
      simp only [hlRepairDerivation, hlRenameDerivation, hlRenameRule, hp]
      rw [hlRepairDerivation_ForallI base (count + 1) olds _ fun o ho => h o (List.mem_cons_of_mem _ ho)]

theorem hlRepairDerivation_ExistsE (base : Nat) {phi : HlFormula} {a : Int} : ∀ (count : Nat) (bad : List HlName)
    (src body : HlDerivation) (af : HlFormula), (∀ old ∈ bad, old ∉ hlConstantsInFormula phi) →
    hlRepairDerivation base count bad (.mk phi (.existsE src a af body)) =
      ((hlRepairDerivation base count bad body).1, (hlRepairDerivation base count bad body).2.1,
        .mk phi (.existsE (hlRepairDerivation base count bad src).2.2 a
          (hlRenamePairsFormula (hlRepairDerivation base count bad body).2.1 af)
          (hlRepairDerivation base count bad body).2.2))
  | _, [], _, _, _, _ => rfl
  | count, old :: olds, src, body, af, h => by
      have hp : hlRenameFormula old (hlFreshIndex base count) phi = phi :=
        hlRenameFormula_absent (h old List.mem_cons_self)
      simp only [hlRepairDerivation, hlRenameDerivation, hlRenameRule, hp]
      rw [hlRepairDerivation_ExistsE base (count + 1) olds _ _ _ fun o ho => h o (List.mem_cons_of_mem _ ho)]
      rfl

theorem hlDerivationFormula_repair (base : Nat) : ∀ (count : Nat) (bad : List HlName) (e : HlDerivation),
    (hlRepairDerivation base count bad e).2.2.formula =
      hlRenamePairsFormula (hlRepairDerivation base count bad e).2.1 e.formula
  | _, [], _ => rfl
  | count, old :: olds, e => by
      simp only [hlRepairDerivation]
      rw [hlDerivationFormula_repair base (count + 1) olds, hlRenameDerivation_formula]
      rfl

theorem hlDerivationFormula_repair_absent {base count : Nat} {bad : List HlName} {e : HlDerivation}
    (fresh : ∀ old ∈ bad, old ∉ hlConstantsInFormula e.formula) :
    (hlRepairDerivation base count bad e).2.2.formula = e.formula := by
  rw [hlDerivationFormula_repair]
  exact hlRenamePairsFormula_absent fun op hop => fresh op.1 (hlRepairDerivation_pairs_mem hop)

theorem hlDropAssumption_repair {base count : Nat} {bad : List HlName} {e : HlDerivation} {a : Int}
    (fresh : ∀ old ∈ bad, old ∉ hlConstantsInScope ((hlDropAssumption a (hlOpenAssumptions e)).map (·.2))) :
    hlDropAssumption a (hlOpenAssumptions (hlRepairDerivation base count bad e).2.2) =
      hlDropAssumption a (hlOpenAssumptions e) := by
  rw [hlOpenAssumptions_repair, hlDropAssumption_map]
  exact hlRenamePairs_map_id (fun _ hop => hlRepairDerivation_pairs_mem hop) fresh

end LF
