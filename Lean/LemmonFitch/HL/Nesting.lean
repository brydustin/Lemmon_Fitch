/-
Port of LF_HLW_Nesting.thy: the emitted Fitch proof passes the nesting check, hence the scope
check, for every ancestor-classified tree.

The visible lines are an `ISet` and the completed boxes a list, so the Isabelle append equation
becomes the introduction rule `hlNest_append`: the suffix may be checked against any state the
prefix makes available.
-/
import LemmonFitch.HL.PremiseLayout
import LemmonFitch.HL.DerivationRenaming

namespace LF

mutual
def hlTopLines : HlFitchProof → List Int
  | [] => []
  | i :: F => hlTopLinesItem i ++ hlTopLines F
def hlTopLinesItem : HlFItem → List Int
  | .line n _ _ => [n]
  | .sub _ _ _ => []
end

def hlTopBoxes : HlFitchProof → List HlSubref
  | [] => []
  | .line _ _ _ :: F => hlTopBoxes F
  | .sub a _ body :: F => (a, hlSubLastLine a body) :: hlTopBoxes F

@[simp] theorem hlTopLines_nil : hlTopLines [] = [] := rfl
@[simp] theorem hlTopLines_line {n : Int} {p : HlFormula} {r : HlFRule} {F : HlFitchProof} :
    hlTopLines (.line n p r :: F) = n :: hlTopLines F := by simp [hlTopLines, hlTopLinesItem]
@[simp] theorem hlTopLines_sub {a : Int} {p : HlFormula} {body F : HlFitchProof} :
    hlTopLines (.sub a p body :: F) = hlTopLines F := by simp [hlTopLines, hlTopLinesItem]
@[simp] theorem hlTopLines_append (F G : HlFitchProof) : hlTopLines (F ++ G) = hlTopLines F ++ hlTopLines G := by
  induction F <;> simp_all [hlTopLines]
@[simp] theorem hlTopBoxes_nil : hlTopBoxes [] = [] := rfl
@[simp] theorem hlTopBoxes_line {n : Int} {p : HlFormula} {r : HlFRule} {F : HlFitchProof} :
    hlTopBoxes (.line n p r :: F) = hlTopBoxes F := rfl
@[simp] theorem hlTopBoxes_sub {a : Int} {p : HlFormula} {body F : HlFitchProof} :
    hlTopBoxes (.sub a p body :: F) = (a, hlSubLastLine a body) :: hlTopBoxes F := rfl
@[simp] theorem hlTopBoxes_append : ∀ (F G : HlFitchProof), hlTopBoxes (F ++ G) = hlTopBoxes F ++ hlTopBoxes G
  | [], _ => rfl
  | .line _ _ _ :: F, G => by simp [hlTopBoxes_append F G]
  | .sub _ _ _ :: F, G => by simp [hlTopBoxes_append F G]

theorem hlFitchNestingFrom_mono : ∀ (F : HlFitchProof) {d : Nat} {v v' : ISet} {b b' : List HlSubref},
    hlFitchNestingFrom d v b F = true → (∀ x ∈ v, x ∈ v') → (∀ s ∈ b, s ∈ b') →
      hlFitchNestingFrom d v' b' F = true
  | [], _, _, _, _, _, _, _, _ => rfl
  | .line n p r :: rest, _, _, _, _, _, h, hv, hb => by
      rw [hlNesting_line] at h ⊢
      refine ⟨⟨h.1.1, h.1.2.1, fun m hm => hv m (h.1.2.2.1 m hm), fun s hs => hb s (h.1.2.2.2 s hs)⟩, ?_⟩
      exact hlFitchNestingFrom_mono rest h.2 (fun x hx => by
        rcases ISet.mem_insert.1 hx with rfl | hx
        · exact ISet.mem_insert.2 (.inl rfl)
        · exact ISet.mem_insert.2 (.inr (hv x hx))) hb
  | .sub a p body :: rest, _, _, _, _, _, h, hv, hb => by
      rw [hlNesting_sub] at h ⊢
      refine ⟨⟨h.1.1, hlFitchNestingFrom_mono body h.1.2 (fun x hx => ?_) (fun s hs => hs)⟩,
        hlFitchNestingFrom_mono rest h.2 hv (fun s hs => ?_)⟩
      · rcases ISet.mem_insert.1 hx with rfl | hx
        · exact ISet.mem_insert.2 (.inl rfl)
        · exact ISet.mem_insert.2 (.inr (hv x hx))
      · rcases List.mem_cons.1 hs with rfl | hs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hb s hs)

/-- The suffix may be checked against any state the prefix makes available. -/
theorem hlNest_append : ∀ (F : HlFitchProof) {G : HlFitchProof} {d : Nat} {v V : ISet} {b B : List HlSubref},
    hlFitchNestingFrom d v b F = true → hlFitchNestingFrom d V B G = true →
    (∀ x ∈ V, x ∈ v ∨ x ∈ hlTopLines F) → (∀ s ∈ B, s ∈ b ∨ s ∈ hlTopBoxes F) →
      hlFitchNestingFrom d v b (F ++ G) = true
  | [], G, _, _, _, _, _, _, hG, hV, hB => by
      simp only [List.nil_append]
      exact hlFitchNestingFrom_mono G hG (fun x hx => by simpa using hV x hx) (fun s hs => by simpa using hB s hs)
  | .line n p r :: rest, G, _, _, V, _, B, hF, hG, hV, hB => by
      rw [hlNesting_line] at hF
      rw [List.cons_append, hlNesting_line]
      refine ⟨hF.1, hlNest_append rest hF.2 hG (fun x hx => ?_) (fun s hs => by simpa using hB s hs)⟩
      rcases hV x hx with h | h
      · exact .inl (ISet.mem_insert.2 (.inr h))
      · simp only [hlTopLines_line, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl (ISet.mem_insert.2 (.inl rfl))
        · exact .inr h
  | .sub a p body :: rest, G, _, _, V, _, B, hF, hG, hV, hB => by
      rw [hlNesting_sub] at hF
      rw [List.cons_append, hlNesting_sub]
      refine ⟨hF.1, hlNest_append rest hF.2 hG (fun x hx => by simpa using hV x hx) (fun s hs => ?_)⟩
      rcases hB s hs with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · simp only [hlTopBoxes_sub, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h

theorem hlNest_append_both {F G : HlFitchProof} {d : Nat} {v : ISet} {b : List HlSubref}
    (hF : hlFitchNestingFrom d v b F = true) (hG : hlFitchNestingFrom d v b G = true) :
    hlFitchNestingFrom d v b (F ++ G) = true :=
  hlNest_append F hF hG (fun _ hx => .inl hx) (fun _ hs => .inl hs)

theorem hlNest_snoc {F : HlFitchProof} {d : Nat} {v : ISet} {b : List HlSubref} {n : Int} {p : HlFormula}
    {r : HlFRule} (hF : hlFitchNestingFrom d v b F = true) (ha : r ≠ .assume) (hp : r ≠ .premise)
    (hc : ∀ m ∈ hlFitchCitedLines r, m ∈ v ∨ m ∈ hlTopLines F)
    (hs : ∀ s ∈ hlFitchCitedSubs r, s ∈ b ∨ s ∈ hlTopBoxes F) :
    hlFitchNestingFrom d v b (F ++ [.line n p r]) = true := by
  refine hlNest_append F hF (V := ISet.ofList (hlFitchCitedLines r) ∪ v) (B := hlFitchCitedSubs r ++ b) ?_
    (fun x hx => ?_) (fun s hs' => ?_)
  · rw [hlNesting_line]
    exact ⟨⟨ha, fun e => absurd e hp, fun m hm => ISet.mem_union.2 (.inl (ISet.mem_ofList.2 hm)),
      fun s hs' => List.mem_append_left _ hs'⟩, rfl⟩
  · rcases ISet.mem_union.1 hx with hx | hx
    · exact hc x (ISet.mem_ofList.1 hx)
    · exact .inl hx
  · rcases List.mem_append.1 hs' with hs' | hs'
    · exact hs s hs'
    · exact .inl hs'

theorem hlNest_box {d : Nat} {v : ISet} {b : List HlSubref} {a : Int} {af : HlFormula} {cb : HlFitchProof}
    (top : hlConcludesAtTop cb = true) (h : hlFitchNestingFrom (d + 1) (v.insert a) [] cb = true) :
    hlFitchNestingFrom d v b [.sub a af cb] = true := by
  rw [hlNesting_sub]; exact ⟨⟨top, h⟩, rfl⟩

theorem hlTopLines_last {F : HlFitchProof} {n : Int} {p : HlFormula} {r : HlFRule}
    (h : F.getLast? = some (.line n p r)) : n ∈ hlTopLines F := by
  have ne : F ≠ [] := by rintro rfl; cases h
  rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at h
  rw [← List.dropLast_concat_getLast ne, h]
  simp

theorem hlFitchLineNumbers_last {F : HlFitchProof} {n : Int} {p : HlFormula} {r : HlFRule}
    (h : F.getLast? = some (.line n p r)) : (hlFitchLineNumbers F).getLast? = some n := by
  have ne : F ≠ [] := by rintro rfl; cases h
  rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at h
  rw [← List.dropLast_concat_getLast ne, h]
  simp [List.getLast?_append, hlFitchLineNumbers, hlFitchItemLineNumbers]

/-! Only the labels of open leaves matter to citation visibility. -/

def hlEnvironmentVisible (env : HlLayoutEnvironment) (visible : ISet) (d : HlDerivation) : Prop :=
  ∀ nf ∈ hlOpenAssumptions d, hlEnvironmentLine env nf.1 ∈ visible

theorem hlEnvironmentVisible_rename {env : HlLayoutEnvironment} {visible : ISet} (old new : HlName)
    (d : HlDerivation) : hlEnvironmentVisible env visible (hlRenameDerivation old new d) ↔
      hlEnvironmentVisible env visible d := by
  simp only [hlEnvironmentVisible, hlOpenAssumptions_rename, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h nf hnf; exact h (nf.1, hlRenameFormula old new nf.2) nf hnf rfl
  · rintro h _ nf hnf rfl; exact h nf hnf

theorem hlEnvironmentVisible_repair {env : HlLayoutEnvironment} {visible : ISet} (base : Nat) :
    ∀ (count : Nat) (bad : List HlName) (d : HlDerivation),
      hlEnvironmentVisible env visible (hlRepairDerivation base count bad d).2.2 ↔
        hlEnvironmentVisible env visible d
  | _, [], _ => Iff.rfl
  | count, old :: olds, d => by
      simp only [hlRepairDerivation]
      rw [hlEnvironmentVisible_repair base (count + 1) olds, hlEnvironmentVisible_rename]

theorem hlEnvironmentVisible_extend {env : HlLayoutEnvironment} {visible : ISet} {d : HlDerivation}
    {a n : Int} {p : HlFormula} (h : ∀ nf ∈ hlOpenAssumptions d, nf.1 ≠ a → hlEnvironmentLine env nf.1 ∈ visible) :
    hlEnvironmentVisible ((a, n, p) :: env) (visible.insert n) d := by
  intro nf hnf
  simp only [hlEnvironmentLine]
  split
  · exact ISet.mem_insert.2 (.inl rfl)
  · rename_i hne; exact ISet.mem_insert.2 (.inr (h nf hnf (Ne.symm hne)))

/-! ## The closed box -/

theorem hlCloseBox_top {a bodyLine next1 : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : hlConcludesAtTop items = true) : hlConcludesAtTop (hlCloseBox a bf items bodyLine next1).1 = true := by
  unfold hlCloseBox; split
  · rfl
  · exact h

theorem hlCloseBox_nest {d : Nat} {W : ISet} {a bodyLine next1 : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : hlFitchNestingFrom d W [] items = true) (hl : bodyLine ∈ W ∨ bodyLine ∈ hlTopLines items) :
    hlFitchNestingFrom d W [] (hlCloseBox a bf items bodyLine next1).1 = true := by
  unfold hlCloseBox; split
  · rename_i c
    rw [c.1] at hl
    have hl' : bodyLine ∈ W := by simpa using hl
    rw [hlNesting_line]
    exact ⟨⟨by simp, by simp, fun m hm => by simp [hlFitchCitedLines] at hm; rw [hm]; exact hl',
      by simp [hlFitchCitedSubs]⟩, rfl⟩
  · exact h

theorem hlCloseBox_ref {a bodyLine next1 : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : items = [] ∨ ∃ p r, items.getLast? = some (.line bodyLine p r)) :
    hlSubLastLine a (hlCloseBox a bf items bodyLine next1).1 = (hlCloseBox a bf items bodyLine next1).2.1 := by
  unfold hlCloseBox; split
  · simp [hlSubLastLine, hlFitchLineNumbers, hlFitchItemLineNumbers]
  · rename_i c
    rcases h with rfl | ⟨p, r, h⟩
    · have : bodyLine = a := Classical.byContradiction fun hne => c ⟨rfl, hne⟩
      simp [hlSubLastLine, hlFitchLineNumbers, this]
    · simp [hlSubLastLine, hlFitchLineNumbers_last h]

/-! ## The returned line is visible -/

theorem hlEmitDerivationFuel_return_visible {fuel : List Unit} (ne : fuel ≠ []) (base : Nat)
    (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int) (count : Nat) {d : HlDerivation}
    {v : ISet} (cov : hlEnvironmentVisible env v d) :
    (hlEmitDerivationFuel fuel base env scope first count d).2.1 ∈ v ∨
      (hlEmitDerivationFuel fuel base env scope first count d).2.1 ∈
        hlTopLines (hlEmitDerivationFuel fuel base env scope first count d).1 := by
  rcases hlEmitDerivationFuel_last fuel base env scope first count d with h | ⟨j, h, -⟩
  · obtain ⟨i, hi, e⟩ := hlEmitDerivationFuel_empty ne base env scope first count d h
    rw [show (hlEmitDerivationFuel fuel base env scope first count d).2.1 = hlEnvironmentLine env i by rw [e]]
    left
    obtain ⟨phi, rule⟩ := d
    simp only [HlDerivation.rule] at hi
    rcases hi with rfl | rfl <;> exact cov (i, phi) (by simp [hlOpenAssumptions, hlRuleOpen])
  · exact .inr (hlTopLines_last h)

theorem hlEmitDerivationFuel_last' {fuel : List Unit} (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation) :
    (hlEmitDerivationFuel fuel base env scope first count d).1 = [] ∨
      ∃ p r, (hlEmitDerivationFuel fuel base env scope first count d).1.getLast? =
        some (.line (hlEmitDerivationFuel fuel base env scope first count d).2.1 p r) := by
  rcases hlEmitDerivationFuel_last fuel base env scope first count d with h | ⟨j, h, -⟩
  · exact .inl h
  · exact .inr ⟨_, _, h⟩

/-! ## Emitted fragments in citation position -/

theorem hlNest_unary {F : HlFitchProof} {d : Nat} {v : ISet} {b : List HlSubref} {k n : Int} {p : HlFormula}
    {r : HlFRule} (hF : hlFitchNestingFrom d v b F = true) (hk : k ∈ v ∨ k ∈ hlTopLines F)
    (ha : r ≠ .assume) (hp : r ≠ .premise) (hc : ∀ m ∈ hlFitchCitedLines r, m = k)
    (hs : hlFitchCitedSubs r = []) : hlFitchNestingFrom d v b (F ++ [.line n p r]) = true :=
  hlNest_snoc hF ha hp (fun m hm => hc m hm ▸ hk) (by simp [hs])

theorem hlNest_binary {F G : HlFitchProof} {d : Nat} {v : ISet} {b : List HlSubref} {k1 k2 n : Int}
    {p : HlFormula} {r : HlFRule} (hF : hlFitchNestingFrom d v b F = true)
    (hG : hlFitchNestingFrom d v b G = true) (hk1 : k1 ∈ v ∨ k1 ∈ hlTopLines F)
    (hk2 : k2 ∈ v ∨ k2 ∈ hlTopLines G) (ha : r ≠ .assume) (hp : r ≠ .premise)
    (hc : ∀ m ∈ hlFitchCitedLines r, m = k1 ∨ m = k2) (hs : hlFitchCitedSubs r = []) :
    hlFitchNestingFrom d v b (F ++ G ++ [.line n p r]) = true := by
  refine hlNest_snoc (hlNest_append_both hF hG) ha hp (fun m hm => ?_) (by simp [hs])
  rw [hlTopLines_append, List.mem_append]
  rcases hc m hm with rfl | rfl
  · exact hk1.imp id .inl
  · exact hk2.imp id .inr

theorem hlNest_emit_list (emit : Int → Nat → HlDerivation → HlEmitResult) {d : Nat} {v : ISet}
    {b : List HlSubref} : ∀ (ds : List HlDerivation),
    (∀ e ∈ ds, ∀ first count, hlFitchNestingFrom d v b (emit first count e).1 = true ∧
      ((emit first count e).2.1 ∈ v ∨ (emit first count e).2.1 ∈ hlTopLines (emit first count e).1)) →
    ∀ first count, hlFitchNestingFrom d v b (hlEmitDerivationsUsing emit first count ds).1 = true ∧
      ∀ k ∈ (hlEmitDerivationsUsing emit first count ds).2.1,
        k ∈ v ∨ k ∈ hlTopLines (hlEmitDerivationsUsing emit first count ds).1
  | [], _, _, _ => ⟨rfl, by simp [hlEmitDerivationsUsing]⟩
  | e :: ds, each, first, count => by
      have h1 := each e List.mem_cons_self first count
      have h2 := hlNest_emit_list emit ds (fun e' he' => each e' (List.mem_cons_of_mem _ he'))
        (emit first count e).2.2.1 (emit first count e).2.2.2
      simp only [hlEmitDerivationsUsing]
      refine ⟨hlNest_append_both h1.1 h2.1, fun k hk => ?_⟩
      rw [hlTopLines_append, List.mem_append]
      rcases List.mem_cons.1 hk with rfl | hk
      · exact h1.2.imp id .inl
      · exact (h2.2 k hk).imp id .inr

theorem hlListOpen_mem {e : HlDerivation} {nf : Int × HlFormula} :
    ∀ {ds : List HlDerivation}, e ∈ ds → nf ∈ hlOpenAssumptions e → nf ∈ hlListOpen ds
  | d :: ds, he, hnf => by
      simp only [hlListOpen, List.mem_append]
      rcases List.mem_cons.1 he with rfl | he
      · exact .inl hnf
      · exact .inr (hlListOpen_mem he hnf)

theorem list_append_two {α : Type} (F : List α) (x y : α) : F ++ [x, y] = F ++ [x] ++ [y] := by simp
theorem list_append_three {α : Type} (F : List α) (x y z : α) : F ++ [x, y, z] = F ++ [x] ++ [y] ++ [z] := by simp

/-! ## Discharge-pair visibility of the emitted proof

Every citation the emitter writes names a line already visible at its depth, and every discharge
pair it writes names a box in scope. -/

theorem hlEmitDerivationFuel_nesting : ∀ (fuel : List Unit) (base : Nat) (d : HlDerivation),
    hlDerivationSize d < fuel.length → ∀ (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int)
    (count : Nat) (depth : Nat) (v : ISet) (b : List HlSubref), hlEnvironmentVisible env v d →
      hlFitchNestingFrom depth v b (hlEmitDerivationFuel fuel base env scope first count d).1 = true
  | [], _, _, h, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: fs, base, .mk phi rule, hsz, env, scope, first, count, depth, v, b, cov => by
      have hsz' : hlRuleSize rule < fs.length := by
        simp only [hlDerivationSize, List.length_cons] at hsz; omega
      have IH : ∀ e, hlDerivationSize e < fs.length → ∀ env scope first count depth v b,
          hlEnvironmentVisible env v e →
            hlFitchNestingFrom depth v b (hlEmitDerivationFuel fs base env scope first count e).1 = true :=
        fun e he => hlEmitDerivationFuel_nesting fs base e he
      have ne : fs ≠ [] := by rintro rfl; simp at hsz'
      have RV : ∀ env scope first count (e : HlDerivation) (v : ISet), hlEnvironmentVisible env v e →
          (hlEmitDerivationFuel fs base env scope first count e).2.1 ∈ v ∨
            (hlEmitDerivationFuel fs base env scope first count e).2.1 ∈
              hlTopLines (hlEmitDerivationFuel fs base env scope first count e).1 :=
        fun env scope first count e v c => hlEmitDerivationFuel_return_visible ne base env scope first count c
      have cov' : ∀ nf ∈ hlRuleOpen phi rule, hlEnvironmentLine env nf.1 ∈ v := cov
      cases rule with
      | assume i | premise i => rfl
      | eqI | lem =>
          exact hlNest_snoc (F := []) rfl (by simp) (by simp) (by simp [hlFitchCitedLines])
            (by simp [hlFitchCitedSubs])
      | dn e | andE e | orI e | forallE e | existsI e | qn e =>
          have ce : hlEnvironmentVisible env v e := fun nf h => cov' nf (by simpa [hlRuleOpen] using h)
          have se : hlDerivationSize e < fs.length := by simp only [hlRuleSize] at hsz'; omega
          exact hlNest_unary (IH e se _ _ _ _ _ _ _ ce) (RV _ _ _ _ e v ce) (by simp) (by simp)
            (by simp [hlFitchCitedLines]) (by simp [hlFitchCitedSubs])
      | forallI e =>
          simp only [hlEmitDerivationFuel]
          have ce : hlEnvironmentVisible env v e := fun nf h => cov' nf (by simpa [hlRuleOpen] using h)
          have ce' := (hlEnvironmentVisible_repair base count (hlForallRepairConstants scope phi e) e).2 ce
          have se : hlDerivationSize (hlRepairDerivation base count (hlForallRepairConstants scope phi e) e).2.2
              < fs.length := by simp only [hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          exact hlNest_unary (IH _ se _ _ _ _ _ _ _ ce') (RV _ _ _ _ _ v ce') (by simp) (by simp)
            (by simp [hlFitchCitedLines]) (by simp [hlFitchCitedSubs])
      | mp e1 e2 | mt e1 e2 | andI e1 e2 | eqE e1 e2 | iffI e1 e2 | iffE e1 e2 =>
          have c1 : hlEnvironmentVisible env v e1 := fun nf h => cov' nf (by simp [hlRuleOpen, h])
          have c2 : hlEnvironmentVisible env v e2 := fun nf h => cov' nf (by simp [hlRuleOpen, h])
          have s1 : hlDerivationSize e1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize e2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          exact hlNest_binary (IH e1 s1 _ _ _ _ _ _ _ c1) (IH e2 s2 _ _ _ _ _ _ _ c2) (RV _ _ _ _ e1 v c1)
            (RV _ _ _ _ e2 v c2) (by simp) (by simp) (by simp [hlFitchCitedLines]) (by simp [hlFitchCitedSubs])
      | cp a af body | raa a af body =>
          simp only [hlEmitDerivationFuel]
          have cb : hlEnvironmentVisible ((a, first, af) :: env) (v.insert first) body :=
            hlEnvironmentVisible_extend fun nf h hne =>
              cov' nf (by simp [hlRuleOpen, hlDropAssumption, h, hne])
          have sb : hlDerivationSize body < fs.length := by simp only [hlRuleSize] at hsz'; omega
          refine hlNest_snoc (F := [.sub first af _]) (hlNest_box
            (hlCloseBox_top (hlEmitDerivationFuel_concludesAtTop _ _ _ _ _ _ _))
            (hlCloseBox_nest (IH body sb _ _ _ _ (depth + 1) _ [] cb) (RV _ _ _ _ body _ cb)))
            (by simp) (by simp) (by simp [hlFitchCitedLines]) (fun s hs => ?_)
          simp only [hlFitchCitedSubs, List.mem_singleton] at hs
          subst hs
          right
          simp only [hlTopBoxes_sub, hlTopBoxes_nil, List.mem_singleton, Prod.mk.injEq, true_and]
          exact (hlCloseBox_ref (hlEmitDerivationFuel_last' _ _ _ _ _ _)).symm
      | existsE src a af body =>
          simp only [hlEmitDerivationFuel]
          rw [list_append_two]
          have cs : hlEnvironmentVisible env v src := fun nf h => cov' nf (by simp [hlRuleOpen, h])
          have ss : hlDerivationSize src < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have cb0 : hlEnvironmentVisible ((a, (hlEmitDerivationFuel fs base env scope first count src).2.2.1,
              hlRenamePairsFormula (hlRepairDerivation base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
                (hlExistsRepairConstants scope af src phi) body).2.1 af) :: env)
              (v.insert (hlEmitDerivationFuel fs base env scope first count src).2.2.1) body :=
            hlEnvironmentVisible_extend fun nf h hne =>
              cov' nf (by simp [hlRuleOpen, hlDropAssumption, h, hne])
          have cb := (hlEnvironmentVisible_repair base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
            (hlExistsRepairConstants scope af src phi) body).2 cb0
          have sb : hlDerivationSize (hlRepairDerivation base (hlEmitDerivationFuel fs base env scope first count src).2.2.2
              (hlExistsRepairConstants scope af src phi) body).2.2 < fs.length := by
            simp only [hlRuleSize, hlRepairDerivation_size] at hsz' ⊢; omega
          refine hlNest_snoc (hlNest_append_both (IH src ss _ _ _ _ _ _ _ cs) (hlNest_box
            (hlCloseBox_top (hlEmitDerivationFuel_concludesAtTop _ _ _ _ _ _ _))
            (hlCloseBox_nest (IH _ sb _ _ _ _ (depth + 1) _ [] cb) (RV _ _ _ _ _ _ cb))))
            (by simp) (by simp) (fun m hm => ?_) (fun s hs => ?_)
          · simp only [hlFitchCitedLines, List.mem_singleton] at hm
            subst hm
            rw [hlTopLines_append, List.mem_append]
            exact (RV _ _ _ _ src v cs).imp id .inl
          · simp only [hlFitchCitedSubs, List.mem_singleton] at hs
            subst hs
            right
            simp only [hlTopBoxes_append, hlTopBoxes_sub, hlTopBoxes_nil, List.mem_append, List.mem_singleton,
              Prod.mk.injEq, true_and]
            exact .inr (hlCloseBox_ref (hlEmitDerivationFuel_last' _ _ _ _ _ _)).symm
      | orE d0 a1 f1 b1 a2 f2 b2 =>
          simp only [hlEmitDerivationFuel]
          rw [list_append_three]
          have c0 : hlEnvironmentVisible env v d0 := fun nf h => cov' nf (by simp [hlRuleOpen, h])
          have s0 : hlDerivationSize d0 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s1 : hlDerivationSize b1 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have s2 : hlDerivationSize b2 < fs.length := by simp only [hlRuleSize] at hsz'; omega
          have cb1 : ∀ n : Int, hlEnvironmentVisible ((a1, n, f1) :: env) (v.insert n) b1 := fun n =>
            hlEnvironmentVisible_extend fun nf h hne => cov' nf (by simp [hlRuleOpen, hlDropAssumption, h, hne])
          have cb2 : ∀ n : Int, hlEnvironmentVisible ((a2, n, f2) :: env) (v.insert n) b2 := fun n =>
            hlEnvironmentVisible_extend fun nf h hne => cov' nf (by simp [hlRuleOpen, hlDropAssumption, h, hne])
          refine hlNest_snoc (hlNest_append_both (hlNest_append_both (IH d0 s0 _ _ _ _ _ _ _ c0)
            (hlNest_box (hlCloseBox_top (hlEmitDerivationFuel_concludesAtTop _ _ _ _ _ _ _))
              (hlCloseBox_nest (IH b1 s1 _ _ _ _ (depth + 1) _ [] (cb1 _)) (RV _ _ _ _ _ _ (cb1 _)))))
            (hlNest_box (hlCloseBox_top (hlEmitDerivationFuel_concludesAtTop _ _ _ _ _ _ _))
              (hlCloseBox_nest (IH b2 s2 _ _ _ _ (depth + 1) _ [] (cb2 _)) (RV _ _ _ _ _ _ (cb2 _)))))
            (by simp) (by simp) (fun m hm => ?_) (fun s hs => ?_)
          · simp only [hlFitchCitedLines, List.mem_singleton] at hm
            subst hm
            simp only [hlTopLines_append, List.mem_append]
            exact (RV _ _ _ _ d0 v c0).imp id (fun h => .inl (.inl h))
          · simp only [hlFitchCitedSubs, List.mem_cons, List.not_mem_nil, or_false] at hs
            right
            simp only [hlTopBoxes_append, hlTopBoxes_sub, hlTopBoxes_nil, List.mem_append, List.mem_singleton]
            rcases hs with rfl | rfl
            · exact .inl (.inr (Prod.ext rfl (hlCloseBox_ref (hlEmitDerivationFuel_last' _ _ _ _ _ _)).symm))
            · exact .inr (Prod.ext rfl (hlCloseBox_ref (hlEmitDerivationFuel_last' _ _ _ _ _ _)).symm)
      | propTaut ds =>
          simp only [hlEmitDerivationFuel]
          have each : ∀ e ∈ ds, ∀ first count,
              hlFitchNestingFrom depth v b (hlEmitDerivationFuel fs base env scope first count e).1 = true ∧
              ((hlEmitDerivationFuel fs base env scope first count e).2.1 ∈ v ∨
                (hlEmitDerivationFuel fs base env scope first count e).2.1 ∈
                  hlTopLines (hlEmitDerivationFuel fs base env scope first count e).1) := by
            intro e he first count
            have ce : hlEnvironmentVisible env v e := fun nf h => cov' nf (by
              simp only [hlRuleOpen]; exact hlListOpen_mem he h)
            exact ⟨IH e (by have := hlListSize_mem he; simp only [hlRuleSize] at hsz'; omega) _ _ _ _ _ _ _ ce,
              RV _ _ _ _ e v ce⟩
          have L := hlNest_emit_list (fun nx ct d => hlEmitDerivationFuel fs base env scope nx ct d) ds each first count
          exact hlNest_snoc L.1 (by simp) (by simp) (fun m hm => L.2 m (by simpa [hlFitchCitedLines] using hm))
            (by simp [hlFitchCitedSubs])

/-! ## Ordinary citation visibility follows from discharge-pair visibility

`hlFitchScopeFrom` is the weaker check, so the nesting theorem carries it. -/

theorem hlFitchNestingFrom_scope : ∀ (F : HlFitchProof) {d : Nat} {v W : ISet} {b : List HlSubref},
    hlFitchNestingFrom d v b F = true → (∀ x ∈ v, x ∈ W) → (hlFitchScopeFrom d W F).isSome = true
  | [], _, _, _, _, _, _ => rfl
  | .line n p r :: rest, d, v, W, b, h, hv => by
      rw [hlNesting_line] at h
      have c : (r = .premise → d = 0) ∧ (∀ m ∈ hlFitchCitedLines r, m ∈ W) :=
        ⟨h.1.2.1, fun m hm => hv m (h.1.2.2.1 m hm)⟩
      simp only [hlFitchScopeFrom, hlFitchScopeItem]
      rw [ite_eq_left_of_eq_true _ _ (eq_true c)]
      exact hlFitchNestingFrom_scope rest h.2 (fun x hx => by
        rcases ISet.mem_insert.1 hx with rfl | hx
        · exact ISet.mem_insert.2 (.inl rfl)
        · exact ISet.mem_insert.2 (.inr (hv x hx)))
  | .sub a p body :: rest, d, v, W, b, h, hv => by
      rw [hlNesting_sub] at h
      have hb := hlFitchNestingFrom_scope body h.1.2 (W := W.insert a) (fun x hx => by
        rcases ISet.mem_insert.1 hx with rfl | hx
        · exact ISet.mem_insert.2 (.inl rfl)
        · exact ISet.mem_insert.2 (.inr (hv x hx)))
      obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hb
      simp only [hlFitchScopeFrom, hlFitchScopeItem, hV]
      exact hlFitchNestingFrom_scope rest h.2 (fun x hx =>
        ISet.mem_insert.2 (.inr (ISet.mem_insert.2 (.inr (hv x hx)))))

/-! ## The emitted proof, and the whole translation -/

theorem hlEmitDerivation_nesting (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count depth : Nat) {v : ISet} (b : List HlSubref) {d : HlDerivation}
    (cov : hlEnvironmentVisible env v d) :
    hlFitchNestingFrom depth v b (hlEmitDerivation base env scope first count d).1 = true :=
  hlEmitDerivationFuel_nesting _ base d (by simp) env scope first count depth v b cov

theorem hlEnvironmentLine_in_lines {i : Int} : ∀ {env : HlLayoutEnvironment}, i ∈ env.map (·.1) →
    hlEnvironmentLine env i ∈ env.map (·.2.1)
  | (s, m, q) :: env, h => by
      simp only [hlEnvironmentLine]
      split
      · exact List.mem_cons_self
      · rename_i hne
        have : i ∈ env.map (·.1) := by
          rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hne
          · exact h
        exact List.mem_cons_of_mem _ (hlEnvironmentLine_in_lines this)

theorem hlTopLines_premiseFitchLines : ∀ env : HlLayoutEnvironment,
    hlTopLines (hlPremiseFitchLines env) = env.map (·.2.1)
  | [] => rfl
  | e :: env => by
      simp only [hlPremiseFitchLines, List.map_cons, hlTopLines_line] at *
      rw [← hlTopLines_premiseFitchLines env]; rfl

theorem hlTopBoxes_premiseFitchLines : ∀ env : HlLayoutEnvironment, hlTopBoxes (hlPremiseFitchLines env) = []
  | [] => rfl
  | e :: env => by
      simp only [hlPremiseFitchLines, List.map_cons, hlTopBoxes_line] at *
      exact hlTopBoxes_premiseFitchLines env

theorem hlNesting_premiseFitchLines : ∀ (env : HlLayoutEnvironment) (v : ISet) (b : List HlSubref),
    hlFitchNestingFrom 0 v b (hlPremiseFitchLines env) = true
  | [], _, _ => rfl
  | e :: env, v, b => by
      simp only [hlPremiseFitchLines, List.map_cons]
      rw [hlNesting_line]
      exact ⟨⟨by simp, fun _ => rfl, by simp [hlFitchCitedLines], by simp [hlFitchCitedSubs]⟩,
        hlNesting_premiseFitchLines env _ _⟩

theorem hlNumberPremises_sources : ∀ (k : Int) (G : List (Int × HlFormula)),
    (hlNumberPremises k G).map (·.1) = G.map (·.1)
  | _, [] => rfl
  | k, _ :: G => by simp [hlNumberPremises, hlNumberPremises_sources (k + 1) G]

/-- The root environment lists every open assumption, so every leaf citation resolves to one of
the emitted premise lines. -/
theorem hlPremiseEnvironment_covers {d : HlDerivation} (h : ∀ nf ∈ hlOpenAssumptions d, nf ∈ hlPremisesOf d) :
    hlEnvironmentVisible (hlPremiseEnvironment d)
      (ISet.ofList (hlTopLines (hlPremiseFitchLines (hlPremiseEnvironment d)))) d := by
  intro nf hnf
  rw [ISet.mem_ofList, hlTopLines_premiseFitchLines]
  apply hlEnvironmentLine_in_lines
  rw [hlPremiseEnvironment, hlNumberPremises_sources, List.mem_map]
  exact ⟨nf, mem_hlSortKey.2 (hl_mem_remdupsI.2 (h nf hnf)), rfl⟩

theorem hlDerivationToFitch_nesting {d : HlDerivation} (h : ∀ nf ∈ hlOpenAssumptions d, nf ∈ hlPremisesOf d) :
    hlFitchNestingFrom 0 ∅ [] (hlDerivationToFitch d) = true := by
  unfold hlDerivationToFitch
  dsimp only
  refine hlNest_append _ (hlNesting_premiseFitchLines _ _ _)
    (hlEmitDerivation_nesting _ _ _ _ _ 0 [] (hlPremiseEnvironment_covers h))
    (fun x hx => .inr (ISet.mem_ofList.1 hx)) (fun s hs => by simp at hs)

theorem hlDerivationToFitch_wellFormed {d : HlDerivation} (h : ∀ nf ∈ hlOpenAssumptions d, nf ∈ hlPremisesOf d) :
    hlFitchWellFormed (hlDerivationToFitch d) = true :=
  hlFitchNestingFrom_scope _ (hlDerivationToFitch_nesting h) (fun _ hx => hx)

theorem hlClassified_premises_open (d : HlDerivation) :
    ∀ nf ∈ hlOpenAssumptions (hlClassifyAssumptions [] d), nf ∈ hlPremisesOf (hlClassifyAssumptions [] d) := by
  intro nf hnf
  rw [hlClassifyAssumptions_root_premises]
  rwa [hlClassifyAssumptions_open] at hnf

/-- Structural well-formedness of the emitter for every ancestor-classified tree. -/
theorem hlClassifiedDerivationToFitch_nestedWellFormed (d : HlDerivation) :
    hlFitchNestedWellFormed (hlDerivationToFitch (hlClassifyAssumptions [] d)) :=
  ⟨hlDerivationToFitch_nesting (hlClassified_premises_open d), hlDerivationToFitch_premises_first _,
   (hlDerivationToFitch_positive_sorted _).1, (hlDerivationToFitch_positive_sorted _).2,
   hlDerivationToFitch_concludesAtTop _⟩

theorem hlClassifiedDerivationToFitch_wellFormed (d : HlDerivation) :
    hlFitchWellFormed (hlDerivationToFitch (hlClassifyAssumptions [] d)) = true :=
  hlDerivationToFitch_wellFormed (hlClassified_premises_open d)

end LF
