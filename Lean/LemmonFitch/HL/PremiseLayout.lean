/-
Port of LF_HLW_Premise_Layout.thy: premise lines come first and only from the environment.
-/
import LemmonFitch.HL.Conclusion

namespace LF

def hlNoPremiseLines (F : HlFitchProof) : Prop := ∀ t ∈ hlFlattenFitch F, t.2.2 ≠ .premise

@[simp] theorem hlNoPremiseLines_nil : hlNoPremiseLines [] := by simp [hlNoPremiseLines, hlFlattenFitch]

@[simp] theorem hlNoPremiseLines_append {F G : HlFitchProof} :
    hlNoPremiseLines (F ++ G) ↔ hlNoPremiseLines F ∧ hlNoPremiseLines G := by
  simp only [hlNoPremiseLines, hlFlattenFitch_append, List.mem_append]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩,
    fun h t ht => ht.elim (h.1 t) (h.2 t)⟩

@[simp] theorem hlNoPremiseLines_line {n : Int} {p : HlFormula} {r : HlFRule} {F : HlFitchProof} :
    hlNoPremiseLines (.line n p r :: F) ↔ r ≠ .premise ∧ hlNoPremiseLines F := by
  simp [hlNoPremiseLines, hlFlattenFitch, hlFlattenFitchItem]

@[simp] theorem hlNoPremiseLines_sub {a : Int} {p : HlFormula} {body F : HlFitchProof} :
    hlNoPremiseLines (.sub a p body :: F) ↔ hlNoPremiseLines body ∧ hlNoPremiseLines F := by
  simp [hlNoPremiseLines, hlFlattenFitch, hlFlattenFitchItem, or_imp, forall_and]

theorem hlNoPremiseLines_emit_list (emit : Int → Nat → HlDerivation → HlEmitResult)
    (each : ∀ first count d, hlNoPremiseLines (emit first count d).1) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
      hlNoPremiseLines (hlEmitDerivationsUsing emit first count ds).1
  | [], _, _ => hlNoPremiseLines_nil
  | d :: ds, first, count => hlNoPremiseLines_append.2 ⟨each first count d, hlNoPremiseLines_emit_list emit each ds _ _⟩

theorem hlNoPremiseLines_closeBox {a bodyLine next1 : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : hlNoPremiseLines items) : hlNoPremiseLines (hlCloseBox a bf items bodyLine next1).1 := by
  unfold hlCloseBox; split <;> simp_all

theorem hlEmitDerivationFuel_no_premises : ∀ (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation),
    hlNoPremiseLines (hlEmitDerivationFuel fuel base env scope first count d).1
  | [], _, _, _, _, _, _ => hlNoPremiseLines_nil
  | _ :: fuel, base, env, scope, first, count, .mk phi rule => by
      have ih := hlEmitDerivationFuel_no_premises fuel base
      cases rule <;> simp [hlEmitDerivationFuel, ih, hlNoPremiseLines_closeBox,
        hlNoPremiseLines_emit_list _ (fun f c d => ih _ _ f c d)]

theorem hlEmitDerivation_no_premises (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count : Nat) (d : HlDerivation) :
    hlNoPremiseLines (hlEmitDerivation base env scope first count d).1 :=
  hlEmitDerivationFuel_no_premises _ _ _ _ _ _ _

theorem hlNoPremiseLines_root_premises : ∀ {F : HlFitchProof}, hlNoPremiseLines F → hlFitchPremises F = []
  | [], _ => rfl
  | .line n p r :: F, h => by
      rw [hlNoPremiseLines_line] at h
      simp [hlFitchPremises, h.1, hlNoPremiseLines_root_premises h.2]
  | .sub a p body :: F, h => by
      rw [hlNoPremiseLines_sub] at h
      simp [hlFitchPremises, hlNoPremiseLines_root_premises h.2]

@[simp] theorem hlNumberPremises_length : ∀ (first : Int) (G : List (Int × HlFormula)),
    (hlNumberPremises first G).length = G.length
  | _, [] => rfl
  | _, _ :: G => by simp [hlNumberPremises, hlNumberPremises_length _ G]

theorem hlNumberPremises_formulas : ∀ (first : Int) (G : List (Int × HlFormula)),
    (hlNumberPremises first G).map (·.2.2) = G.map (·.2)
  | _, [] => rfl
  | _, _ :: G => by simp [hlNumberPremises, hlNumberPremises_formulas _ G]

theorem hlPremiseFitchLines_premises : ∀ env : HlLayoutEnvironment,
    hlFitchPremises (hlPremiseFitchLines env) = env.map (·.2.2)
  | [] => rfl
  | e :: env => by simp [hlPremiseFitchLines, hlFitchPremises] at *; exact hlPremiseFitchLines_premises env

theorem hlPremiseEnvironment_formulas (d : HlDerivation) (p : HlFormula) :
    p ∈ (hlPremiseEnvironment d).map (·.2.2) ↔ ∃ nf ∈ hlPremisesOf d, nf.2 = p := by
  simp only [hlPremiseEnvironment, hlNumberPremises_formulas, List.mem_map, mem_hlSortKey, hl_mem_remdupsI]

theorem hlDerivationToFitch_premises (d : HlDerivation) (p : HlFormula) :
    p ∈ hlFitchPremises (hlDerivationToFitch d) ↔ ∃ nf ∈ hlPremisesOf d, nf.2 = p := by
  unfold hlDerivationToFitch
  dsimp only
  rw [hlFitchPremises_append, hlNoPremiseLines_root_premises (hlEmitDerivation_no_premises _ _ _ _ _ _),
    List.append_nil, hlPremiseFitchLines_premises, hlPremiseEnvironment_formulas]

theorem hlPremiseFitchLines_allocated : ∀ (first : Int) (G : List (Int × HlFormula)),
    hlAllocated first (hlPremiseFitchLines (hlNumberPremises first G)) (first + G.length)
  | first, [] => by simp [hlPremiseFitchLines, hlNumberPremises]
  | first, nf :: G => by
      have := hlAllocated_append (F := [_]) (hlAllocated_line first nf.2 .premise)
        (hlPremiseFitchLines_allocated (first + 1) G)
      have e : first + 1 + (G.length : Int) = first + ((G.length + 1 : Nat) : Int) := by omega
      rw [e] at this
      simpa [hlPremiseFitchLines, hlNumberPremises] using this

theorem hlNoPremiseLines_premises_first {F : HlFitchProof} (h : hlNoPremiseLines F) :
    hlFitchPremisesFirst F = true := by
  unfold hlFitchPremisesFirst
  rw [List.all_eq_true]
  intro t ht
  simpa using h t (List.dropWhile_sublist _ |>.subset ht)

theorem hlPremiseFitchLines_premises_first {F : HlFitchProof} (h : hlNoPremiseLines F) :
    ∀ env : HlLayoutEnvironment, hlFitchPremisesFirst (hlPremiseFitchLines env ++ F) = true
  | [] => hlNoPremiseLines_premises_first h
  | e :: env => by
      have ih := hlPremiseFitchLines_premises_first h env
      unfold hlFitchPremisesFirst at ih ⊢
      simpa [hlPremiseFitchLines, hlFlattenFitch, hlFlattenFitchItem, List.dropWhile_cons] using ih

theorem hlDerivationToFitch_premises_first (d : HlDerivation) :
    hlFitchPremisesFirst (hlDerivationToFitch d) = true :=
  hlPremiseFitchLines_premises_first (hlEmitDerivation_no_premises _ _ _ _ _ _) _

theorem hlPremiseEnvironment_allocated (d : HlDerivation) :
    hlAllocated 1 (hlPremiseFitchLines (hlPremiseEnvironment d)) (1 + (hlPremiseEnvironment d).length) := by
  have := hlPremiseFitchLines_allocated 1 (hlSortKey Prod.fst (remdupsI (hlPremisesOf d)))
  simpa [hlPremiseEnvironment] using this

theorem hlDerivationToFitch_allocated (d : HlDerivation) : ∃ after, hlAllocated 1 (hlDerivationToFitch d) after :=
  ⟨_, hlAllocated_append (hlPremiseEnvironment_allocated d) (hlEmitDerivation_allocated _ _ _ _ _ _)⟩

theorem hlDerivationToFitch_positive_sorted (d : HlDerivation) :
    (∀ n ∈ hlFitchLineNumbers (hlDerivationToFitch d), 0 < n) ∧
      (hlFitchLineNumbers (hlDerivationToFitch d)).Pairwise (· < ·) := by
  obtain ⟨after, h⟩ := hlDerivationToFitch_allocated d
  exact ⟨fun n hn => by have := hlAllocated_range h hn; omega, hlAllocated_sorted h⟩

theorem hlPremiseFitchLines_concludesAtTop (env : HlLayoutEnvironment) :
    hlConcludesAtTop (hlPremiseFitchLines env) = true := by
  unfold hlConcludesAtTop hlPremiseFitchLines
  cases h : (env.map fun e => HlFItem.line e.2.1 e.2.2 .premise).getLast? with
  | none => rfl
  | some x =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? h)
      rfl

theorem hlConcludesAtTop_append {F G : HlFitchProof} (hF : hlConcludesAtTop F = true)
    (hG : hlConcludesAtTop G = true) : hlConcludesAtTop (F ++ G) = true := by
  unfold hlConcludesAtTop at *
  rw [List.getLast?_append]
  cases h : G.getLast? with
  | none => simpa using hF
  | some x => rw [h] at hG; simpa using hG

theorem hlDerivationToFitch_concludesAtTop (d : HlDerivation) :
    hlConcludesAtTop (hlDerivationToFitch d) = true :=
  hlConcludesAtTop_append (hlPremiseFitchLines_concludesAtTop _) (hlEmitDerivation_concludesAtTop _ _ _ _ _ _)

end LF
