/-
Port of LF_HLW_Layout.thy: structural invariants of the exact derivation-to-Fitch emitter.
-/
import LemmonFitch.HL.Renaming

namespace LF
open HlFormula

theorem mem_hlInsortKey {β : Type} {f : β → Int} {x y : β} : ∀ {ys : List β},
    y ∈ hlInsortKey f x ys ↔ y = x ∨ y ∈ ys
  | [] => by simp [hlInsortKey]
  | z :: zs => by
      unfold hlInsortKey
      split
      · simp
      · simp only [List.mem_cons, mem_hlInsortKey (ys := zs)]; exact or_left_comm

theorem mem_hlSortKey {β : Type} {f : β → Int} {y : β} : ∀ {xs : List β}, y ∈ hlSortKey f xs ↔ y ∈ xs
  | [] => by simp [hlSortKey]
  | x :: xs => by
      simp only [hlSortKey, List.foldr_cons] at *
      rw [mem_hlInsortKey, List.mem_cons, ← hlSortKey, mem_hlSortKey]

theorem hl_mem_remdupsI {α : Type} [DecidableEq α] {y : α} : ∀ {xs : List α}, y ∈ remdupsI xs ↔ y ∈ xs
  | [] => by simp [remdupsI]
  | x :: xs => by
      unfold remdupsI
      split
      · rename_i h; rw [hl_mem_remdupsI, List.mem_cons]
        constructor
        · exact .inr
        · rintro (rfl | h')
          · exact h
          · exact h'
      · simp [hl_mem_remdupsI]

/-! ## Unfolding lemmas for single items -/

@[simp] theorem hlFlattenFitch_line (n : Int) (p : HlFormula) (r : HlFRule) (rest : HlFitchProof) :
    hlFlattenFitch (.line n p r :: rest) = (n, p, r) :: hlFlattenFitch rest := by
  simp [hlFlattenFitch, hlFlattenFitchItem]
@[simp] theorem hlFlattenFitch_sub (a : Int) (p : HlFormula) (body rest : HlFitchProof) :
    hlFlattenFitch (.sub a p body :: rest) = (a, p, .assume) :: (hlFlattenFitch body ++ hlFlattenFitch rest) := by
  simp [hlFlattenFitch, hlFlattenFitchItem]
@[simp] theorem hlFitchLineNumbers_line (n : Int) (p : HlFormula) (r : HlFRule) (rest : HlFitchProof) :
    hlFitchLineNumbers (.line n p r :: rest) = n :: hlFitchLineNumbers rest := by
  simp [hlFitchLineNumbers, hlFitchItemLineNumbers]
@[simp] theorem hlFitchLineNumbers_sub (a : Int) (p : HlFormula) (body rest : HlFitchProof) :
    hlFitchLineNumbers (.sub a p body :: rest) = a :: (hlFitchLineNumbers body ++ hlFitchLineNumbers rest) := by
  simp [hlFitchLineNumbers, hlFitchItemLineNumbers]

theorem hlNesting_line {d : Nat} {v : ISet} {b : List HlSubref} {n : Int} {p : HlFormula} {r : HlFRule}
    {rest : HlFitchProof} :
    hlFitchNestingFrom d v b (.line n p r :: rest) = true ↔
      (r ≠ .assume ∧ (r = .premise → d = 0) ∧ (∀ m ∈ hlFitchCitedLines r, m ∈ v) ∧
        (∀ s ∈ hlFitchCitedSubs r, s ∈ b)) ∧ hlFitchNestingFrom d (v.insert n) b rest = true := by
  simp only [hlFitchNestingFrom, hlFitchNestingItem]
  by_cases hc : r ≠ .assume ∧ (r = .premise → d = 0) ∧ (∀ m ∈ hlFitchCitedLines r, m ∈ v) ∧
      (∀ s ∈ hlFitchCitedSubs r, s ∈ b)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact ⟨fun h => (by cases h), fun h => absurd h.1 hc⟩

theorem hlNesting_sub {d : Nat} {v : ISet} {b : List HlSubref} {a : Int} {p : HlFormula}
    {body rest : HlFitchProof} :
    hlFitchNestingFrom d v b (.sub a p body :: rest) = true ↔
      (hlConcludesAtTop body = true ∧ hlFitchNestingFrom (d + 1) (v.insert a) [] body = true) ∧
        hlFitchNestingFrom d v ((a, hlSubLastLine a body) :: b) rest = true := by
  simp only [hlFitchNestingFrom, hlFitchNestingItem]
  by_cases hc : (hlConcludesAtTop body && hlFitchNestingFrom (d + 1) (v.insert a) [] body) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; simp only [Bool.and_eq_true] at hc; simp only [hc, true_and]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; simp only [Bool.and_eq_true] at hc; simp only [hc, false_and, Bool.false_eq_true]

/-! ## Fresh consecutive allocation -/

@[simp] theorem hlFitchLineNumbers_append (F G : HlFitchProof) :
    hlFitchLineNumbers (F ++ G) = hlFitchLineNumbers F ++ hlFitchLineNumbers G := by
  induction F <;> simp_all [hlFitchLineNumbers]

@[simp] theorem hlFitchPremises_append (F G : HlFitchProof) :
    hlFitchPremises (F ++ G) = hlFitchPremises F ++ hlFitchPremises G := by
  induction F with
  | nil => rfl
  | cons a F ih => cases a <;> simp only [List.cons_append, hlFitchPremises] <;> (try split) <;> simp [ih]

/-- `n` consecutive integers from `a`. -/
def hlUptoN (a : Int) : Nat → List Int
  | 0 => []
  | n + 1 => a :: hlUptoN (a + 1) n

/-- Isabelle's `[a..b - 1]`. -/
def hlUpto (a b : Int) : List Int := hlUptoN a (b - a).toNat

theorem hlUptoN_append (a : Int) (m n : Nat) : hlUptoN a m ++ hlUptoN (a + m) n = hlUptoN a (m + n) := by
  induction m generalizing a with
  | zero => simp [hlUptoN]
  | succ m ih =>
      rw [Nat.add_right_comm, hlUptoN, hlUptoN, List.cons_append, ← ih (a + 1)]
      congr 3; omega

theorem hlUpto_append {a m b : Int} (h1 : a ≤ m) (h2 : m ≤ b) : hlUpto a m ++ hlUpto m b = hlUpto a b := by
  unfold hlUpto
  have e1 : a + ((m - a).toNat : Int) = m := by omega
  have e2 : (b - a).toNat = (m - a).toNat + (b - m).toNat := by omega
  rw [e2, ← hlUptoN_append, e1]

theorem hlUpto_cons {a b : Int} (h : a < b) : hlUpto a b = a :: hlUpto (a + 1) b := by
  unfold hlUpto
  have : (b - a).toNat = (b - (a + 1)).toNat + 1 := by omega
  rw [this, hlUptoN]

@[simp] theorem hlUpto_self (a : Int) : hlUpto a a = [] := by simp [hlUpto, hlUptoN]

theorem mem_hlUptoN {a k : Int} : ∀ {n : Nat}, k ∈ hlUptoN a n ↔ a ≤ k ∧ k < a + n
  | 0 => by simp [hlUptoN]
  | n + 1 => by
      simp only [hlUptoN, List.mem_cons, mem_hlUptoN (n := n)]; omega

theorem hlUptoN_sorted : ∀ (a : Int) (n : Nat), (hlUptoN a n).Pairwise (· < ·)
  | _, 0 => .nil
  | a, n + 1 => .cons (fun k hk => by rw [mem_hlUptoN] at hk; omega) (hlUptoN_sorted (a + 1) n)

/-- An emitted fragment allocates exactly the lines from `first` up to, but excluding, `after`. -/
def hlAllocated (first : Int) (F : HlFitchProof) (after : Int) : Prop :=
  first ≤ after ∧ hlFitchLineNumbers F = hlUpto first after

@[simp] theorem hlAllocated_empty (first : Int) : hlAllocated first [] first := by
  simp [hlAllocated, hlFitchLineNumbers]

theorem hlAllocated_nil_iff {first after : Int} : hlAllocated first [] after ↔ after = first := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [hlFitchLineNumbers, hlUpto] at h2
    cases hn : (after - first).toNat with
    | zero => omega
    | succ n => rw [hn, hlUptoN] at h2; cases h2
  · rintro rfl; exact hlAllocated_empty _

theorem hlAllocated_line (first : Int) (p : HlFormula) (r : HlFRule) :
    hlAllocated first [.line first p r] (first + 1) := by
  refine ⟨by omega, ?_⟩
  simp [hlFitchLineNumbers, hlFitchItemLineNumbers, hlUpto_cons (Int.lt_succ first)]

theorem hlAllocated_append {first middle after : Int} {F G : HlFitchProof}
    (hF : hlAllocated first F middle) (hG : hlAllocated middle G after) : hlAllocated first (F ++ G) after :=
  ⟨Int.le_trans hF.1 hG.1, by rw [hlFitchLineNumbers_append, hF.2, hG.2, hlUpto_append hF.1 hG.1]⟩

theorem hlAllocated_subproof {first after : Int} {p : HlFormula} {body : HlFitchProof}
    (h : hlAllocated (first + 1) body after) : hlAllocated first [.sub first p body] after := by
  refine ⟨by have := h.1; omega, ?_⟩
  simp [hlFitchLineNumbers, hlFitchItemLineNumbers, h.2, hlUpto_cons (show first < after by have := h.1; omega)]

theorem hlAllocated_sorted {first after : Int} {F : HlFitchProof} (h : hlAllocated first F after) :
    (hlFitchLineNumbers F).Pairwise (· < ·) := by
  rw [h.2]; exact hlUptoN_sorted _ _

theorem hlAllocated_range {first after n : Int} {F : HlFitchProof} (h : hlAllocated first F after)
    (hn : n ∈ hlFitchLineNumbers F) : first ≤ n ∧ n < after := by
  rw [h.2, hlUpto, mem_hlUptoN] at hn; have := h.1; omega

theorem hlAllocated_empty_iff {first after : Int} {F : HlFitchProof} (h : hlAllocated first F after) :
    hlFitchLineNumbers F = [] ↔ after = first := by
  rw [h.2, hlUpto]
  have := h.1
  cases hn : (after - first).toNat with
  | zero => simp [hlUptoN]; omega
  | succ n => simp [hlUptoN]; omega

theorem hlAllocated_snoc {first after : Int} {F : HlFitchProof} (p : HlFormula) (r : HlFRule)
    (h : hlAllocated first F after) : hlAllocated first (F ++ [.line after p r]) (after + 1) :=
  hlAllocated_append h (hlAllocated_line _ _ _)

theorem hlAllocated_cons_subproof {first middle after : Int} {p : HlFormula} {body rest : HlFitchProof}
    (hb : hlAllocated (first + 1) body middle) (hr : hlAllocated middle rest after) :
    hlAllocated first (.sub first p body :: rest) after :=
  hlAllocated_append (F := [_]) (hlAllocated_subproof hb) hr

theorem hlAllocated_box_and_line {first after : Int} {p q : HlFormula} {r : HlFRule} {body : HlFitchProof}
    (h : hlAllocated (first + 1) body after) :
    hlAllocated first [.sub first p body, .line after q r] (after + 1) :=
  hlAllocated_snoc (F := [_]) q r (hlAllocated_subproof h)

theorem hlAllocated_two_boxes_and_line {first middle finish : Int} {p q r : HlFormula} {j : HlFRule}
    {body1 body2 : HlFitchProof} (h1 : hlAllocated (first + 1) body1 middle)
    (h2 : hlAllocated (middle + 1) body2 finish) :
    hlAllocated first [.sub first p body1, .sub middle q body2, .line finish r j] (finish + 1) :=
  hlAllocated_cons_subproof h1 (hlAllocated_box_and_line h2)

theorem hlAllocated_reiterated_box (first : Int) (p q s : HlFormula) (r t : HlFRule) :
    hlAllocated first [.sub first p [.line (first + 1) q r], .line (first + 2) s t] (first + 3) := by
  have := hlAllocated_box_and_line (p := p) (q := s) (r := t) (hlAllocated_line (first + 1) q r)
  rwa [show first + 1 + 1 = first + 2 by omega, show first + 2 + 1 = first + 3 by omega] at this

theorem hlAllocated_closeBox {a after bodyLine : Int} {bf : HlFormula} {items : HlFitchProof}
    (h : hlAllocated (a + 1) items after) :
    hlAllocated (a + 1) (hlCloseBox a bf items bodyLine after).1 (hlCloseBox a bf items bodyLine after).2.2 := by
  unfold hlCloseBox
  split
  · rename_i c
    have e : after = a + 1 := hlAllocated_nil_iff.1 (c.1 ▸ h)
    subst e; exact hlAllocated_line _ _ _
  · exact h

theorem hlAllocated_emit_list (emit : Int → Nat → HlDerivation → HlEmitResult)
    (each : ∀ first count d, hlAllocated first (emit first count d).1 (emit first count d).2.2.1) :
    ∀ (ds : List HlDerivation) (first : Int) (count : Nat),
      hlAllocated first (hlEmitDerivationsUsing emit first count ds).1
        (hlEmitDerivationsUsing emit first count ds).2.2.1
  | [], first, _ => hlAllocated_empty first
  | d :: ds, first, count => hlAllocated_append (each first count d) (hlAllocated_emit_list emit each ds _ _)

theorem hlEmitDerivationFuel_allocated : ∀ (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation),
    hlAllocated first (hlEmitDerivationFuel fuel base env scope first count d).1
      (hlEmitDerivationFuel fuel base env scope first count d).2.2.1
  | [], _, _, _, first, _, _ => hlAllocated_empty first
  | _ :: fuel, base, env, scope, first, count, .mk phi rule => by
      have ih := hlEmitDerivationFuel_allocated fuel base
      cases rule <;> simp only [hlEmitDerivationFuel]
      all_goals first
        | exact hlAllocated_empty _
        | exact hlAllocated_line _ _ _
        | exact hlAllocated_snoc _ _ (ih _ _ _ _ _)
        | exact hlAllocated_snoc _ _ (hlAllocated_append (ih _ _ _ _ _) (ih _ _ _ _ _))
        | exact hlAllocated_box_and_line (hlAllocated_closeBox (ih _ _ _ _ _))
        | exact hlAllocated_append (ih _ _ _ _ _) (hlAllocated_box_and_line (hlAllocated_closeBox (ih _ _ _ _ _)))
        | exact hlAllocated_append (ih _ _ _ _ _)
            (hlAllocated_two_boxes_and_line (hlAllocated_closeBox (ih _ _ _ _ _)) (hlAllocated_closeBox (ih _ _ _ _ _)))
        | exact hlAllocated_snoc _ _ (hlAllocated_emit_list _ (fun f c d => ih _ _ f c d) _ _ _)

theorem hlEmitDerivation_allocated (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count : Nat) (d : HlDerivation) :
    hlAllocated first (hlEmitDerivation base env scope first count d).1
      (hlEmitDerivation base env scope first count d).2.2.1 :=
  hlEmitDerivationFuel_allocated _ _ _ _ _ _ _

theorem hlEmitDerivation_fresh_numbers (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count : Nat) (d : HlDerivation) :
    let r := hlEmitDerivation base env scope first count d
    (hlFitchLineNumbers r.1).Pairwise (· < ·) ∧ (hlFitchLineNumbers r.1).Nodup ∧
      ∀ k ∈ hlFitchLineNumbers r.1, first ≤ k ∧ k < r.2.2.1 := by
  have h := hlEmitDerivation_allocated base env scope first count d
  exact ⟨hlAllocated_sorted h, (hlAllocated_sorted h).imp Int.ne_of_lt, fun _ hk => hlAllocated_range h hk⟩

/-! ## The final emitted line -/

theorem hlEmitDerivationFuel_last (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation) :
    let r := hlEmitDerivationFuel fuel base env scope first count d
    r.1 = [] ∨ ∃ j, r.1.getLast? = some (.line r.2.1 d.formula j) ∧ r.2.2.1 = r.2.1 + 1 := by
  cases fuel with
  | nil => exact .inl rfl
  | cons u fuel =>
      obtain ⟨phi, rule⟩ := d
      cases rule <;> simp [hlEmitDerivationFuel, HlDerivation.formula]

theorem hlEmitDerivation_last (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count : Nat) (d : HlDerivation) :
    let r := hlEmitDerivation base env scope first count d
    r.1 = [] ∨ ∃ j, r.1.getLast? = some (.line r.2.1 d.formula j) ∧ r.2.2.1 = r.2.1 + 1 :=
  hlEmitDerivationFuel_last _ _ _ _ _ _ _

theorem hlEmitDerivationFuel_concludesAtTop (fuel : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation) :
    hlConcludesAtTop (hlEmitDerivationFuel fuel base env scope first count d).1 = true := by
  rcases hlEmitDerivationFuel_last fuel base env scope first count d with h | ⟨j, h, -⟩
  · simp only [hlConcludesAtTop]; rw [h]; rfl
  · simp only [hlConcludesAtTop]; rw [h]

theorem hlEmitDerivation_concludesAtTop (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula)
    (first : Int) (count : Nat) (d : HlDerivation) :
    hlConcludesAtTop (hlEmitDerivation base env scope first count d).1 = true :=
  hlEmitDerivationFuel_concludesAtTop _ _ _ _ _ _ _

end LF
