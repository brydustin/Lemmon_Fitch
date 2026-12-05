import Examples.ProofSqrt2

/-!
# √2 is irrational, from a Lemmon proof

`ProofSqrt2` is the certificate `proof-export` writes for
`proof-export/examples/sqrt2.pipe`, a Lemmon proof that lemmon-checker accepts.
Its theorem `sound` says that the conclusion holds in every standard
interpretation in which the five premises hold. Here the interpretation is the
natural numbers, where `Sxy` is y = x², `Dxy` is y = 2x, `Lxy` is x < y, and
`Zx` is x = 0. The premises are proved true there, so the conclusion holds:
no `m` and `x ≠ 0` satisfy m² = 2x².
-/

namespace LF.Checked.ProofSqrt2
open LF

/-- The natural numbers, with the relations of the proof. -/
def natModel : HlInterp Nat where
  domain := fun _ => True
  const := fun _ => 0
  pred
    | "S", [x, y] => y = x * x
    | "D", [x, y] => y = 2 * x
    | "L", [x, y] => x < y
    | "Z", [x] => x = 0
    | "=", [x, y] => x = y
    | _, _ => False

theorem natModel_standard : hlStandardInterpretation natModel :=
  ⟨⟨0, trivial⟩, fun _ => trivial, fun _ _ => Iff.rfl⟩

/-- Premise 1: if m² is even, m is even. -/
theorem even_of_square_even (m n : Nat) (h : m * m = 2 * n) : ∃ k, m = 2 * k := by
  have h2 : m * m % 2 = 0 := by rw [h]; exact Nat.mul_mod_right 2 n
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exact ⟨m / 2, by omega⟩
  · rw [Nat.mul_mod, h1] at h2; exact absurd h2 (by decide)

/-- Premise 2: if m = 2k, then m² = 2(2k²). -/
theorem square_of_double (m k : Nat) (h : m = 2 * k) :
    ∃ u n, (u = k * k ∧ n = 2 * u) ∧ m * m = 2 * n :=
  ⟨k * k, 2 * (k * k), ⟨rfl, rfl⟩, by rw [h, Nat.mul_mul_mul_comm, Nat.mul_assoc]⟩

/-- Premise 3: halving is unique. -/
theorem half_unique (x y : Nat) (h : 2 * x = 2 * y) : x = y := by omega

/-- Premise 4: half of a nonzero number is smaller, and nonzero. -/
theorem half_smaller (x : Nat) (h : ¬ 2 * x = 0) : x < 2 * x ∧ ¬ x = 0 := by omega

/-- Premise 5: infinite descent, for the solutions of m² = 2x² with x ≠ 0. -/
theorem descent
    (h : ∀ x m, m * m = 2 * (x * x) → ¬ x = 0 →
      ∃ y, ((∃ m u n, (u = m * m ∧ n = y * y) ∧ u = 2 * n) ∧ ¬ y = 0) ∧ y < x) :
    ∀ x m, m * m = 2 * (x * x) → x = 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro m hm
    apply Classical.byContradiction
    intro hx
    obtain ⟨y, ⟨⟨m', _, _, ⟨rfl, rfl⟩, hy⟩, hy0⟩, hlt⟩ := h x m hm hx
    exact hy0 (ih y hlt m' hy)

/-- The five premises hold in the natural numbers. -/
theorem premises_hold (asg : HlName → Nat) :
    ∀ p ∈ hlOpenPremises source, hlSatisfies natModel asg p := by
  rw [open_premises]
  simp [hlSatisfies, hlDenoteTerm, hupd, natModel]
  exact ⟨even_of_square_even, square_of_double, half_unique,
    half_smaller, descent⟩

/-- √2 is irrational: no `m` and `x ≠ 0` satisfy m² = 2x². -/
theorem sqrt_two_irrational : ¬ ∃ x m : Nat, x ≠ 0 ∧ m * m = 2 * (x * x) := by
  have h := sound natModel natModel_standard (fun _ => 0) (premises_hold _)
  simp [hlSatisfies, hlDenoteTerm, hupd, natModel] at h
  exact fun ⟨x, m, hx, hm⟩ => hx (h x m hm)

end LF.Checked.ProofSqrt2
