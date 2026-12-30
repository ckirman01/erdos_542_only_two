module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import parts.R5ChainStep
public import parts.R5Row2Cost
public import parts.R5T2CovD1
public import parts.R5T2DivScan
public import parts.R5Row1All

@[expose] public section

/-!
# R5Row2Full
-/

namespace R5Row2Full

theorem W2_nonneg (g t : ℕ) : 0 ≤ W2 g t := by
  unfold W2; positivity

theorem row2_dvd420 : ∀ d ∈ List.range 421, d ∣ 420 →
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 20 ∨ d = 21 ∨ d = 28 ∨ d = 30 ∨ d = 35 ∨ d = 42 ∨ d = 60 ∨ d = 70 ∨ d = 84 ∨ d = 105 ∨ d = 140 ∨ d = 210 ∨ d = 420 := by decide +kernel

/-- both conclusions at once -/
theorem row2_both :
    ∀ (n : ℕ) (A : Finset ℕ), 90001 ≤ n → n ≤ 1000000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) → (1 ∉ A → ∑ a ∈ A, (1 : ℚ) / a < 1) ∧ ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  intro n A hn hn' hA1 hA2
  have hF1 : ∀ d t, d ∣ 420 → 6 ≤ t → t ≤ 19933 → (d = 1 → t < 6 * 1000) → 1 ≤ rcF 6 420 W2 d t := by
    intro d t hd h1 h2 h3
    have hle : d ≤ 420 := Nat.le_of_dvd (by norm_num) hd
    rcases row2_dvd420 d (List.mem_range.2 (by omega)) hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cov2_d1_F1 t h1 h2 (h3 rfl)
    · exact cov2_d2 t h1 h2
    · exact cov2_d3 t h1 h2
    · exact cov2_d4 t h1 h2
    · exact cov2_d5 t h1 h2
    · exact cov2_d6 t h1 h2
    · exact cov2_d7 t h1 h2
    · exact cov2_d10 t h1 h2
    · exact cov2_d12 t h1 h2
    · exact cov2_d14 t h1 h2
    · exact cov2_d15 t h1 h2
    · exact cov2_d20 t h1 h2
    · exact cov2_d21 t h1 h2
    · exact cov2_d28 t h1 h2
    · exact cov2_d30 t h1 h2
    · exact cov2_d35 t h1 h2
    · exact cov2_d42 t h1 h2
    · exact cov2_d60 t h1 h2
    · exact cov2_d70 t h1 h2
    · exact cov2_d84 t h1 h2
    · exact cov2_d105 t h1 h2
    · exact cov2_d140 t h1 h2
    · exact cov2_d210 t h1 h2
    · exact cov2_d420 t h1 h2
  refine (rc_chain_step_tM' 6 420 n 300 1000 19933 (by norm_num) W2 W2_nonneg (99995 / 100000) (99 / 100)
    (by norm_num) (by omega) (row2_cost_all n hn) hF1 cov2_d1_Fbeta (by norm_num) ?_).2
    (by omega) A hA1 hA2
  intro B hB1 hB2 h1 hs
  exact row1_all n (by omega) B hB1 hB2 h1 hs

end R5Row2Full

/-- `n` from 90001 to 1000000: every valid set has sum `≤ 1`. -/
theorem row2_full :
    ∀ (n : ℕ) (A : Finset ℕ), 90001 ≤ n → n ≤ 1000000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) → ∑ a ∈ A, (1 : ℚ) / a ≤ 1 :=
  fun n A hn hn' hA1 hA2 => (R5Row2Full.row2_both n A hn hn' hA1 hA2).2

/-- ... and sum `< 1` if `1 ∉ A`. -/
theorem row2_full_lt :
    ∀ (n : ℕ) (A : Finset ℕ), 90001 ≤ n → n ≤ 1000000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) → 1 ∉ A → ∑ a ∈ A, (1 : ℚ) / a < 1 :=
  fun n A hn hn' hA1 hA2 => (R5Row2Full.row2_both n A hn hn' hA1 hA2).1
