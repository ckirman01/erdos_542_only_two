import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import parts.R5ChainStep
import parts.R5Row2Cost
import parts.R5T2CovD1
import parts.R5T2DivScan
import parts.R5Row1All

/-!
# R5Row2Full (task t102, package P2 part 3), module `parts.r5p2b.R5Row2Full`

Text of the old parts/Row2Full.lean (old t58): every `n` with `90001 ≤ n ≤ 1000000`.
  row2_full    : every valid `A` has `∑ 1/a ≤ 1`.
  row2_full_lt : every valid `A` with `1 ∉ A` has `∑ 1/a < 1`.
The 26 premises of the old text are the imported theorems (root names, same statements):
  row2_cost_all (R5Row2Cost), cov2_d1_F1 cov2_d1_Fbeta (R5T2CovD1), cov2_d2 .. cov2_d420 (R5T2DivScan),
  row1_all (R5Row1All; chain step `rc_chain_step_tM'` of R5ChainStep, q = 6, P = 420, T1 = 300, T2 = 1000, M = 19933,
  C = 99995/100000, β = 99/100).  Table 2 (`W2`) is the data of R5T2Frame.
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
