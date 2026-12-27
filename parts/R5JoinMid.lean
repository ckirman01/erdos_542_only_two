import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import parts.R5T4bAssembly

/-!
# R5JoinMid (task t99): the middle range of `claim`, 17640001 ≤ n ≤ 2^96, no premise
Imports R5T4bAssembly; `claim_mid` has the text of `R5JoinMid.claim_mid` of parts/R5Final.lean section 5 (premise `t4b_claim_range_17640001` now imported).
-/

/-- 17640001 ≤ n ≤ 2^96. -/
theorem claim_mid : ∀ (n : ℕ) (A : Finset ℕ), 17640001 ≤ n → n ≤ 2 ^ 96 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  t4b_claim_range_17640001
