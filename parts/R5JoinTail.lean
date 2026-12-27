import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import parts.R5W2Tail

/-!
# R5JoinTail (task t100): the tail range of `claim`, n > 2^96, no premise
Imports R5W2Tail; `claim_tail` has the text of `R5JoinTail.claim_tail` of parts/R5Final.lean section 5 (premise `claim_tail_free` now imported).
-/

/-- n > 2^96. -/
theorem claim_tail : ∀ (n : ℕ) (A : Finset ℕ), 2 ^ 96 < n → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  claim_tail_free
