import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5Claim90k
import parts.R5Row2Full

/-!
# R5Claim1M (task t102, package P2 part 3), module `parts.r5p2b.R5Claim1M`

`claim` for every n <= 1000000 (old parts/ClaimTo1000000.lean).  The two named premises of the old text are the imported
theorems `claim_to_90000` (R5Claim90k, n <= 90000) and `row2_full` (R5Row2Full, 90001 <= n <= 1000000).
-/

theorem claim_to_1000000 :
    ∀ (n : ℕ) (A : Finset ℕ), n ≤ 1000000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn h1 h2 hs
  by_cases c : n ≤ 90000
  · exact claim_to_90000 n A c h1 h2 hs
  exact absurd hs (not_lt.2 (row2_full n A (by omega) hn h1 h2))
