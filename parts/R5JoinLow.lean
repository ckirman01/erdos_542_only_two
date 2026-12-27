import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5Claim1M
import parts.R5Row3Full

/-!
# R5JoinLow (task t103, P4 part 1b): `claim_low`, every n ≤ 17640000.

Text of section 5 of parts/R5Final.lean (= the low range of the old ClaimTo17640000).
n ≤ 10^6: `claim_to_1000000` (R5Claim1M); 10^6 < n ≤ 17640000: `row3_full_le` (R5Row3Full) gives sum ≤ 1, so 1 < sum is absurd.
No hypothesis beyond the statement; export: root `claim_low`.
-/

theorem claim_low :
    ∀ (n : ℕ) (A : Finset ℕ), n ≤ 17640000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn h1 h2 hs
  by_cases c : n ≤ 1000000
  · exact claim_to_1000000 n A c h1 h2 hs
  · exact absurd hs (not_lt.2 (row3_full_le n (by omega) hn A h1 h2))
