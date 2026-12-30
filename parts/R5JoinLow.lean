module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import parts.R5Claim1M
public import parts.R5Row3Full

@[expose] public section

/-!
# R5JoinLow
-/

theorem claim_low :
    ∀ (n : ℕ) (A : Finset ℕ), n ≤ 17640000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn h1 h2 hs
  by_cases c : n ≤ 1000000
  · exact claim_to_1000000 n A c h1 h2 hs
  · exact absurd hs (not_lt.2 (row3_full_le n (by omega) hn A h1 h2))
