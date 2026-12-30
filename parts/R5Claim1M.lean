module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import parts.R5Claim90k
public import parts.R5Row2Full

@[expose] public section

/-!
# R5Claim1M
-/

theorem claim_to_1000000 :
    ∀ (n : ℕ) (A : Finset ℕ), n ≤ 1000000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn h1 h2 hs
  by_cases c : n ≤ 90000
  · exact claim_to_90000 n A c h1 h2 hs
  exact absurd hs (not_lt.2 (row2_full n A (by omega) hn h1 h2))
