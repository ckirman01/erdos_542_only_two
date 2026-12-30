module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import parts.R5ClaimDefs
public import parts.R5JoinLow
public import parts.R5JoinMid
public import parts.R5JoinTail

@[expose] public section

/-!
# R5FinalGlue
-/

theorem claim_final : ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  claim_of_claimAt (claimAt_split 17640000 (2 ^ 96) claim_low claim_mid claim_tail)
