module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import parts.R5ClaimDefs
public import parts.R5Small
public import parts.R5Range1
public import parts.R5Range2
public import parts.R5Range3
public import parts.R5Range4
public import parts.R5Range5
public import parts.R5Row1Full

@[expose] public section

/-!
# R5Claim90k
-/

theorem claim_to_90000 :
    ∀ (n : ℕ) (A : Finset ℕ), n ≤ 90000 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn h1 h2 hs
  have hA : ValidSet n A := ⟨h1, h2⟩
  by_cases c0 : n ≤ 6017
  · exact small_valid n A c0 hA hs
  have hle : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
    by_cases c1 : n ≤ 7529
    · exact range_ext n A (by omega) c1 hA
    by_cases c2 : n ≤ 15106
    · exact range_ext2 n A (by omega) c2 hA
    by_cases c3 : n ≤ 19953
    · exact range_ext3 n A (by omega) c3 hA
    by_cases c4 : n ≤ 31401
    · exact range_ext4 n A (by omega) c4 hA
    by_cases c5 : n ≤ 50000
    · exact range_ext5 n A (by omega) c5 hA
    exact row1_full n A (by omega) hn h1 h2
  exact absurd hs (not_lt.2 hle)
