import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5ClaimDefs
import parts.R5Small
import parts.R5Range1
import parts.R5Range2
import parts.R5Range3
import parts.R5Range4
import parts.R5Range5
import parts.R5Row1Full

/-!
# R5Claim90k (pilot t77, package P1), module `parts.r5.R5Claim90k`

`claim` for every n <= 90000: the text of parts/ClaimTo90000.lean, with its 7 named premises (small_valid, range_ext .. range_ext5, row1_full)
discharged by the imported modules (same statements, root names); `ValidSet` comes from parts.R5ClaimDefs.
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
