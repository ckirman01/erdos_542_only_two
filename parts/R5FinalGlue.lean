import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import parts.R5ClaimDefs
import parts.R5JoinLow
import parts.R5JoinMid
import parts.R5JoinTail

/-!
# R5FinalGlue (task t100): the three ranges joined into the statement of `claim`, no hypothesis
`claim_final` has exactly the statement of `claim` in public/Challenge.lean:
  n <= 17640000 (`claim_low`, R5JoinLow)  |  17640001 <= n <= 2^96 (`claim_mid`, R5JoinMid)  |  2^96 < n (`claim_tail`, R5JoinTail),
joined by `claimAt_split 17640000 (2 ^ 96)` and `claim_of_claimAt` of R5ClaimDefs.
R5Final must `import parts.r5p4b.R5FinalGlue` (and the Mathlib lines of Challenge.lean) and state `theorem claim : <text of claim> := claim_final`.
-/

theorem claim_final : ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  claim_of_claimAt (claimAt_split 17640000 (2 ^ 96) claim_low claim_mid claim_tail)
