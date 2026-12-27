import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5Sums4b
import parts.R5Log4b
import parts.R5PrimeWin
import parts.R5SmallJoin
import parts.R5T4bClose
import parts.R5Row4bA

/-!
# R5T4bAssembly (task t99): `claim` for 17,640,001 <= n <= 2^96 with NO premise except the range of n

Text of parts/t4close/T4bAssembly.lean l.1096-1196 (`t4b_claim_range`, `t4b_claim_range_17640001`); the 27 premises of the old theorem are discharged
by the root theorems of the block modules:
  hS  = `sums_tail`            (R5Sums4b)         hL  = `log_sum_two`    (R5Log4b)
  hSmall = `small_join_all`     (R5SmallJoin: 82 hyb blocks, 4 window scans, `hrow4b`)
  hw  = `sum_inv_primes_window` (R5PrimeWin)
  hc5 .. hc20 = `cov4b_d5 .. cov4b_d20` (the 23 rows of R5Row4bA..F; R5Row4bA imports the chain B..F)
and `t4b_close_small` of R5T4bClose.  Root theorems: `t4b_claim_range_17640001` (the statement of the old one without its premises) and
`t4b_claim_range` (2^24 <= n <= 2^96).
-/

open Finset in
/-- `claim` for `2^24 ≤ n ≤ 2^96`. -/
theorem t4b_claim_range
    (n : ℕ) (A : Finset ℕ) (hn : 2 ^ 24 ≤ n) (hN : n ≤ 2 ^ 96)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (hsum : 1 < ∑ a ∈ A, (1 : ℚ) / a) : A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  by_cases h1A : 1 ∈ A
  · have hsub : A ⊆ {1} := by
      intro b hb
      by_contra hne
      have hb1 : b ≠ 1 := fun h => hne (by simp [h])
      have := hA2 1 h1A b hb (Ne.symm hb1)
      have hbn := (hA1 b hb).2
      rw [Nat.lcm_one_left] at this
      omega
    have hA : A = {1} := Finset.Subset.antisymm hsub (by simpa using h1A)
    subst hA
    norm_num at hsum
  · exfalso
    have := t4b_close_small sums_tail log_sum_two small_join_all sum_inv_primes_window
      cov4b_d5 cov4b_d7 cov4b_d3 cov4b_d2 cov4b_d21 cov4b_d35 cov4b_d15 cov4b_d105 cov4b_d14 cov4b_d12 cov4b_d10 cov4b_d6 cov4b_d4 cov4b_d30 cov4b_d28 cov4b_d420 cov4b_d210 cov4b_d140 cov4b_d84 cov4b_d70 cov4b_d60 cov4b_d42 cov4b_d20 n hn hN A hA1 hA2 h1A
    linarith

/-- `claim` for `17640001 ≤ n ≤ 2^96`: no hypothesis beyond the range of `n` (and the data of `A`). -/
theorem t4b_claim_range_17640001 : ∀ (n : ℕ) (A : Finset ℕ), 17640001 ≤ n → n ≤ 2 ^ 96 →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
    1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn hN hA1 hA2 hsum
  exact t4b_claim_range n A (by omega) hN hA1 hA2 hsum
