import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5Sums4b
import parts.R5Log4b
import parts.R5WayTwo
import parts.R5T4bClose
import parts.R5SmallJoin
import parts.R5Row4bA
import parts.R5Mertens
import parts.R5WinFrame
import parts.R5WinSteps
import parts.R5WinMid
import parts.R5WinAbel
import parts.R5WinAbel3
import parts.R5WinAbel4
import parts.R5WinLow
import parts.R5WinLow3
import parts.R5WinStart
import parts.R5L3Final
import parts.R5W2Close2

/-!
# R5W2Tail (task t100): `claim` for every n > 2^96, no hypothesis

Text of the glue `TFGlue` + `claim_tail_free` of parts/tailfree/TailFree.lean (l.18310-18339).  Every premise of `W2Close2.big_le_one` is the root theorem of a tree module:
  hS = sums_tail (R5Sums4b)    hL = log_sum_two (R5Log4b)    hSmall = small_join_all (R5SmallJoin)
  hcov = t4b_rows_all of R5T4bClose applied to cov4b_d* (R5Row4bA, the 23 rows)
  hM = w20_mid_hD_d0 (R5WinMid)   hA = w20abel_hD, w20abel_hD0 (R5WinAbel)   h3 = abel3all_hD, abel3all_hD0 (R5WinAbel3)   h4 = w20l4_hD, w20l4_hD0 (R5WinAbel4)
  hL1 = w20low_hD2 (R5WinLow)   hL3 = w20low3_hD2 (R5WinLow3)   hbr = LibBridge.hbr (R5Mertens)   hSU = StartSharp.start_sharp_U (R5WinStart)
  hT = l3_tail_for_close (R5L3Final).
-/

namespace R5W2Tail

theorem hM : W2Close2.PMid := w20_mid_hD_d0
theorem hA : W2Close2.PAbel := ⟨w20abel_hD, w20abel_hD0⟩
theorem h3 : W2Close2.PAbel3 := ⟨abel3all_hD, abel3all_hD0⟩
theorem h4 : W2Close2.PAbel4 := ⟨w20l4_hD, w20l4_hD0⟩
theorem hL1 : W2Close2.PLow := fun _ _ ht h1 h2 => w20low_hD2 ht h1 h2
theorem hL3 : W2Close2.PLow3 := fun _ _ ht h1 h2 => w20low3_hD2 ht h1 h2
theorem hbr : W2Close2.PHbr := LibBridge.hbr
theorem hSU : W2Close2.PStartU :=
  fun n P A h1 hP7 hn => StartSharp.start_sharp_U n P A h1 hP7 hn
theorem hT : W2Close2.HTailOpen := by unfold W2Close2.HTailOpen; exact l3_tail_for_close

theorem hcov : ∀ d : ℕ, d ∣ 420 → d ≠ 1 → ∀ t : ℕ, 6 ≤ t → 1 ≤ rcF 6 420 W4b d t :=
  fun d hd hd1 t ht => R5T4bClose.t4b_rows_all cov4b_d5 cov4b_d7 cov4b_d3 cov4b_d2 cov4b_d21 cov4b_d35
    cov4b_d15 cov4b_d105 cov4b_d14 cov4b_d12 cov4b_d10 cov4b_d6 cov4b_d4 cov4b_d30 cov4b_d28 cov4b_d420
    cov4b_d210 cov4b_d140 cov4b_d84 cov4b_d70 cov4b_d60 cov4b_d42 cov4b_d20 d hd hd1 t ht

end R5W2Tail

/-- THE BODY OF `claim` FOR EVERY `n > 2^96`, no hypothesis. -/
theorem claim_tail_free :
    ∀ (n : ℕ) (A : Finset ℕ), 2 ^ 96 < n → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A hn hA1 hA2 hs
  exfalso
  have := W2Close2.big_le_one sums_tail log_sum_two small_join_all R5W2Tail.hcov R5W2Tail.hM
    R5W2Tail.hA R5W2Tail.h3 R5W2Tail.h4 R5W2Tail.hL1 R5W2Tail.hL3 R5W2Tail.hbr R5W2Tail.hSU
    R5W2Tail.hT n hn.le A hA1 hA2
  linarith
