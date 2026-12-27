import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import parts.R5T1Frame
import parts.R5T1Sharp

/- R5T1Cov1Rest (pilot t77, package P1), module parts.r5.R5T1Cov1Rest.  Text of the old file parts/RelaxedCov1Rest.lean; declarations shared with other old files moved to the frame modules (imported); helpers live in `namespace R5T1Cov1Rest`, the exports stand at root after `end R5T1Cov1Rest` with the old statement text (proof: the namespaced theorem).  -/

namespace R5T1Cov1Rest
/-!
# cov_1c: `979/1000 ≤ rcF 6 420 Wq 1 t` for `40001 ≤ t ≤ 49090` (t91)

Closes the last hole of premise `hF3b` of `row1_a'` (together with `cov_1b` of parts/RelaxedCovSmall.lean).
Self-contained (no imports between parts/): lines from `tableRanges` to `rcF_eq_Fn` are verbatim copies of
parts/RelaxedCovSmall.lean (table, `rcF`, `Wq`, packed `BIG`/`IDX`, `Wp`, `Fn`, `Fn_succ`, `stepV2`, `scan`,
`scan_sound`, `rcF_eq_Fn`); only the table of tail data and the old scan blocks are dropped.

START STATE: instead of repeating the 39995 old steps, the start value is evaluated directly:
`v0Sum d t = ∑_{j<t/6} ⌊W(gcd((j+1)d,420))(t/(j+1)) * 10^12 / (j+1)⌋` (`v0_le`: `v0Sum ≤ 10^17 * Fn Wp d t`, since
each floor is below the exact term).  For `d = 1, t = 40000` this is `99673932829040944` (`v0_val`, `decide +kernel`).
Then 7 blocks of `scan` (6 of 1500 steps, the last of 90) from `N = 40001` to `49090` with the bound
`97900000000000000 = 0.979 * 10^17` (kernel checks only, no native evaluation, no option changes).
The least scan value is about 0.9964 * 10^17 (exact minimum of F_1 on the range: 0.99567 at t = 44856).

CHECK TIME: whole file alone (lean_check.sh), exit=0, 31-47 s wall on a loaded host; the only warnings are deprecation hints of `if_pos`/`if_neg` in the verbatim copied lemmas.  Constants used by cov_1c (checked in a scratch copy): propext, Classical.choice, Quot.sound only.
-/








/-! ## Glue: the table as a `ℚ`-valued weight, the scan hypotheses, the conclusions -/




/-! ## The concrete table, packed

`BIG` holds the rows `W g 0 .. W g 63` (20-bit digits, 1280 bits per row, row `r + 1` for the `r`-th divisor);
`IDX` maps `g` to its row (5 bits at position `5 g`; 0 = the empty row 0).  Generated from `tableRanges`;
`Wp_eq` checks `Wp g s = W g s` for all 24 divisors.  Only `Nat.shiftRight`/`Nat.land` are used, which the
kernel evaluates with GMP. -/




/-! ## STEP 3: the jump scan (generic soundness)

`Fn W d t` is `rcF 6 420 Wq d t` for the numerator table `W g s` (over 100000), as a sum over
`j < t / 6`.  `F(t+1) - F(t)` is a sum over the step ends `h ∈ [6, 60]` with `h ∣ t + 1`
(`Fn_succ`).  The scan keeps `V ≤ 10^17 * F(t)` in ℕ: positive jumps rounded down, negative jumps
rounded up, truncated subtraction (sound since `F ≥ 0`). -/






/-! the Nat side -/
































/-! ## The start state, evaluated from the definition -/

/-- lower approximation of `10^17 * Fn W d t`, in `ℕ`. -/
noncomputable def v0Sum (d t : ℕ) : ℕ :=
  sumR (fun j => Wp (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) * 1000000000000 / (j + 1)) (t / 6)

theorem v0_le (d t : ℕ) : (v0Sum d t : ℚ) ≤ 100000000000000000 * Fn Wp d t := by
  unfold v0Sum Fn
  rw [sumR_cast, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < j + 1 := by omega
  have h := floor_le (Wp (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) * 1000000000000) (j + 1) hm
  push_cast at h ⊢
  have hq : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  have e : (100000000000000000 : ℚ) * ((Wp (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (100000 * ((j : ℚ) + 1))) =
      (Wp (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) * 1000000000000 / ((j : ℚ) + 1) := by
    field_simp
    ring
  rw [e]
  exact h

theorem v0_val : v0Sum 1 40000 = 99673932829040944 := by decide +kernel

theorem blk_0 : scan Wp (fun _ => 97900000000000000) 1 1500 40001 99673932829040944 = some 99790352939099484 := by decide +kernel
theorem blk_1 : scan Wp (fun _ => 97900000000000000) 1 1500 41501 99790352939099484 = some 99637442899252524 := by decide +kernel
theorem blk_2 : scan Wp (fun _ => 97900000000000000) 1 1500 43001 99637442899252524 = some 99671330749733731 := by decide +kernel
theorem blk_3 : scan Wp (fun _ => 97900000000000000) 1 1500 44501 99671330749733731 = some 99683383684264572 := by decide +kernel
theorem blk_4 : scan Wp (fun _ => 97900000000000000) 1 1500 46001 99683383684264572 = some 99693369608844917 := by decide +kernel
theorem blk_5 : scan Wp (fun _ => 97900000000000000) 1 1500 47501 99693369608844917 = some 99696932545754372 := by decide +kernel
theorem blk_6 : scan Wp (fun _ => 97900000000000000) 1 90 49001 99696932545754372 = some 99694122671397733 := by decide +kernel

theorem cov_1c : ∀ t : ℕ, 40001 ≤ t → t ≤ 49090 → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t := by
  have h0 : ((99673932829040944 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 1 40000 := by
    rw [← v0_val]; exact v0_le 1 40000
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 40000 99673932829040944 99790352939099484 blk_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 41500 99790352939099484 99637442899252524 blk_1 v0
  obtain ⟨v2, c2⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 43000 99637442899252524 99671330749733731 blk_2 v1
  obtain ⟨v3, c3⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 44500 99671330749733731 99683383684264572 blk_3 v2
  obtain ⟨v4, c4⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 46000 99683383684264572 99693369608844917 blk_4 v3
  obtain ⟨v5, c5⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 1500 47500 99693369608844917 99696932545754372 blk_5 v4
  obtain ⟨v6, c6⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 97900000000000000) 1 90 49000 99696932545754372 99694122671397733 blk_6 v5
  have hall : ∀ t, 40001 ≤ t → t ≤ 49090 → (97900000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 1 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 41500
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 43000
    · exact_mod_cast c1 t (by omega) (by omega)
    by_cases e2 : t ≤ 44500
    · exact_mod_cast c2 t (by omega) (by omega)
    by_cases e3 : t ≤ 46000
    · exact_mod_cast c3 t (by omega) (by omega)
    by_cases e4 : t ≤ 47500
    · exact_mod_cast c4 t (by omega) (by omega)
    by_cases e5 : t ≤ 49000
    · exact_mod_cast c5 t (by omega) (by omega)
    exact_mod_cast c6 t (by omega) (by omega)
  intro t h1 h2
  have hh := hall t h1 h2
  rw [rcF_eq_Fn]
  linarith
end R5T1Cov1Rest

theorem cov_1c : ∀ t : ℕ, 40001 ≤ t → t ≤ 49090 → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t := R5T1Cov1Rest.cov_1c

