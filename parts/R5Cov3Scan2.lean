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
import parts.R5Rc
import parts.R5ScanFrame
import parts.R5T3Frame

/-!
# R5Cov3Scan2 (task t82, package P3 part 2), module `parts.r5p3b.R5Cov3Scan2`   imports R5Rc, R5ScanFrame, R5T3Frame (+ Mathlib)

Table 3, d = 2, scan part: `cov3_scan_d2 : ∀ t, 6 ≤ t → t ≤ 19999 → 1 ≤ rcF 6 420 W3 2 t` (root, statement text of the old `cov3_scan_d2`, parts/covt3p/Scan3D2.lean).
Only the blocks and the closing chain of the old file; the data, `Wq`, `Cov`, `cov_start`, `cov_step`, `cov_final` are `R5T3.*` (R5T3Frame), the scan is `R5SF.scan`
(K = 100000, S = 10^12 as literal arguments) of R5ScanFrame.  Block values (V) are those of the old file (same arithmetic, units 10^-17).
Wall time / peak RSS: 66.2 s wall, 3.30 GB peak RSS
-/

open R5T3

theorem blk2_0 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 6 0 = some 101828641057517193 := by decide +kernel
theorem blk2_1 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 1506 101828641057517193 = some 103056064125379861 := by decide +kernel
theorem blk2_2 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 3006 103056064125379861 = some 102728090275962754 := by decide +kernel
theorem blk2_3 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 4506 102728090275962754 = some 102370070091039533 := by decide +kernel
theorem blk2_4 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 6006 102370070091039533 = some 102312429939533621 := by decide +kernel
theorem blk2_5 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 7506 102312429939533621 = some 102245568404394788 := by decide +kernel
theorem blk2_6 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 9006 102245568404394788 = some 102313659427804627 := by decide +kernel
theorem blk2_7 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 10506 102313659427804627 = some 102469915683382461 := by decide +kernel
theorem blk2_8 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 12006 102469915683382461 = some 102354701228406005 := by decide +kernel
theorem blk2_9 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 13506 102354701228406005 = some 102328666291788750 := by decide +kernel
theorem blk2_10 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 15006 102328666291788750 = some 102259925575621701 := by decide +kernel
theorem blk2_11 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 16506 102259925575621701 = some 102358666751095514 := by decide +kernel
theorem blk2_12 : R5SF.scan 1000000000000 Wq ends lo1 2 1500 18006 102358666751095514 = some 102494472543083938 := by decide +kernel
theorem blk2_13 : R5SF.scan 1000000000000 Wq ends lo1 2 494 19506 102494472543083938 = some 102315018661341904 := by decide +kernel

theorem cov3_scan_d2 : ∀ t, 6 ≤ t → t ≤ 19999 → 1 ≤ rcF 6 420 W3 2 t := by
  have c0 : Cov 2 5 0 := cov_start 2
  have c1 : Cov 2 1505 101828641057517193 := cov_step 2 _ _ 1500 _ c0 blk2_0
  have c2 : Cov 2 3005 103056064125379861 := cov_step 2 _ _ 1500 _ c1 blk2_1
  have c3 : Cov 2 4505 102728090275962754 := cov_step 2 _ _ 1500 _ c2 blk2_2
  have c4 : Cov 2 6005 102370070091039533 := cov_step 2 _ _ 1500 _ c3 blk2_3
  have c5 : Cov 2 7505 102312429939533621 := cov_step 2 _ _ 1500 _ c4 blk2_4
  have c6 : Cov 2 9005 102245568404394788 := cov_step 2 _ _ 1500 _ c5 blk2_5
  have c7 : Cov 2 10505 102313659427804627 := cov_step 2 _ _ 1500 _ c6 blk2_6
  have c8 : Cov 2 12005 102469915683382461 := cov_step 2 _ _ 1500 _ c7 blk2_7
  have c9 : Cov 2 13505 102354701228406005 := cov_step 2 _ _ 1500 _ c8 blk2_8
  have c10 : Cov 2 15005 102328666291788750 := cov_step 2 _ _ 1500 _ c9 blk2_9
  have c11 : Cov 2 16505 102259925575621701 := cov_step 2 _ _ 1500 _ c10 blk2_10
  have c12 : Cov 2 18005 102358666751095514 := cov_step 2 _ _ 1500 _ c11 blk2_11
  have c13 : Cov 2 19505 102494472543083938 := cov_step 2 _ _ 1500 _ c12 blk2_12
  have c14 : Cov 2 19999 102315018661341904 := cov_step 2 _ _ 494 _ c13 blk2_13
  exact cov_final 2 _ _ 19999 (by decide) (by decide) (by norm_num) c14
