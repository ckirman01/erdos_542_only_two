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
# R5Cov3Scan7 (task t82, package P3 part 2), module `parts.r5p3b.R5Cov3Scan7`   imports R5Rc, R5ScanFrame, R5T3Frame (+ Mathlib)

Table 3, d = 7, scan part: `cov3_d7 : ∀ t, 6 ≤ t → t ≤ 9999 → 1 ≤ rcF 6 420 W3 7 t` (root, statement text of the old `cov3_d7`, parts/covt3p/Cov3d7Scan.lean).
Only the blocks and the closing chain of the old file; the data, `Wq`, `Cov`, `cov_start`, `cov_step`, `cov_final` are `R5T3.*` (R5T3Frame), the scan is `R5SF.scan`
(K = 100000, S = 10^12 as literal arguments) of R5ScanFrame.  Block values (V) are those of the old file (same arithmetic, units 10^-17).
Wall time / peak RSS: 35.9 s wall, 3.12 GB peak RSS
-/

open R5T3

theorem blk7_0 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 6 0 = some 103963430731403748 := by decide +kernel
theorem blk7_1 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 1506 103963430731403748 = some 104263130566158023 := by decide +kernel
theorem blk7_2 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 3006 104263130566158023 = some 104390669639643299 := by decide +kernel
theorem blk7_3 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 4506 104390669639643299 = some 104546647222962943 := by decide +kernel
theorem blk7_4 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 6006 104546647222962943 = some 104489145346956103 := by decide +kernel
theorem blk7_5 : R5SF.scan 1000000000000 Wq ends lo1 7 1500 7506 104489145346956103 = some 104520187530262659 := by decide +kernel
theorem blk7_6 : R5SF.scan 1000000000000 Wq ends lo1 7 994 9006 104520187530262659 = some 104580495636243018 := by decide +kernel

theorem cov3_d7 : ∀ t, 6 ≤ t → t ≤ 9999 → 1 ≤ rcF 6 420 W3 7 t := by
  have c0 : Cov 7 5 0 := cov_start 7
  have c1 : Cov 7 1505 103963430731403748 := cov_step 7 _ _ 1500 _ c0 blk7_0
  have c2 : Cov 7 3005 104263130566158023 := cov_step 7 _ _ 1500 _ c1 blk7_1
  have c3 : Cov 7 4505 104390669639643299 := cov_step 7 _ _ 1500 _ c2 blk7_2
  have c4 : Cov 7 6005 104546647222962943 := cov_step 7 _ _ 1500 _ c3 blk7_3
  have c5 : Cov 7 7505 104489145346956103 := cov_step 7 _ _ 1500 _ c4 blk7_4
  have c6 : Cov 7 9005 104520187530262659 := cov_step 7 _ _ 1500 _ c5 blk7_5
  have c7 : Cov 7 9999 104580495636243018 := cov_step 7 _ _ 994 _ c6 blk7_6
  exact cov_final 7 _ _ 9999 (by decide) (by decide) (by norm_num) c7
