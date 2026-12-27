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
# R5Cov3Scan5 (task t82, package P3 part 2), module `parts.r5p3b.R5Cov3Scan5`   imports R5Rc, R5ScanFrame, R5T3Frame (+ Mathlib)

Table 3, d = 5, scan part: `cov3_scan_d5 : ∀ t, 6 ≤ t → t ≤ 9999 → 1 ≤ rcF 6 420 W3 5 t` (root, statement text of the old `cov3_scan_d5`, parts/covt3p/Scan3D5.lean).
Only the blocks and the closing chain of the old file; the data, `Wq`, `Cov`, `cov_start`, `cov_step`, `cov_final` are `R5T3.*` (R5T3Frame), the scan is `R5SF.scan`
(K = 100000, S = 10^12 as literal arguments) of R5ScanFrame.  Block values (V) are those of the old file (same arithmetic, units 10^-17).
Wall time / peak RSS: 33.7 s wall, 3.13 GB peak RSS
-/

open R5T3

theorem blk5_0 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 6 0 = some 102677392404936717 := by decide +kernel
theorem blk5_1 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 1506 102677392404936717 = some 102944277621765394 := by decide +kernel
theorem blk5_2 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 3006 102944277621765394 = some 103589579688820548 := by decide +kernel
theorem blk5_3 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 4506 103589579688820548 = some 103249770881210707 := by decide +kernel
theorem blk5_4 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 6006 103249770881210707 = some 103324985369025136 := by decide +kernel
theorem blk5_5 : R5SF.scan 1000000000000 Wq ends lo1 5 1500 7506 103324985369025136 = some 103363717740333839 := by decide +kernel
theorem blk5_6 : R5SF.scan 1000000000000 Wq ends lo1 5 994 9006 103363717740333839 = some 103390979614869319 := by decide +kernel

theorem cov3_scan_d5 : ∀ t, 6 ≤ t → t ≤ 9999 → 1 ≤ rcF 6 420 W3 5 t := by
  have c0 : Cov 5 5 0 := cov_start 5
  have c1 : Cov 5 1505 102677392404936717 := cov_step 5 _ _ 1500 _ c0 blk5_0
  have c2 : Cov 5 3005 102944277621765394 := cov_step 5 _ _ 1500 _ c1 blk5_1
  have c3 : Cov 5 4505 103589579688820548 := cov_step 5 _ _ 1500 _ c2 blk5_2
  have c4 : Cov 5 6005 103249770881210707 := cov_step 5 _ _ 1500 _ c3 blk5_3
  have c5 : Cov 5 7505 103324985369025136 := cov_step 5 _ _ 1500 _ c4 blk5_4
  have c6 : Cov 5 9005 103363717740333839 := cov_step 5 _ _ 1500 _ c5 blk5_5
  have c7 : Cov 5 9999 103390979614869319 := cov_step 5 _ _ 994 _ c6 blk5_6
  exact cov_final 5 _ _ 9999 (by decide) (by decide) (by norm_num) c7
