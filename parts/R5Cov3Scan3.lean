module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import parts.R5Rc
public import parts.R5ScanFrame
public import parts.R5T3Frame

@[expose] public section

/-!
# R5Cov3Scan3
-/

open R5T3

theorem blk3_0 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 6 0 = some 103728789409259045 := by decide +kernel
theorem blk3_1 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 1506 103728789409259045 = some 104103692181125998 := by decide +kernel
theorem blk3_2 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 3006 104103692181125998 = some 103611616557267461 := by decide +kernel
theorem blk3_3 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 4506 103611616557267461 = some 103716540307783392 := by decide +kernel
theorem blk3_4 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 6006 103716540307783392 = some 103772371223288624 := by decide +kernel
theorem blk3_5 : R5SF.scan 1000000000000 Wq ends lo1 3 1500 7506 103772371223288624 = some 103636417657160943 := by decide +kernel
theorem blk3_6 : R5SF.scan 1000000000000 Wq ends lo1 3 994 9006 103636417657160943 = some 103629853659633073 := by decide +kernel

theorem cov3_scan_d3 : ∀ t, 6 ≤ t → t ≤ 9999 → 1 ≤ rcF 6 420 W3 3 t := by
  have c0 : Cov 3 5 0 := cov_start 3
  have c1 : Cov 3 1505 103728789409259045 := cov_step 3 _ _ 1500 _ c0 blk3_0
  have c2 : Cov 3 3005 104103692181125998 := cov_step 3 _ _ 1500 _ c1 blk3_1
  have c3 : Cov 3 4505 103611616557267461 := cov_step 3 _ _ 1500 _ c2 blk3_2
  have c4 : Cov 3 6005 103716540307783392 := cov_step 3 _ _ 1500 _ c3 blk3_3
  have c5 : Cov 3 7505 103772371223288624 := cov_step 3 _ _ 1500 _ c4 blk3_4
  have c6 : Cov 3 9005 103636417657160943 := cov_step 3 _ _ 1500 _ c5 blk3_5
  have c7 : Cov 3 9999 103629853659633073 := cov_step 3 _ _ 994 _ c6 blk3_6
  exact cov_final 3 _ _ 9999 (by decide) (by decide) (by norm_num) c7
