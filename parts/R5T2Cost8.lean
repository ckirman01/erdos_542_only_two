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
public import parts.R5T2Frame
public import parts.R5T2CostFrame

@[expose] public section

/-!
# R5T2Cost8
-/

namespace R5T2Cost8

open R5T2 R5T2Cost


def lens_24 : List ℕ := [384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]

theorem blk_24 : scanL 99995000000000000 1 lens_24 1021344 99909101206542336 = some 99908631959520708 := by decide +kernel

theorem seg_24 : Seg 1021344 99909101206542336 1059552 99908631959520708 :=
  blk_step lens_24 1021344 99909101206542336 1059552 99908631959520708 (by decide +kernel) blk_24

def lens_25 : List ℕ := [384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 96]

theorem blk_25 : scanL 99995000000000000 1 lens_25 1059552 99908631959520708 = some 99912001402529359 := by decide +kernel

theorem seg_25 : Seg 1059552 99908631959520708 1080000 99912001402529359 :=
  blk_step lens_25 1059552 99908631959520708 1080000 99912001402529359 (by decide +kernel) blk_25

theorem seg_file : Seg 1021344 99909101206542336 1080000 99912001402529359 :=
  (Seg_trans seg_24 seg_25)

end R5T2Cost8

theorem cost8_seg_file : R5T2Cost.Seg 1021344 99909101206542336 1080000 99912001402529359 :=
  R5T2Cost8.seg_file
