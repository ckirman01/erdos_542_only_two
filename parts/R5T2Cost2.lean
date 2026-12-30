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
# R5T2Cost2
-/

namespace R5T2Cost2

open R5T2 R5T2Cost


def lens_6 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_6 : scanL 99995000000000000 1 lens_6 652896 99920307082150178 = some 99907324308542410 := by decide +kernel

theorem seg_6 : Seg 652896 99920307082150178 672096 99907324308542410 :=
  blk_step lens_6 652896 99920307082150178 672096 99907324308542410 (by decide +kernel) blk_6

def lens_7 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_7 : scanL 99995000000000000 1 lens_7 672096 99907324308542410 = some 99906159678425207 := by decide +kernel

theorem seg_7 : Seg 672096 99907324308542410 691296 99906159678425207 :=
  blk_step lens_7 672096 99907324308542410 691296 99906159678425207 (by decide +kernel) blk_7

def lens_8 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_8 : scanL 99995000000000000 1 lens_8 691296 99906159678425207 = some 99908128862621925 := by decide +kernel

theorem seg_8 : Seg 691296 99906159678425207 710496 99908128862621925 :=
  blk_step lens_8 691296 99906159678425207 710496 99908128862621925 (by decide +kernel) blk_8

theorem seg_file : Seg 652896 99920307082150178 710496 99908128862621925 :=
  (Seg_trans (Seg_trans seg_6 seg_7) seg_8)

end R5T2Cost2

theorem cost2_seg_file : R5T2Cost.Seg 652896 99920307082150178 710496 99908128862621925 :=
  R5T2Cost2.seg_file
