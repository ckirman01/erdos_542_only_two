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
# R5T2Cost1
-/

namespace R5T2Cost1

open R5T2 R5T2Cost


def lens_3 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 96, 96, 96, 96, 192, 192, 96, 96, 96, 96, 96, 192, 96, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 96, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_3 : scanL 99995000000000000 1 lens_3 596352 99916257174461484 = some 99917599655756366 := by decide +kernel

theorem seg_3 : Seg 596352 99916257174461484 614496 99917599655756366 :=
  blk_step lens_3 596352 99916257174461484 614496 99917599655756366 (by decide +kernel) blk_3

def lens_4 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_4 : scanL 99995000000000000 1 lens_4 614496 99917599655756366 = some 99920390968301297 := by decide +kernel

theorem seg_4 : Seg 614496 99917599655756366 633696 99920390968301297 :=
  blk_step lens_4 614496 99917599655756366 633696 99920390968301297 (by decide +kernel) blk_4

def lens_5 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_5 : scanL 99995000000000000 1 lens_5 633696 99920390968301297 = some 99920307082150178 := by decide +kernel

theorem seg_5 : Seg 633696 99920390968301297 652896 99920307082150178 :=
  blk_step lens_5 633696 99920390968301297 652896 99920307082150178 (by decide +kernel) blk_5

theorem seg_file : Seg 596352 99916257174461484 652896 99920307082150178 :=
  (Seg_trans (Seg_trans seg_3 seg_4) seg_5)

end R5T2Cost1

theorem cost1_seg_file : R5T2Cost.Seg 596352 99916257174461484 652896 99920307082150178 :=
  R5T2Cost1.seg_file
