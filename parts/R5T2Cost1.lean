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
import parts.R5T2Frame
import parts.R5T2CostFrame

/-!
# R5T2Cost1 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost1`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 3-5 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2cost/B3.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost1`; the export at root is
  `theorem cost1_seg_file : R5T2Cost.Seg 596352 99916257174461484 652896 99920307082150178` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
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
