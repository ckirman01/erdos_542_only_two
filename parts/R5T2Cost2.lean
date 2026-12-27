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
# R5T2Cost2 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost2`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 6-8 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2cost/B6.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost2`; the export at root is
  `theorem cost2_seg_file : R5T2Cost.Seg 652896 99920307082150178 710496 99908128862621925` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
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
