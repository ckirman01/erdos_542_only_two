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
# R5T2Cost4 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost4`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 12-14 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2costb/M12.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost4`; the export at root is
  `theorem cost4_seg_file : R5T2Cost.Seg 768096 99909158572022561 825696 99917957141898809` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
-/

namespace R5T2Cost4

open R5T2 R5T2Cost


def lens_12 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_12 : scanL 99995000000000000 1 lens_12 768096 99909158572022561 = some 99908127432088941 := by decide +kernel

theorem seg_12 : Seg 768096 99909158572022561 787296 99908127432088941 :=
  blk_step lens_12 768096 99909158572022561 787296 99908127432088941 (by decide +kernel) blk_12

def lens_13 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_13 : scanL 99995000000000000 1 lens_13 787296 99908127432088941 = some 99917449607970741 := by decide +kernel

theorem seg_13 : Seg 787296 99908127432088941 806496 99917449607970741 :=
  blk_step lens_13 787296 99908127432088941 806496 99917449607970741 (by decide +kernel) blk_13

def lens_14 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_14 : scanL 99995000000000000 1 lens_14 806496 99917449607970741 = some 99917957141898809 := by decide +kernel

theorem seg_14 : Seg 806496 99917449607970741 825696 99917957141898809 :=
  blk_step lens_14 806496 99917449607970741 825696 99917957141898809 (by decide +kernel) blk_14

theorem seg_file : Seg 768096 99909158572022561 825696 99917957141898809 :=
  (Seg_trans (Seg_trans seg_12 seg_13) seg_14)

end R5T2Cost4

theorem cost4_seg_file : R5T2Cost.Seg 768096 99909158572022561 825696 99917957141898809 :=
  R5T2Cost4.seg_file
