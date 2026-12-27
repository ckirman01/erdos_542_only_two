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
# R5T2Cost3 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost3`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 9-11 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2costb/M9.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost3`; the export at root is
  `theorem cost3_seg_file : R5T2Cost.Seg 710496 99908128862621925 768096 99909158572022561` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
-/

namespace R5T2Cost3

open R5T2 R5T2Cost


def lens_9 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_9 : scanL 99995000000000000 1 lens_9 710496 99908128862621925 = some 99914095898400423 := by decide +kernel

theorem seg_9 : Seg 710496 99908128862621925 729696 99914095898400423 :=
  blk_step lens_9 710496 99908128862621925 729696 99914095898400423 (by decide +kernel) blk_9

def lens_10 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_10 : scanL 99995000000000000 1 lens_10 729696 99914095898400423 = some 99913947789745201 := by decide +kernel

theorem seg_10 : Seg 729696 99914095898400423 748896 99913947789745201 :=
  blk_step lens_10 729696 99914095898400423 748896 99913947789745201 (by decide +kernel) blk_10

def lens_11 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_11 : scanL 99995000000000000 1 lens_11 748896 99913947789745201 = some 99909158572022561 := by decide +kernel

theorem seg_11 : Seg 748896 99913947789745201 768096 99909158572022561 :=
  blk_step lens_11 748896 99913947789745201 768096 99909158572022561 (by decide +kernel) blk_11

theorem seg_file : Seg 710496 99908128862621925 768096 99909158572022561 :=
  (Seg_trans (Seg_trans seg_9 seg_10) seg_11)

end R5T2Cost3

theorem cost3_seg_file : R5T2Cost.Seg 710496 99908128862621925 768096 99909158572022561 :=
  R5T2Cost3.seg_file
