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
# R5T2Cost8 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost8`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 24-25 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/costt2c/C24.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost8`; the export at root is
  `theorem cost8_seg_file : R5T2Cost.Seg 1021344 99909101206542336 1080000 99912001402529359` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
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
