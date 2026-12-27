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
# R5T2Cost7 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost7`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 21-23 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/costt2c/C21.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost7`; the export at root is
  `theorem cost7_seg_file : R5T2Cost.Seg 940896 99914594906446007 1021344 99909101206542336` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
-/

namespace R5T2Cost7

open R5T2 R5T2Cost


def lens_21 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 384, 192, 192, 192, 192, 384, 192, 192, 384, 192, 384, 192, 192, 192, 192, 192, 384, 384, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 384, 384, 192, 192, 384, 384, 384]

theorem blk_21 : scanL 99995000000000000 1 lens_21 940896 99914594906446007 = some 99910462731584102 := by decide +kernel

theorem seg_21 : Seg 940896 99914594906446007 962976 99910462731584102 :=
  blk_step lens_21 940896 99914594906446007 962976 99910462731584102 (by decide +kernel) blk_21

def lens_22 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 384, 384, 384, 384, 192, 192, 192, 192, 192, 192, 384, 384, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 192, 192, 192, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]

theorem blk_22 : scanL 99995000000000000 1 lens_22 962976 99910462731584102 = some 99905193826373687 := by decide +kernel

theorem seg_22 : Seg 962976 99910462731584102 988512 99905193826373687 :=
  blk_step lens_22 962976 99910462731584102 988512 99905193826373687 (by decide +kernel) blk_22

def lens_23 : List ℕ := [384, 384, 192, 384, 384, 384, 192, 384, 384, 192, 192, 384, 192, 384, 384, 384, 384, 384, 384, 384, 384, 192, 384, 192, 192, 384, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 384, 192, 384, 384, 384, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]

theorem blk_23 : scanL 99995000000000000 1 lens_23 988512 99905193826373687 = some 99909101206542336 := by decide +kernel

theorem seg_23 : Seg 988512 99905193826373687 1021344 99909101206542336 :=
  blk_step lens_23 988512 99905193826373687 1021344 99909101206542336 (by decide +kernel) blk_23

theorem seg_file : Seg 940896 99914594906446007 1021344 99909101206542336 :=
  (Seg_trans (Seg_trans seg_21 seg_22) seg_23)

end R5T2Cost7

theorem cost7_seg_file : R5T2Cost.Seg 940896 99914594906446007 1021344 99909101206542336 :=
  R5T2Cost7.seg_file
