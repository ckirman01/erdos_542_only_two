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
# R5T2Cost5 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost5`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 15-17 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2costb/M15.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost5`; the export at root is
  `theorem cost5_seg_file : R5T2Cost.Seg 825696 99917957141898809 883296 99919222846366053` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
-/

namespace R5T2Cost5

open R5T2 R5T2Cost


def lens_15 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_15 : scanL 99995000000000000 1 lens_15 825696 99917957141898809 = some 99915962784096281 := by decide +kernel

theorem seg_15 : Seg 825696 99917957141898809 844896 99915962784096281 :=
  blk_step lens_15 825696 99917957141898809 844896 99915962784096281 (by decide +kernel) blk_15

def lens_16 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_16 : scanL 99995000000000000 1 lens_16 844896 99915962784096281 = some 99910969867193318 := by decide +kernel

theorem seg_16 : Seg 844896 99915962784096281 864096 99910969867193318 :=
  blk_step lens_16 844896 99915962784096281 864096 99910969867193318 (by decide +kernel) blk_16

def lens_17 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_17 : scanL 99995000000000000 1 lens_17 864096 99910969867193318 = some 99919222846366053 := by decide +kernel

theorem seg_17 : Seg 864096 99910969867193318 883296 99919222846366053 :=
  blk_step lens_17 864096 99910969867193318 883296 99919222846366053 (by decide +kernel) blk_17

theorem seg_file : Seg 825696 99917957141898809 883296 99919222846366053 :=
  (Seg_trans (Seg_trans seg_15 seg_16) seg_17)

end R5T2Cost5

theorem cost5_seg_file : R5T2Cost.Seg 825696 99917957141898809 883296 99919222846366053 :=
  R5T2Cost5.seg_file
