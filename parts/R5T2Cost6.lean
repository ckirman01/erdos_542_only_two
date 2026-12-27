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
# R5T2Cost6 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost6`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 18-20 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/costt2c/C18.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost6`; the export at root is
  `theorem cost6_seg_file : R5T2Cost.Seg 883296 99919222846366053 940896 99914594906446007` (the old `seg_file`; the old `mid_file` (same with a premise h0) is not kept: R5Row2Cost chains the `seg_file` statements).
-/

namespace R5T2Cost6

open R5T2 R5T2Cost


def lens_18 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_18 : scanL 99995000000000000 1 lens_18 883296 99919222846366053 = some 99922796799726998 := by decide +kernel

theorem seg_18 : Seg 883296 99919222846366053 902496 99922796799726998 :=
  blk_step lens_18 883296 99919222846366053 902496 99922796799726998 (by decide +kernel) blk_18

def lens_19 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_19 : scanL 99995000000000000 1 lens_19 902496 99922796799726998 = some 99912600062853296 := by decide +kernel

theorem seg_19 : Seg 902496 99922796799726998 921696 99912600062853296 :=
  blk_step lens_19 902496 99922796799726998 921696 99912600062853296 (by decide +kernel) blk_19

def lens_20 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_20 : scanL 99995000000000000 1 lens_20 921696 99912600062853296 = some 99914594906446007 := by decide +kernel

theorem seg_20 : Seg 921696 99912600062853296 940896 99914594906446007 :=
  blk_step lens_20 921696 99912600062853296 940896 99914594906446007 (by decide +kernel) blk_20

theorem seg_file : Seg 883296 99919222846366053 940896 99914594906446007 :=
  (Seg_trans (Seg_trans seg_18 seg_19) seg_20)

end R5T2Cost6

theorem cost6_seg_file : R5T2Cost.Seg 883296 99919222846366053 940896 99914594906446007 :=
  R5T2Cost6.seg_file
