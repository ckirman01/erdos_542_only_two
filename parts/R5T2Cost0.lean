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
# R5T2Cost0 (task t83, package P2 part 1), module `parts.r5p2a.R5T2Cost0`   imports R5Rc, R5ScanFrame, R5T2Frame, R5T2CostFrame (+ Mathlib)

Cost scan of table 2, blocks 0-2 of the split table (header of R5T2CostFrame).  Text: the blocks of `parts/t2cost/Start.lean` (everything above them was a copy of the frame:
now `R5T2CostFrame`, namespace `R5T2Cost`).  Helpers (`lens_i blk_i seg_i ch_i ...`) stand in namespace `R5T2Cost0`; the export at root is
  `theorem cost0_seg_file : R5T2Cost.Seg 540000 99908322211108175 596352 99916257174461484` (`seg_file` of the old file), together with `cost0_start_bound` (old `start_bound`: `1e17 * F_1(540000) <= 99908322211108175`, the start value is
proved here by the direct sum in 9 chunks) and `cost0_first_file` (old `first_file`).
-/

namespace R5T2Cost0

open R5T2 R5T2Cost


theorem ch_0 : chunkS 540000 0 10000 = 615468529926570 := by decide +kernel

theorem ch_1 : chunkS 540000 10000 10000 = 2704171075012846 := by decide +kernel

theorem ch_2 : chunkS 540000 20000 10000 = 1840103514425510 := by decide +kernel

theorem ch_3 : chunkS 540000 30000 10000 = 7023775205450070 := by decide +kernel

theorem ch_4 : chunkS 540000 40000 10000 = 14468602092571348 := by decide +kernel

theorem ch_5 : chunkS 540000 50000 10000 = 20291280327837277 := by decide +kernel

theorem ch_6 : chunkS 540000 60000 10000 = 20599271461660809 := by decide +kernel

theorem ch_7 : chunkS 540000 70000 10000 = 17953560039568672 := by decide +kernel

theorem ch_8 : chunkS 540000 80000 10000 = 14412089964655073 := by decide +kernel

theorem chunkS_add' (t a b c n a' : ℕ) (hn : n = b + c) (ha : a' = a + b) :
    chunkS t a n = chunkS t a b + chunkS t a' c := by
  subst hn; subst ha; exact chunkS_add t a b c

theorem startV_eq' (t n : ℕ) (h : n = t / 6) : startV t = chunkS t 0 n := by
  subst h; rfl

theorem start_val : startV 540000 = 99908322211108175 := by
  have h0 : startV 540000 = chunkS 540000 0 90000 := startV_eq' 540000 90000 (by norm_num)
  have e0 : chunkS 540000 0 90000 = chunkS 540000 0 10000 + chunkS 540000 10000 80000 := chunkS_add' 540000 0 10000 80000 90000 10000 (by norm_num) (by norm_num)
  have e1 : chunkS 540000 10000 80000 = chunkS 540000 10000 10000 + chunkS 540000 20000 70000 := chunkS_add' 540000 10000 10000 70000 80000 20000 (by norm_num) (by norm_num)
  have e2 : chunkS 540000 20000 70000 = chunkS 540000 20000 10000 + chunkS 540000 30000 60000 := chunkS_add' 540000 20000 10000 60000 70000 30000 (by norm_num) (by norm_num)
  have e3 : chunkS 540000 30000 60000 = chunkS 540000 30000 10000 + chunkS 540000 40000 50000 := chunkS_add' 540000 30000 10000 50000 60000 40000 (by norm_num) (by norm_num)
  have e4 : chunkS 540000 40000 50000 = chunkS 540000 40000 10000 + chunkS 540000 50000 40000 := chunkS_add' 540000 40000 10000 40000 50000 50000 (by norm_num) (by norm_num)
  have e5 : chunkS 540000 50000 40000 = chunkS 540000 50000 10000 + chunkS 540000 60000 30000 := chunkS_add' 540000 50000 10000 30000 40000 60000 (by norm_num) (by norm_num)
  have e6 : chunkS 540000 60000 30000 = chunkS 540000 60000 10000 + chunkS 540000 70000 20000 := chunkS_add' 540000 60000 10000 20000 30000 70000 (by norm_num) (by norm_num)
  have e7 : chunkS 540000 70000 20000 = chunkS 540000 70000 10000 + chunkS 540000 80000 10000 := chunkS_add' 540000 70000 10000 10000 20000 80000 (by norm_num) (by norm_num)
  have c0 := ch_0
  have c1 := ch_1
  have c2 := ch_2
  have c3 := ch_3
  have c4 := ch_4
  have c5 := ch_5
  have c6 := ch_6
  have c7 := ch_7
  have c8 := ch_8
  omega

theorem start_bound : (100000000000000000 : ℚ) * Fn2 rt2Wx 1 540000 ≤ (99908322211108175 : ℕ) := by
  have := startV_sound 540000
  rw [start_val] at this
  exact this

def lens_0 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 96, 96, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_0 : scanL 99995000000000000 1 lens_0 540000 99908322211108175 = some 99912609596095520 := by decide +kernel

theorem seg_0 : Seg 540000 99908322211108175 559008 99912609596095520 :=
  blk_step lens_0 540000 99908322211108175 559008 99912609596095520 (by decide +kernel) blk_0

def lens_1 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 96, 192, 192, 192, 192, 192, 192, 192, 96, 96, 96, 96, 96, 192]

theorem blk_1 : scanL 99995000000000000 1 lens_1 559008 99912609596095520 = some 99928436140277556 := by decide +kernel

theorem seg_1 : Seg 559008 99912609596095520 577632 99928436140277556 :=
  blk_step lens_1 559008 99912609596095520 577632 99928436140277556 (by decide +kernel) blk_1

def lens_2 : List ℕ := [96, 96, 96, 192, 192, 192, 192, 192, 192, 96, 96, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192]

theorem blk_2 : scanL 99995000000000000 1 lens_2 577632 99928436140277556 = some 99916257174461484 := by decide +kernel

theorem seg_2 : Seg 577632 99928436140277556 596352 99916257174461484 :=
  blk_step lens_2 577632 99928436140277556 596352 99916257174461484 (by decide +kernel) blk_2

theorem seg_file : Seg 540000 99908322211108175 596352 99916257174461484 :=
  (Seg_trans (Seg_trans seg_0 seg_1) seg_2)

theorem first_file : (∀ t, 540000 < t → t ≤ 596352 → (100000000000000000 : ℚ) * Fn2 rt2Wx 1 t ≤ 99995000000000000) ∧
    (100000000000000000 : ℚ) * Fn2 rt2Wx 1 596352 ≤ (99916257174461484 : ℕ) :=
  seg_file start_bound

end R5T2Cost0

theorem cost0_start_bound : (100000000000000000 : ℚ) * R5T2.Fn2 rt2Wx 1 540000 ≤ (99908322211108175 : ℕ) :=
  R5T2Cost0.start_bound

theorem cost0_first_file : (∀ t, 540000 < t → t ≤ 596352 → (100000000000000000 : ℚ) * R5T2.Fn2 rt2Wx 1 t ≤ 99995000000000000) ∧
    (100000000000000000 : ℚ) * R5T2.Fn2 rt2Wx 1 596352 ≤ (99916257174461484 : ℕ) :=
  R5T2Cost0.first_file

theorem cost0_seg_file : R5T2Cost.Seg 540000 99908322211108175 596352 99916257174461484 :=
  R5T2Cost0.seg_file
