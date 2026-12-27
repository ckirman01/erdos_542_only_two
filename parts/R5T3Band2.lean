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
import parts.R5T3Frame
import parts.R5T3BandFrame

/-!
# R5T3Band2 (task t81, package P3 part 1), module `parts.r5p3a.R5T3Band2`   imports R5Rc, R5T3Frame, R5T3BandFrame

blocks 6-8 (t in (10030624, 13368893]), `band2_seg_file` (old `seg_file` of B6).  Text of parts/bandt3/B6.lean l.789-812 (its frame copy is `R5T3BandFrame`, namespace `R5T3Band`).  Internal names are in namespace `R5T3Band2`;
the export `band2_seg_file` is a root theorem (`open R5T3Band` gives the text `Seg ..`).
-/

namespace R5T3Band2

open R5T3Band

def lens_6 : List ℕ := [29356, 29179, 29517, 31845, 32996, 30621, 29744, 30591, 28652, 30934, 32067, 29296, 30523, 31327, 30462, 31131, 29614, 28823, 30231, 29752, 30739, 32581, 33223, 30694, 31619, 29478, 28829, 31111, 30513, 33305, 31905, 31478]

theorem blk_6 : scanL lens_6 10030624 637381838106449 = some 637318331592548 := by decide +kernel

theorem seg_6 : Seg 10030624 637381838106449 11012760 637318331592548 :=
  blk_step lens_6 10030624 637381838106449 11012760 637318331592548 (by norm_num) (by norm_num [lens_6]) blk_6

def lens_7 : List ℕ := [33686, 33088, 32342, 32498, 31767, 34288, 37469, 33476, 33803, 35526, 35678, 38223, 36128, 36718, 34125, 32542, 33996, 34275, 34071, 34915, 36978, 35927, 37751, 36112, 38689, 37967, 38328, 36921, 35374, 35549, 35374, 36820]

theorem blk_7 : scanL lens_7 11012760 637318331592548 = some 636937258916423 := by decide +kernel

theorem seg_7 : Seg 11012760 637318331592548 12143164 636937258916423 :=
  blk_step lens_7 11012760 637318331592548 12143164 636937258916423 (by norm_num) (by norm_num [lens_7]) blk_7

def lens_8 : List ℕ := [37248, 37212, 35295, 36391, 37932, 36298, 36055, 36168, 38080, 37407, 38965, 38598, 38136, 37193, 37883, 38254, 37299, 39236, 38165, 38464, 39367, 37826, 37988, 39113, 38664, 40432, 40373, 40302, 42012, 41121, 38276, 39976]

theorem blk_8 : scanL lens_8 12143164 636937258916423 = some 638378676656233 := by decide +kernel

theorem seg_8 : Seg 12143164 636937258916423 13368893 638378676656233 :=
  blk_step lens_8 12143164 636937258916423 13368893 638378676656233 (by norm_num) (by norm_num [lens_8]) blk_8


end R5T3Band2

open R5T3Band in
theorem band2_seg_file : Seg 10030624 637381838106449 13368893 638378676656233 :=
  (Seg_trans (Seg_trans R5T3Band2.seg_6 R5T3Band2.seg_7) R5T3Band2.seg_8)

