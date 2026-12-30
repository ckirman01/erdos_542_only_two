module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import parts.R5Rc
public import parts.R5T3Frame
public import parts.R5T3BandFrame

@[expose] public section

/-!
# R5T3Band2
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

