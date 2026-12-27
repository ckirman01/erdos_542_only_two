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
# R5T3Band3 (task t81, package P3 part 1), module `parts.r5p3a.R5T3Band3`   imports R5Rc, R5T3Frame, R5T3BandFrame

blocks 9-11 (t in (13368893, 18000000]), `band3_seg_file` (old `seg_file` of B9).  Text of parts/bandt3/B9.lean l.789-812 (its frame copy is `R5T3BandFrame`, namespace `R5T3Band`).  Internal names are in namespace `R5T3Band3`;
the export `band3_seg_file` is a root theorem (`open R5T3Band` gives the text `Seg ..`).
-/

namespace R5T3Band3

open R5T3Band

def lens_9 : List ℕ := [40888, 38667, 40806, 41507, 43592, 44127, 39780, 42481, 40392, 40410, 43498, 41833, 41467, 41033, 42505, 42660, 43356, 43344, 44778, 43242, 43297, 41903, 42966, 43647, 44136, 43773, 47058, 45066, 46212, 47041, 44465, 45234]

theorem blk_9 : scanL lens_9 13368893 638378676656233 = some 637421062093432 := by decide +kernel

theorem seg_9 : Seg 13368893 638378676656233 14744057 637421062093432 :=
  blk_step lens_9 13368893 638378676656233 14744057 637421062093432 (by norm_num) (by norm_num [lens_9]) blk_9

def lens_10 : List ℕ := [48300, 44022, 48070, 49732, 48192, 48925, 47779, 46989, 46979, 46671, 46276, 47747, 47562, 48790, 50780, 50979, 47758, 47241, 48209, 48783, 51391, 51635, 46641, 49749, 52622, 53239, 51219, 48480, 48235, 50427, 48937, 50445]

theorem blk_10 : scanL lens_10 14744057 637421062093432 = some 639544146439410 := by decide +kernel

theorem seg_10 : Seg 14744057 637421062093432 16306861 639544146439410 :=
  blk_step lens_10 14744057 637421062093432 16306861 639544146439410 (by norm_num) (by norm_num [lens_10]) blk_10

def lens_11 : List ℕ := [46966, 49941, 49647, 49002, 52200, 53001, 53823, 54674, 53046, 51796, 54500, 51139, 53675, 54369, 54550, 52759, 53948, 56064, 56005, 51884, 55085, 55726, 55790, 56244, 57099, 58238, 56039, 56806, 55284, 55676, 58851, 19312]

theorem blk_11 : scanL lens_11 16306861 639544146439410 = some 638073768968546 := by decide +kernel

theorem seg_11 : Seg 16306861 639544146439410 18000000 638073768968546 :=
  blk_step lens_11 16306861 639544146439410 18000000 638073768968546 (by norm_num) (by norm_num [lens_11]) blk_11


end R5T3Band3

open R5T3Band in
theorem band3_seg_file : Seg 13368893 638378676656233 18000000 638073768968546 :=
  (Seg_trans (Seg_trans R5T3Band3.seg_9 R5T3Band3.seg_10) R5T3Band3.seg_11)

