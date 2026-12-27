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
# R5T3Band0 (task t81, package P3 part 1), module `parts.r5p3a.R5T3Band0`   imports R5Rc, R5T3Frame, R5T3BandFrame

start_val, start_bound, blocks 0-2 (t in (6000000, 7702941]), `band0_first_file` (old `first_file`: the segment theorem with the start value proved).  Text of parts/bandt3/Start.lean l.789-820 (its frame copy is `R5T3BandFrame`, namespace `R5T3Band`).  Internal names are in namespace `R5T3Band0`;
the export `band0_first_file` is a root theorem (`open R5T3Band` gives the text `Seg ..`).
-/

namespace R5T3Band0

open R5T3Band

theorem start_val : sumR (fun i => termS 6000000 (0 + 1 + i)) 7692 = 636331086350313 := by decide +kernel

theorem start_bound : (100000000000000000 : ℚ) * rcF 6 420 W3b 1 6000000 ≤ (636331086350313 : ℕ) := by
  have := start_sound
  rw [start_val] at this
  exact this

def lens_0 : List ℕ := [15687, 16052, 16170, 14710, 15298, 14609, 15504, 15812, 14539, 14891, 12873, 13133, 11581, 13344, 12357, 12711, 14226, 15225, 15280, 15137, 16740, 17848, 15295, 15563, 18158, 18807, 20586, 20457, 17229, 19653, 17499, 19127]

theorem blk_0 : scanL lens_0 6000000 636331086350313 = some 635170278158161 := by decide +kernel

theorem seg_0 : Seg 6000000 636331086350313 6506101 635170278158161 :=
  blk_step lens_0 6000000 636331086350313 6506101 635170278158161 (by norm_num) (by norm_num [lens_0]) blk_0

def lens_1 : List ℕ := [18273, 18147, 17347, 16780, 17037, 17954, 16800, 19513, 19940, 18700, 17447, 17289, 18651, 17826, 17791, 20174, 20008, 22283, 19941, 20817, 19312, 18799, 17950, 18340, 16371, 17952, 18269, 17996, 15959, 16457, 18067, 18993]

theorem blk_1 : scanL lens_1 6506101 635170278158161 = some 636225216102427 := by decide +kernel

theorem seg_1 : Seg 6506101 635170278158161 7093284 636225216102427 :=
  blk_step lens_1 6506101 635170278158161 7093284 636225216102427 (by norm_num) (by norm_num [lens_1]) blk_1

def lens_2 : List ℕ := [20063, 17412, 19522, 19280, 19573, 19105, 17454, 17752, 19951, 18411, 18111, 18821, 18324, 17462, 17354, 18184, 17696, 17013, 17812, 17878, 19911, 19986, 19535, 21759, 20617, 19446, 21240, 20337, 19721, 20263, 20502, 19162]

theorem blk_2 : scanL lens_2 7093284 636225216102427 = some 638378028595813 := by decide +kernel

theorem seg_2 : Seg 7093284 636225216102427 7702941 638378028595813 :=
  blk_step lens_2 7093284 636225216102427 7702941 638378028595813 (by norm_num) (by norm_num [lens_2]) blk_2


end R5T3Band0

open R5T3Band in
theorem band0_first_file : (∀ t, 6000000 < t → t ≤ 7702941 → (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤ 100000000000000000 * (659 / 100000 - 400 / (t : ℚ))) ∧
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 7702941 ≤ (638378028595813 : ℕ) :=
  (Seg_trans (Seg_trans R5T3Band0.seg_0 R5T3Band0.seg_1) R5T3Band0.seg_2) R5T3Band0.start_bound

