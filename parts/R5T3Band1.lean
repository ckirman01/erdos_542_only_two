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
# R5T3Band1 (task t81, package P3 part 1), module `parts.r5p3a.R5T3Band1`   imports R5Rc, R5T3Frame, R5T3BandFrame

blocks 3-5 (t in (7702941, 10030624]), `band1_seg_file` (old `seg_file` of B3).  Text of parts/bandt3/B3.lean l.789-812 (its frame copy is `R5T3BandFrame`, namespace `R5T3Band`).  Internal names are in namespace `R5T3Band1`;
the export `band1_seg_file` is a root theorem (`open R5T3Band` gives the text `Seg ..`).
-/

namespace R5T3Band1

open R5T3Band

def lens_3 : List ℕ := [20900, 18241, 21475, 19622, 21197, 23262, 20921, 21233, 21629, 20977, 19019, 22542, 20944, 20258, 21652, 21184, 21855, 23467, 23562, 22734, 24390, 25233, 24470, 24156, 21442, 21033, 22210, 20348, 21261, 23930, 21709, 21566]

theorem blk_3 : scanL lens_3 7702941 638378028595813 = some 638174168645634 := by decide +kernel

theorem seg_3 : Seg 7702941 638378028595813 8401363 638174168645634 :=
  blk_step lens_3 7702941 638378028595813 8401363 638174168645634 (by norm_num) (by norm_num [lens_3]) blk_3

def lens_4 : List ℕ := [22704, 20641, 21812, 23604, 21595, 25200, 26530, 23645, 25499, 25273, 22896, 23871, 23028, 22620, 23402, 26424, 23884, 25240, 26090, 24318, 25473, 25419, 26060, 26165, 24732, 22768, 24164, 26772, 24785, 23090, 25571, 21413]

theorem blk_4 : scanL lens_4 8401363 638174168645634 = some 640694517617983 := by decide +kernel

theorem seg_4 : Seg 8401363 638174168645634 9176051 640694517617983 :=
  blk_step lens_4 8401363 638174168645634 9176051 640694517617983 (by norm_num) (by norm_num [lens_4]) blk_4

def lens_5 : List ℕ := [22247, 25069, 24269, 25270, 24459, 23655, 24854, 25185, 22500, 23380, 22567, 26782, 24836, 23555, 25898, 24862, 28533, 27837, 28752, 28571, 29356, 29964, 28405, 28149, 29171, 28644, 27109, 30046, 30294, 29850, 30436, 30068]

theorem blk_5 : scanL lens_5 9176051 640694517617983 = some 637381838106449 := by decide +kernel

theorem seg_5 : Seg 9176051 640694517617983 10030624 637381838106449 :=
  blk_step lens_5 9176051 640694517617983 10030624 637381838106449 (by norm_num) (by norm_num [lens_5]) blk_5


end R5T3Band1

open R5T3Band in
theorem band1_seg_file : Seg 7702941 638378028595813 10030624 637381838106449 :=
  (Seg_trans (Seg_trans R5T3Band1.seg_3 R5T3Band1.seg_4) R5T3Band1.seg_5)

