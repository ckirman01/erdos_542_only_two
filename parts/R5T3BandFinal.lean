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
import parts.R5T3Band0
import parts.R5T3Band1
import parts.R5T3Band2
import parts.R5T3Band3

/-!
# R5T3BandFinal (task t81, package P3 part 1), module `parts.r5p3a.R5T3BandFinal`   imports R5T3BandFrame, R5T3Band0 .. R5T3Band3

`row3_band` : the old theorem of parts/bandt3/Final.lean, statement text unchanged (premises h0..h3 are the statements of `band0_first_file`, `band1_seg_file`,
`band2_seg_file`, `band3_seg_file`; `Seg` is `R5T3Band.Seg`, see `open R5T3Band in`).
`row3_band_free` : the same conclusion without premises, the four band modules applied:
  ∀ t, 6000006 ≤ t → t ≤ 18000000 → rcF 6 420 W3b 1 t ≤ 659 / 100000 - 400 / (t : ℚ).
Band table (12 blocks of 32 windows, t = 6000001 .. 18000000): block file ranges: Band0 (6000000, 7702941], Band1 (7702941, 10030624], Band2 (10030624, 13368893],
Band3 (13368893, 18000000].
-/

open R5T3Band in
theorem row3_band (t : ℕ) (ht1 : 6000006 ≤ t) (ht2 : t ≤ 18000000)
    (h0 : (∀ t, 6000000 < t → t ≤ 7702941 → (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤ 100000000000000000 * (659 / 100000 - 400 / (t : ℚ))) ∧
      (100000000000000000 : ℚ) * rcF 6 420 W3b 1 7702941 ≤ (638378028595813 : ℕ))
    (h1 : Seg 7702941 638378028595813 10030624 637381838106449)
    (h2 : Seg 10030624 637381838106449 13368893 638378676656233)
    (h3 : Seg 13368893 638378676656233 18000000 638073768968546)
    : rcF 6 420 W3b 1 t ≤ 659 / 100000 - 400 / (t : ℚ) := by
  have hall := Seg_trans (Seg_trans h1 h2) h3
  obtain ⟨a1, a2⟩ := h0
  obtain ⟨c1, _⟩ := hall a2
  have key : (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤ 100000000000000000 * (659 / 100000 - 400 / (t : ℚ)) := by
    by_cases ht : t ≤ 7702941
    · exact a1 t (by omega) ht
    · exact c1 t (by omega) (by omega)
  exact le_of_mul_le_mul_left key (by norm_num)


theorem row3_band_free (t : ℕ) (ht1 : 6000006 ≤ t) (ht2 : t ≤ 18000000) :
    rcF 6 420 W3b 1 t ≤ 659 / 100000 - 400 / (t : ℚ) :=
  row3_band t ht1 ht2 band0_first_file band1_seg_file band2_seg_file band3_seg_file
