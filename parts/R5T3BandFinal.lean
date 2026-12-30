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
public import parts.R5T3Band0
public import parts.R5T3Band1
public import parts.R5T3Band2
public import parts.R5T3Band3

@[expose] public section

/-!
# R5T3BandFinal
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
