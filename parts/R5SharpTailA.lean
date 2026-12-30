module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import parts.R5Rc
public import parts.R5TailCheck

@[expose] public section

/-!
# R5SharpTailA
-/

open Finset

namespace R5SharpTailA

open R5TC (Dq)

theorem sharp_tail_rcF (q P Hm d : ℕ) (W : ℕ → ℕ → ℚ) (hq : 1 ≤ q) (hP : 0 < P)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) (c m B R : ℕ → ℚ)
    (hc : ∀ h ∈ Finset.Icc q Hm, c h * P = ∑ k ∈ Finset.Icc 1 P, Dq q P W d h k)
    (hm : ∀ h ∈ Finset.Icc q Hm, m h * P =
      ∑ x ∈ range P, ∑ j ∈ range x, (Dq q P W d h (j + 1) - c h))
    (hB : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |(∑ j ∈ range x, (Dq q P W d h (j + 1) - c h)) - m h| ≤ B h)
    (hR : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq q P W d h (i + 1) - c h)) - m h)| ≤ R h)
    (t : ℕ) (ht0 : 0 < t) (ht : 4 * Hm ≤ t) :
    |((rcF q P W d t : ℚ) : ℝ) + ∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ) * Real.log h| ≤
      ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) * (B h + |c h| / 2) : ℚ) : ℝ) / t +
        ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) ^ 2 * (3 * |c h| / 8 + 2 * R h) : ℚ) : ℝ) / (t : ℝ) ^ 2 :=
  R5TC.sharp_tail_rcF q P Hm d W hq hP hz c m B R hc hm hB hR t ht0 ht

end R5SharpTailA
