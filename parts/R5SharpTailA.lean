import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import parts.R5Rc
import parts.R5TailCheck

/-!
# R5SharpTailA (task t84, package P2 part 2), module `parts.r5p2b.R5SharpTailA`
imports: Mathlib, `parts.r5.R5Rc`, `parts.r5tc.R5TailCheck`.

The sharp tail lemma for a general table (old parts/SharpTailA.lean, 793 lines: odd_series log_ratio_bound abelA eta_bound tele cube_sum harm_half block_A
block_B sharp_sum rcF_steps Dstep_sum_zero per_reduce Dq sharp_tail_rcF ...) is NOT copied: its text is the generic part of R5TailCheck (t87, namespace R5TC),
which was cut from the same text (Cov2TA l.135-1210 = SharpTailA, same statements, `rcF` = the root one of R5Rc).  GAP 6 of the R5Final header: the lemma is
table-free (a general weight `W`), so this module imports no table frame; the table-1 data of the old SharpTailB come from R5T1Frame (see R5SharpTailB).
EXPORT: `R5SharpTailA.sharp_tail_rcF`, the statement text of the old `sharp_tail_rcF` (SharpTailA l.728-737), with `Dq` = `R5TC.Dq` (same text as the old `Dq`):
the proof is the one-line application of `R5TC.sharp_tail_rcF`; the elaborator checks that the two statements agree.  It is in a namespace (not at root) because
other table modules (R5Sums4b, R5LowTail, R5TC) carry a theorem of the same name.
MEASURED (scratch tree, `lean --root=/work/build/tree -o`, 2 vCPU / 6 GiB box): 1.6 s wall, 2.76 GB peak RSS, exit 0.
-/

open Finset

namespace R5SharpTailA

open R5TC (Dq)

/-- old `sharp_tail_rcF` of parts/SharpTailA.lean: `|F(t) + ∑_h c_h log h| ≤ E1/t + E2/t²` for `t ≥ 4 Hm` (period checks as hypotheses). -/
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
