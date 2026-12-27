import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.GCD.Basic
import parts.R5Rc
import parts.R5TailCheck
import parts.R5T1Frame
import parts.R5SharpTailA

/-!
# R5SharpTailB (task t84, package P2 part 2), module `parts.r5p2b.R5SharpTailB`
imports: Mathlib, `parts.r5.R5Rc` (rcF), `parts.r5tc.R5TailCheck` (R5TC.Dq, odd_series, log_ratio_bound), `parts.r5.R5T1Frame` (table 1: tableRanges rangeVal rowOf W Wq,
root names), `parts.r5p2b.R5SharpTailA` (sharp_tail_rcF).

Text of parts/SharpTailB.lean (t4): sharp tail of table 1, d = 1, the two numeric bounds.  Exports at root (old statements, the premise `sharp_tail_rcF` DROPPED:
it is proved by R5SharpTailA):
  theorem F1_upper (t : ℕ) (ht : 540006 ≤ t) : rcF 6 420 Wq 1 t ≤ 99808 / 100000
  theorem F1_lower (t : ℕ) (ht : 40000 ≤ t) : 979 / 1000 ≤ rcF 6 420 Wq 1 t
NOT copied: `odd_series log_ratio_bound` (R5TC), the data `tableRanges rangeVal rowOf W Wq` (R5T1Frame; the old text is character for character the same, checked),
`rcF` (R5Rc), `Dq` (R5TC).  Everything else (pass1 pass2 bridge Dn Cn Tn Bn Rn e1t e2t the ten kernel block checks, cc lgl lge Smin Smax num_up num_lo, log bounds,
rows_end Wq_zero, BB RR mm bridge_h E1_le E2_le table1_abs) is in `namespace R5SharpTailB`.
METHOD (old header): integer numerators of the 55 step weights, one pass over the period 420 gives Tn, Bn, Rn; the kernel checks E1 ≤ 535, E2 ≤ 882000 in 5 blocks of 11
values of h; log h by the odd series of `log_ratio_bound` with 6 terms; num_up: L + 535/540006 + 882000/540006² ≤ 99808/100000, num_lo: 979/1000 ≤ L - 535/40000 - 882000/40000².
MEASURED (scratch tree, `lean --root=/work/build/tree -o`, 2 vCPU / 6 GiB box): 56 s wall, 4.34 GB peak RSS, exit 0, no unproved goal (old SharpTailB 61 s, 4.4 GB).
-/

open Finset

namespace R5SharpTailB

open R5TC (Dq log_ratio_bound)

/-! ### loops over one period, with soundness -/

def pass1 (D : ℕ → ℤ) (C : ℤ) (n : ℕ) : ℤ × ℤ :=
  (List.range n).foldl (fun st j => (st.1 + (420 * D (j + 1) - C), st.2 + st.1)) (0, 0)

theorem pass1_sound (D : ℕ → ℤ) (C : ℤ) (n : ℕ) :
    (pass1 D C n).1 = ∑ j ∈ range n, (420 * D (j + 1) - C) ∧
    (pass1 D C n).2 = ∑ x ∈ range n, ∑ j ∈ range x, (420 * D (j + 1) - C) := by
  induction n with
  | zero => simp [pass1]
  | succ n ih =>
    unfold pass1 at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih
    rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ (fun x => ∑ j ∈ range x, (420 * D (j + 1) - C))]
    exact ⟨rfl, rfl⟩

def pass2 (D : ℕ → ℤ) (C T : ℤ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (List.range n).foldl (fun st j =>
    (st.1 + (420 * D (j + 1) - C),
     st.2.1 + (420 * (st.1 + (420 * D (j + 1) - C)) - T),
     max st.2.2.1 |420 * st.1 - T|, max st.2.2.2 |st.2.1|)) (0, 0, 0, 0)

theorem pass2_sound (D : ℕ → ℤ) (C T : ℤ) (n : ℕ) :
    (pass2 D C T n).1 = ∑ j ∈ range n, (420 * D (j + 1) - C) ∧
    (pass2 D C T n).2.1 = ∑ j ∈ range n, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T) ∧
    (∀ x < n, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ (pass2 D C T n).2.2.1) ∧
    (∀ x < n, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ (pass2 D C T n).2.2.2) := by
  induction n with
  | zero => simp [pass2]
  | succ n ih =>
    unfold pass2 at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, Finset.sum_range_succ]
    · rw [h1, h2, Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
      · exact le_trans (h3 x hx) (le_max_left _ _)
      · subst hx; rw [h1]; exact le_max_right _ _
    · intro x hx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | hx
      · exact le_trans (h4 x hx) (le_max_left _ _)
      · subst hx; rw [h2]; exact le_max_right _ _

theorem bridge (D : ℕ → ℤ) (d : ℕ → ℚ) (hd : ∀ k, d k = (D k : ℚ) / 100000) (C T mB mR : ℤ)
    (hC : C = ∑ j ∈ range 420, D (j + 1))
    (hT : T = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D (j + 1) - C))
    (hB : ∀ x < 420, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ mB)
    (hR : ∀ x < 420, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ mR) :
    ((C : ℚ) / 42000000) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, d k ∧
    ((T : ℚ) / (420 * 42000000)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 42000000) ∧
    (∀ x < 420, |(∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 42000000)) - (T : ℚ) / (420 * 42000000)| ≤
      (mB : ℚ) / (420 * 42000000)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 42000000)) -
      (T : ℚ) / (420 * 42000000))| ≤ (mR : ℚ) / (420 * 42000000)) := by
  have e1 : ∀ j, d (j + 1) - (C : ℚ) / 42000000 = ((420 * D (j + 1) - C : ℤ) : ℚ) / 42000000 := by
    intro j; rw [hd]; push_cast; ring
  have es : ∀ x, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 42000000) =
      ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 42000000 := by
    intro x
    rw [Finset.sum_congr rfl (fun j _ => e1 j), ← Finset.sum_div]
    push_cast; rfl
  have hI : Icc 1 420 = Ico 1 421 := by ext x; simp only [mem_Icc, mem_Ico]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hI, Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_congr rfl (fun j _ => by rw [add_comm 1 j, hd]), ← Finset.sum_div, hC]
    push_cast
    field_simp
    ring
  · rw [Finset.sum_congr rfl (fun x _ => es x), ← Finset.sum_div, hT]
    push_cast
    field_simp
  · intro x hx
    rw [es x, hT]
    have : ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 42000000 - (T : ℚ) / (420 * 42000000) =
        ((420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T : ℤ) : ℚ) / (420 * 42000000) := by
      push_cast; field_simp
    rw [← hT, this, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420 * 42000000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have := hB x hx
    exact_mod_cast this
  · intro x hx
    have : ∀ j, (∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 42000000)) - (T : ℚ) / (420 * 42000000) =
        ((420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T : ℤ) : ℚ) / (420 * 42000000) := by
      intro j
      rw [es (j + 1)]
      push_cast; field_simp
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℚ) < 420 * 42000000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Int.cast_sum, ← Int.cast_abs]
    exact_mod_cast hR x hx

/-! ### table 1: `W Wq rowOf rangeVal tableRanges` are the root ones of R5T1Frame; `rcF` of R5Rc; `Dq` of R5TC -/

/-! ### integer numerators of the step weights, and the loop results -/

def Dn (h k : ℕ) : ℤ :=
  (W (Nat.gcd k 420) h : ℤ) - (if 6 < h then (W (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k : ℕ) : Dq 6 420 Wq 1 h k = (Dn h k : ℚ) / 100000 := by
  unfold Dq Dn Wq
  rw [one_mul]
  split_ifs <;> push_cast <;> ring

def sumL (f : ℕ → ℤ) (n : ℕ) : ℤ := (List.range n).foldl (fun a k => a + f k) 0

theorem sumL_eq (f : ℕ → ℤ) (n : ℕ) : sumL f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumL]
  | succ n ih =>
    unfold sumL at *
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih, Finset.sum_range_succ]

def Cn (h : ℕ) : ℤ := sumL (fun j => Dn h (j + 1)) 420
def Tn (h : ℕ) : ℤ := (pass1 (Dn h) (Cn h) 420).2
def Bn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.1
def Rn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.2

def e1t (h : ℕ) : ℤ := (h : ℤ) * (Bn h + 210 * |Cn h|)
def e2t (h : ℕ) : ℤ := (h : ℤ) ^ 2 * (315 * |Cn h| + 4 * Rn h)

theorem e1_b1 : sumL (fun i => e1t (6 + i)) 11 ≤ 1629088179600 := by decide +kernel
theorem e1_b2 : sumL (fun i => e1t (17 + i)) 11 ≤ 1994329793400 := by decide +kernel
theorem e1_b3 : sumL (fun i => e1t (28 + i)) 11 ≤ 1817673989040 := by decide +kernel
theorem e1_b4 : sumL (fun i => e1t (39 + i)) 11 ≤ 2094469944840 := by decide +kernel
theorem e1_b5 : sumL (fun i => e1t (50 + i)) 11 ≤ 1890792032640 := by decide +kernel
theorem e2_b1 : sumL (fun i => e2t (6 + i)) 11 ≤ 1305608216653440 := by decide +kernel
theorem e2_b2 : sumL (fun i => e2t (17 + i)) 11 ≤ 5881461078888990 := by decide +kernel
theorem e2_b3 : sumL (fun i => e2t (28 + i)) 11 ≤ 6045020499896490 := by decide +kernel
theorem e2_b4 : sumL (fun i => e2t (39 + i)) 11 ≤ 9221485678857270 := by decide +kernel
theorem e2_b5 : sumL (fun i => e2t (50 + i)) 11 ≤ 8643318795747300 := by decide +kernel

theorem blocks_sum (g : ℕ → ℤ) (v1 v2 v3 v4 v5 : ℤ)
    (h1 : sumL (fun i => g (6 + i)) 11 ≤ v1) (h2 : sumL (fun i => g (17 + i)) 11 ≤ v2)
    (h3 : sumL (fun i => g (28 + i)) 11 ≤ v3) (h4 : sumL (fun i => g (39 + i)) 11 ≤ v4)
    (h5 : sumL (fun i => g (50 + i)) 11 ≤ v5) :
    ∑ h ∈ Icc 6 60, g h ≤ v1 + v2 + v3 + v4 + v5 := by
  have e : ∀ a, sumL (fun i => g (a + i)) 11 = ∑ h ∈ Ico a (a + 11), g h := by
    intro a
    rw [sumL_eq, Finset.sum_Ico_eq_sum_range]
    simp
  rw [e] at h1 h2 h3 h4 h5
  have hI : Icc 6 60 = Ico 6 61 := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, ← Finset.sum_Ico_consecutive g (show 6 ≤ 17 by norm_num) (show 17 ≤ 61 by norm_num),
    ← Finset.sum_Ico_consecutive g (show 17 ≤ 28 by norm_num) (show 28 ≤ 61 by norm_num),
    ← Finset.sum_Ico_consecutive g (show 28 ≤ 39 by norm_num) (show 39 ≤ 61 by norm_num),
    ← Finset.sum_Ico_consecutive g (show 39 ≤ 50 by norm_num) (show 50 ≤ 61 by norm_num)]
  norm_num at h1 h2 h3 h4 h5
  linarith

/-! ### rational bounds for `log h` -/

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 42000000

def lgl (k : ℕ) : ℚ := 2 * ∑ i ∈ range 6, (1 / (2 * (k : ℚ) + 3)) ^ (2 * i + 1) / (2 * i + 1)
def lge (k : ℕ) : ℚ := 2 * (1 / (2 * (k : ℚ) + 3)) ^ 13 / (1 - 1 / (2 * (k : ℚ) + 3))
def LoQ (n : ℕ) : ℚ := ∑ k ∈ range n, lgl k
def ErQ (n : ℕ) : ℚ := ∑ k ∈ range n, lge k
def loh (h : ℕ) : ℚ := LoQ (h - 1) - ErQ (h - 1)
def hih (h : ℕ) : ℚ := LoQ (h - 1) + ErQ (h - 1)
def Smin : ℚ := ∑ h ∈ Icc 6 60, min (cc h * loh h) (cc h * hih h)
def Smax : ℚ := ∑ h ∈ Icc 6 60, max (cc h * loh h) (cc h * hih h)

theorem num_up : 535 / 540006 + 882000 / 540006 ^ 2 - Smin ≤ (99808 : ℚ) / 100000 := by
  unfold Smin cc loh hih LoQ ErQ lgl lge
  decide +kernel

theorem num_lo : (979 : ℚ) / 1000 ≤ -Smax - 535 / 40000 - 882000 / 40000 ^ 2 := by
  unfold Smax cc loh hih LoQ ErQ lgl lge
  decide +kernel

theorem lgl_bounds (k : ℕ) :
    (lgl k : ℝ) - (lge k : ℝ) ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
    Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ (lgl k : ℝ) + (lge k : ℝ) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hy0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 3) := by positivity
  have hy1 : 1 / (2 * (k : ℝ) + 3) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h := log_ratio_bound (1 / (2 * (k : ℝ) + 3)) hy0 hy1 6
  have e : (1 + 1 / (2 * (k : ℝ) + 3)) / (1 - 1 / (2 * (k : ℝ) + 3)) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have a1 : 1 + 1 / (2 * (k : ℝ) + 3) = (2 * k + 4) / (2 * k + 3) := by field_simp; ring
    have a2 : 1 - 1 / (2 * (k : ℝ) + 3) = (2 * k + 2) / (2 * k + 3) := by field_simp; ring
    rw [a1, a2, div_div_div_cancel_right₀ h3, div_eq_div_iff h4 h1]
    ring
  rw [e] at h
  have hl : (lgl k : ℝ) = 2 * ∑ i ∈ range 6, (1 / (2 * (k : ℝ) + 3)) ^ (2 * i + 1) / (2 * i + 1) := by
    unfold lgl; push_cast; rfl
  have he : (lge k : ℝ) = 2 * (1 / (2 * (k : ℝ) + 3)) ^ (2 * 6 + 1) / (1 - 1 / (2 * (k : ℝ) + 3)) := by
    unfold lge; push_cast; rfl
  rw [hl, he]
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

theorem log_bounds (n : ℕ) :
    (LoQ n : ℝ) - (ErQ n : ℝ) ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ (LoQ n : ℝ) + (ErQ n : ℝ) := by
  induction n with
  | zero => simp [LoQ, ErQ]
  | succ n ih =>
    have hb := lgl_bounds n
    have e : Real.log (((n + 1 : ℕ) : ℝ) + 1) = Real.log ((n : ℝ) + 1) + Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hL : (LoQ (n + 1) : ℝ) = (LoQ n : ℝ) + (lgl n : ℝ) := by
      unfold LoQ; rw [Finset.sum_range_succ]; push_cast; rfl
    have hE : (ErQ (n + 1) : ℝ) = (ErQ n : ℝ) + (lge n : ℝ) := by
      unfold ErQ; rw [Finset.sum_range_succ]; push_cast; rfl
    rw [e, hL, hE]
    constructor <;> linarith [ih.1, ih.2, hb.1, hb.2]

theorem log_h_bounds (h : ℕ) (hh : 1 ≤ h) :
    (loh h : ℝ) ≤ Real.log h ∧ Real.log h ≤ (hih h : ℝ) := by
  have := log_bounds (h - 1)
  have e : (((h - 1 : ℕ) : ℝ) + 1) = (h : ℝ) := by
    rw [Nat.cast_sub hh]; push_cast; ring
  rw [e] at this
  unfold loh hih
  push_cast
  exact ⟨by linarith [this.1], this.2⟩

theorem min_max_bound (c lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

theorem sum_log_bounds :
    (Smin : ℝ) ≤ ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ∧
    ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ≤ (Smax : ℝ) := by
  constructor
  · unfold Smin
    push_cast
    apply Finset.sum_le_sum
    intro h hh
    have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
    have := log_h_bounds h hh1
    exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).1
  · unfold Smax
    push_cast
    apply Finset.sum_le_sum
    intro h hh
    have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
    have := log_h_bounds h hh1
    exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).2

/-! ### hz and the hypotheses of the general lemma for table 1 -/

theorem rangeVal_zero (l : List (Nat × Nat × Nat)) (s : Nat) (h : ∀ e ∈ l, e.2.1 < s) :
    rangeVal l s = 0 := by
  unfold rangeVal
  have : ∀ acc, l.foldl (fun acc e => if e.1 ≤ s ∧ s ≤ e.2.1 then e.2.2 else acc) acc = acc := by
    induction l with
    | nil => intro acc; rfl
    | cons e l ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 : ¬ (e.1 ≤ s ∧ s ≤ e.2.1) := by
        have := h e (List.mem_cons_self ..)
        omega
      simp only [h1, ↓reduceIte]
      exact ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) acc
  exact this 0

theorem rows_end : ∀ g < 421, ∀ e ∈ rowOf g, e.2.1 < 60 := by decide +kernel

theorem Wq_zero (k s : ℕ) (hs : 60 ≤ s) : Wq (Nat.gcd (1 * k) 420) s = 0 := by
  have hg : Nat.gcd (1 * k) 420 < 421 := by
    have := Nat.gcd_le_right (m := 1 * k) (n := 420) (by norm_num)
    omega
  have : W (Nat.gcd (1 * k) 420) s = 0 := by
    unfold W
    apply rangeVal_zero
    intro e he
    have := rows_end _ hg e he
    omega
  unfold Wq
  rw [this]; simp

def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 42000000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 42000000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 42000000)

theorem bridge_h (h : ℕ) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 Wq 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 Wq 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 Wq 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq 6 420 Wq 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => Dq 6 420 Wq 1 h k) (Dq_eq h) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

theorem E1_le : (∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) * (BB h + |cc h| / 2) : ℚ) ≤ 535 := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 42000000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div, div_le_iff₀ (by norm_num)]
  have := blocks_sum e1t _ _ _ _ _ e1_b1 e1_b2 e1_b3 e1_b4 e1_b5
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (1629088179600 + 1994329793400 + 1817673989040 + 2094469944840 + 1890792032640 : ℤ) := by
    exact_mod_cast this
  push_cast at h2
  linarith

theorem E2_le : (∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) : ℚ) ≤ 882000 := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 42000000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div, div_le_iff₀ (by norm_num)]
  have := blocks_sum e2t _ _ _ _ _ e2_b1 e2_b2 e2_b3 e2_b4 e2_b5
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (1305608216653440 + 5881461078888990 + 6045020499896490 + 9221485678857270 + 8643318795747300 : ℤ) := by
    exact_mod_cast this
  push_cast at h2
  linarith

/-! ### the two-sided estimate for table 1 and the two targets

`sharp_tail_rcF` is `R5SharpTailA.sharp_tail_rcF` (the old file took it as a premise); only `rcF` and `Dq` are used.
-/

theorem table1_abs
    (t : ℕ) (ht : 240 ≤ t) :
    |((rcF 6 420 Wq 1 t : ℚ) : ℝ) + ∑ h ∈ Icc 6 60, ((cc h : ℚ) : ℝ) * Real.log h| ≤
      535 / (t : ℝ) + 882000 / (t : ℝ) ^ 2 := by
  have H := R5SharpTailA.sharp_tail_rcF 6 420 60 1 Wq (by norm_num) (by norm_num) (fun k s hs => Wq_zero k s hs)
    cc mm BB RR (fun h _ => (bridge_h h).1) (fun h _ => (bridge_h h).2.1)
    (fun h _ => (bridge_h h).2.2.1) (fun h _ => (bridge_h h).2.2.2) t (by omega) (by omega)
  have h1 : ((∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) * (BB h + |cc h| / 2) : ℚ) : ℝ) ≤ 535 := by
    exact_mod_cast E1_le
  have h2 : ((∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) : ℚ) : ℝ) ≤ 882000 := by
    exact_mod_cast E2_le
  have htr : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  refine H.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right h1 htr.le
  · exact div_le_div_of_nonneg_right h2 (by positivity)

theorem F1_upper
    (t : ℕ) (ht : 540006 ≤ t) : rcF 6 420 Wq 1 t ≤ 99808 / 100000 := by
  have habs := table1_abs t (by omega)
  have hS := (sum_log_bounds).1
  have hnum : ((535 / 540006 + 882000 / 540006 ^ 2 - Smin : ℚ) : ℝ) ≤ ((99808 / 100000 : ℚ) : ℝ) := by
    exact_mod_cast num_up
  push_cast at hnum
  have htr : (540006 : ℝ) ≤ t := by exact_mod_cast ht
  have a1 : 535 / (t : ℝ) ≤ 535 / 540006 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : 882000 / (t : ℝ) ^ 2 ≤ 882000 / 540006 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have := (abs_le.mp habs).2
  have hF : ((rcF 6 420 Wq 1 t : ℚ) : ℝ) ≤ ((99808 / 100000 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF

theorem F1_lower
    (t : ℕ) (ht : 40000 ≤ t) : 979 / 1000 ≤ rcF 6 420 Wq 1 t := by
  have habs := table1_abs t (by omega)
  have hS := (sum_log_bounds).2
  have hnum : (((979 : ℚ) / 1000 : ℚ) : ℝ) ≤ ((-Smax - 535 / 40000 - 882000 / 40000 ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast num_lo
  push_cast at hnum
  have htr : (40000 : ℝ) ≤ t := by exact_mod_cast ht
  have a1 : 535 / (t : ℝ) ≤ 535 / 40000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : 882000 / (t : ℝ) ^ 2 ≤ 882000 / 40000 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have := (abs_le.mp habs).1
  have hF : (((979 : ℚ) / 1000 : ℚ) : ℝ) ≤ ((rcF 6 420 Wq 1 t : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF

end R5SharpTailB

/-- upper bound of `F_1` of table 1 (old `F1_upper` of parts/SharpTailB.lean, premise `sharp_tail_rcF` now proved by R5SharpTailA) -/
theorem F1_upper (t : ℕ) (ht : 540006 ≤ t) : rcF 6 420 Wq 1 t ≤ 99808 / 100000 :=
  R5SharpTailB.F1_upper t ht

/-- lower bound of `F_1` of table 1 (old `F1_lower`) -/
theorem F1_lower (t : ℕ) (ht : 40000 ≤ t) : 979 / 1000 ≤ rcF 6 420 Wq 1 t :=
  R5SharpTailB.F1_lower t ht
