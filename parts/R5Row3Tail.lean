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
import parts.R5T3Frame

/-!
# R5Row3Tail (task t81, package P3 part 1), module `parts.r5p3a.R5Row3Tail`   imports R5Rc, R5TailCheck, R5T3Frame (+ Mathlib)

Text of parts/Row3Tail.lean without its copies: the sharp tail (odd_series .. sharp_tail_rcF, `Dq`) is `R5TC.*` of R5TailCheck, the data / `W3` / `W3s` / `W3b` come from
R5T3Frame, `rcF` from R5Rc.  EXPORTS (root names, statement text unchanged): `row3_split`, `row3_band_nonneg`, `row3_small_upper`, `row3_small_lower`, `row3_F1_lower`.
Everything else is in namespace `R5Row3Tail` (pass1 pass2 bridge r3Wn Dn sumL Cn Tn Bn Rn e1t e2t cc BB RR mm lrl lre incLo incHi LoQ HiQ loh hih Smin Smax row3_abs ...).
Old header of Row3Tail:
# Row3Tail (t19): table 3, d = 1: two-sided bound for the small part of F_1, and F_1 >= 951/1000.

Compiles alone (Mathlib only).  PROVED, with `W3 g t = rt3W g t / 100000` (data of parts/RelaxedTable3.lean),
`W3s` = W3 cut to t <= 60, `W3b` = the rest, `rcF` as in parts/RelaxedCover.lean:
 * `row3_split`        : rcF 6 420 W3 1 t = rcF 6 420 W3s 1 t + rcF 6 420 W3b 1 t
 * `row3_band_nonneg`  : 0 <= rcF 6 420 W3b 1 t
 * `row3_small_upper`  : 25200 <= t -> rcF 6 420 W3s 1 t <= 99336/100000 + 400/t
 * `row3_small_lower`  : 25200 <= t -> 99335/100000 - 400/t <= rcF 6 420 W3s 1 t
 * `row3_F1_lower`     : 25200 <= t -> 951/1000 <= rcF 6 420 W3 1 t

METHOD.  `sharp_tail_rcF` (copied from parts/SharpTailA.lean) with q = 6, P = 420, Hm = 60, d = 1, table W3s:
55 step ends h = 6..60.  Loops `pass1`, `pass2`, `bridge` as in parts/SharpTailB.lean; log bounds as in
parts/t2costtail/Row2CostTail.lean.  Numbers: L = 0.9933572407, E1 = 365.33, E2 = 630310; used E1 <= 366,
E2 <= 631000 (so E1/t + E2/t^2 <= 400/t).  Kernel sums run in blocks of 11 values of h.
NOT here: the tail bound for the whole table (423 step ends).
-/

open Finset

theorem row3_split (t : ℕ) : rcF 6 420 W3 1 t = rcF 6 420 W3s 1 t + rcF 6 420 W3b 1 t := by
  unfold rcF
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold W3s W3b
  split_ifs <;> simp

theorem row3_band_nonneg (t : ℕ) : 0 ≤ rcF 6 420 W3b 1 t := by
  unfold rcF
  apply Finset.sum_nonneg
  intro j _
  apply div_nonneg _ (Nat.cast_nonneg j)
  unfold W3b W3
  split_ifs
  · exact le_rfl
  · positivity


namespace R5Row3Tail

/-! ### loops over one period, with soundness (as in parts/SharpTailB.lean) -/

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

/-! ### table 3, small part: integer step weights and numeric bounds -/

def r3Wn (g s : ℕ) : ℕ := if s ≤ 60 then rt3W g s else 0

def Dn (h k : ℕ) : ℤ :=
  (r3Wn (Nat.gcd k 420) h : ℤ) - (if 6 < h then (r3Wn (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem W3s_eq (g s : ℕ) : W3s g s = (r3Wn g s : ℚ) / 100000 := by
  unfold W3s W3 r3Wn
  split_ifs <;> simp

theorem Dq_eq (h k : ℕ) : R5TC.Dq 6 420 W3s 1 h k = (Dn h k : ℚ) / 100000 := by
  unfold R5TC.Dq Dn
  rw [one_mul, W3s_eq, W3s_eq]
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

theorem e1_b1 : sumL (fun i => e1t (6 + i)) 11 ≤ 1215847460520 := by decide +kernel
theorem e1_b2 : sumL (fun i => e1t (17 + i)) 11 ≤ 771623624520 := by decide +kernel
theorem e1_b3 : sumL (fun i => e1t (28 + i)) 11 ≤ 1311343472880 := by decide +kernel
theorem e1_b4 : sumL (fun i => e1t (39 + i)) 11 ≤ 1665711890640 := by decide +kernel
theorem e1_b5 : sumL (fun i => e1t (50 + i)) 11 ≤ 1479725513280 := by decide +kernel
theorem e2_b1 : sumL (fun i => e2t (6 + i)) 11 ≤ 456104919024195 := by decide +kernel
theorem e2_b2 : sumL (fun i => e2t (17 + i)) 11 ≤ 1265561032986075 := by decide +kernel
theorem e2_b3 : sumL (fun i => e2t (28 + i)) 11 ≤ 3731329788354210 := by decide +kernel
theorem e2_b4 : sumL (fun i => e2t (39 + i)) 11 ≤ 8765520863875230 := by decide +kernel
theorem e2_b5 : sumL (fun i => e2t (50 + i)) 11 ≤ 8018805057829230 := by decide +kernel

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

/-! ### hypotheses of the tail lemma for W3s -/

theorem r3_w60 : ∀ g < 421, rt3W g 60 = 0 := by decide +kernel

theorem W3s_zero (k s : ℕ) (hs : 60 ≤ s) : W3s (Nat.gcd (1 * k) 420) s = 0 := by
  have hg : Nat.gcd (1 * k) 420 < 421 := by
    have := Nat.gcd_le_right (m := 1 * k) (n := 420) (by norm_num)
    omega
  rw [W3s_eq]
  unfold r3Wn
  split_ifs with h
  · have e : s = 60 := by omega
    rw [e, r3_w60 _ hg]; simp
  · simp

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 42000000
def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 42000000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 42000000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 42000000)

theorem bridge_h (h : ℕ) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, R5TC.Dq 6 420 W3s 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (R5TC.Dq 6 420 W3s 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (R5TC.Dq 6 420 W3s 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (R5TC.Dq 6 420 W3s 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => R5TC.Dq 6 420 W3s 1 h k) (Dq_eq h) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

theorem E1_le : (∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) * (BB h + |cc h| / 2) : ℚ) ≤ 366 := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 42000000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div, div_le_iff₀ (by norm_num)]
  have := blocks_sum e1t _ _ _ _ _ e1_b1 e1_b2 e1_b3 e1_b4 e1_b5
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (1215847460520 + 771623624520 + 1311343472880 + 1665711890640 + 1479725513280 : ℤ) := by
    exact_mod_cast this
  push_cast at h2
  linarith

theorem E2_le : (∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) : ℚ) ≤ 631000 := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 42000000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div, div_le_iff₀ (by norm_num)]
  have := blocks_sum e2t _ _ _ _ _ e2_b1 e2_b2 e2_b3 e2_b4 e2_b5
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (456104919024195 + 1265561032986075 + 3731329788354210 + 8765520863875230 + 8018805057829230 : ℤ) := by
    exact_mod_cast this
  push_cast at h2
  linarith

/-! ### rational bounds for `log h` (8 odd-series terms per step, as in parts/t2costtail/Row2CostTail.lean) -/

def lrl (a b : ℕ) : ℚ := 2 * ∑ i ∈ range 8, (((b : ℚ) - a) / (b + a)) ^ (2 * i + 1) / (2 * i + 1)
def lre (a b : ℕ) : ℚ := 2 * (((b : ℚ) - a) / (b + a)) ^ 17 / (1 - ((b : ℚ) - a) / (b + a))
def incLo (a b : ℕ) : ℚ := ((⌊(lrl a b - lre a b) * 10 ^ 15⌋ : ℤ) : ℚ) / 10 ^ 15
def incHi (a b : ℕ) : ℚ := ((⌈(lrl a b + lre a b) * 10 ^ 15⌉ : ℤ) : ℚ) / 10 ^ 15

theorem inc_bounds (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    (incLo a b : ℝ) ≤ Real.log ((b : ℝ) / a) ∧ Real.log ((b : ℝ) / a) ≤ (incHi a b : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbR : (0 : ℝ) < b := by linarith
  have hy0 : (0 : ℝ) ≤ ((b : ℝ) - a) / (b + a) := by
    apply div_nonneg <;> linarith
  have hy1 : ((b : ℝ) - a) / (b + a) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h := R5TC.log_ratio_bound (((b : ℝ) - a) / (b + a)) hy0 hy1 8
  have e : (1 + ((b : ℝ) - a) / (b + a)) / (1 - ((b : ℝ) - a) / (b + a)) = (b : ℝ) / a := by
    have h3 : ((b : ℝ) + a) ≠ 0 := by linarith
    have a1 : 1 + ((b : ℝ) - a) / (b + a) = (2 * b) / (b + a) := by field_simp; ring
    have a2 : 1 - ((b : ℝ) - a) / (b + a) = (2 * a) / (b + a) := by field_simp; ring
    rw [a1, a2, div_div_div_cancel_right₀ h3]
    field_simp
  rw [e] at h
  have hl : (lrl a b : ℝ) = 2 * ∑ i ∈ range 8, (((b : ℝ) - a) / (b + a)) ^ (2 * i + 1) / (2 * i + 1) := by
    unfold lrl; push_cast; rfl
  have he : (lre a b : ℝ) = 2 * (((b : ℝ) - a) / (b + a)) ^ (2 * 8 + 1) / (1 - ((b : ℝ) - a) / (b + a)) := by
    unfold lre; push_cast; rfl
  have h1 : (incLo a b : ℝ) ≤ (lrl a b : ℝ) - (lre a b : ℝ) := by
    have : incLo a b ≤ lrl a b - lre a b := by
      unfold incLo
      rw [div_le_iff₀ (by norm_num)]
      have := Int.floor_le ((lrl a b - lre a b) * 10 ^ 15)
      linarith
    exact_mod_cast this
  have h2 : (lrl a b : ℝ) + (lre a b : ℝ) ≤ (incHi a b : ℝ) := by
    have : lrl a b + lre a b ≤ incHi a b := by
      unfold incHi
      rw [le_div_iff₀ (by norm_num)]
      have := Int.le_ceil ((lrl a b + lre a b) * 10 ^ 15)
      linarith
    exact_mod_cast this
  rw [← hl, ← he] at h
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

def LoQ (n : ℕ) : ℚ := ∑ k ∈ range n, incLo (k + 1) (k + 2)
def HiQ (n : ℕ) : ℚ := ∑ k ∈ range n, incHi (k + 1) (k + 2)

theorem log_bounds (n : ℕ) :
    (LoQ n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) ∧ Real.log ((n + 1 : ℕ) : ℝ) ≤ (HiQ n : ℝ) := by
  induction n with
  | zero => simp [LoQ, HiQ]
  | succ n ih =>
    have hb := inc_bounds (n + 1) (n + 2) (by omega) (by omega)
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have e : Real.log ((n + 1 + 1 : ℕ) : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) + Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.log_mul h1.ne' (div_pos h2 h1).ne']
      congr 1
      field_simp
    have hL : (LoQ (n + 1) : ℝ) = (LoQ n : ℝ) + (incLo (n + 1) (n + 2) : ℝ) := by
      unfold LoQ; rw [Finset.sum_range_succ]; push_cast; rfl
    have hH : (HiQ (n + 1) : ℝ) = (HiQ n : ℝ) + (incHi (n + 1) (n + 2) : ℝ) := by
      unfold HiQ; rw [Finset.sum_range_succ]; push_cast; rfl
    rw [e, hL, hH]
    constructor <;> linarith [ih.1, ih.2, hb.1, hb.2]

def loh (h : ℕ) : ℚ := LoQ (h - 1)
def hih (h : ℕ) : ℚ := HiQ (h - 1)

theorem log_h_bounds (h : ℕ) (hh : 1 ≤ h) :
    (loh h : ℝ) ≤ Real.log h ∧ Real.log h ≤ (hih h : ℝ) := by
  have := log_bounds (h - 1)
  rw [show h - 1 + 1 = h by omega] at this
  exact this

theorem min_max_bound (c lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

def Smin : ℚ := ∑ h ∈ Icc 6 60, min (cc h * loh h) (cc h * hih h)
def Smax : ℚ := ∑ h ∈ Icc 6 60, max (cc h * loh h) (cc h * hih h)

theorem num_up : -(99336 / 100000 : ℚ) ≤ Smin := by
  unfold Smin cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

theorem num_lo : Smax ≤ -(99335 / 100000 : ℚ) := by
  unfold Smax cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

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

/-! ### the two-sided estimate and the targets -/


theorem row3_abs (t : ℕ) (ht : 25200 ≤ t) :
    |((rcF 6 420 W3s 1 t : ℚ) : ℝ) + ∑ h ∈ Icc 6 60, ((cc h : ℚ) : ℝ) * Real.log h| ≤
      400 / (t : ℝ) := by
  have H := R5TC.sharp_tail_rcF 6 420 60 1 W3s (by norm_num) (by norm_num) (fun k s hs => W3s_zero k s hs)
    cc mm BB RR (fun h _ => (bridge_h h).1) (fun h _ => (bridge_h h).2.1)
    (fun h _ => (bridge_h h).2.2.1) (fun h _ => (bridge_h h).2.2.2) t (by omega) (by omega)
  have h1 : ((∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) * (BB h + |cc h| / 2) : ℚ) : ℝ) ≤ 366 := by
    exact_mod_cast E1_le
  have h2 : ((∑ h ∈ Icc 6 60, ((h : ℕ) : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) : ℚ) : ℝ) ≤ 631000 := by
    exact_mod_cast E2_le
  have htr : (25200 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h3 : (631000 : ℝ) / (t : ℝ) ^ 2 ≤ 34 / (t : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith [mul_nonneg ht0.le (show (0 : ℝ) ≤ 34 * t - 631000 by linarith)]
  have h4 : (366 : ℝ) / t + 34 / t = 400 / t := by ring
  refine H.trans ?_
  rw [← h4]
  refine add_le_add (div_le_div_of_nonneg_right h1 ht0.le) (le_trans ?_ h3)
  exact div_le_div_of_nonneg_right h2 (by positivity)


end R5Row3Tail

theorem row3_small_upper : ∀ t : ℕ, 25200 ≤ t → rcF 6 420 W3s 1 t ≤ 99336 / 100000 + 400 / (t : ℚ) := by
  intro t ht
  have habs := (abs_le.mp (R5Row3Tail.row3_abs t ht)).2
  have hS := (R5Row3Tail.sum_log_bounds).1
  have hn : ((-(99336 / 100000 : ℚ) : ℚ) : ℝ) ≤ (R5Row3Tail.Smin : ℝ) := by exact_mod_cast R5Row3Tail.num_up
  push_cast at hn
  have hF : ((rcF 6 420 W3s 1 t : ℚ) : ℝ) ≤ ((99336 / 100000 + 400 / (t : ℚ) : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF

theorem row3_small_lower : ∀ t : ℕ, 25200 ≤ t → 99335 / 100000 - 400 / (t : ℚ) ≤ rcF 6 420 W3s 1 t := by
  intro t ht
  have habs := (abs_le.mp (R5Row3Tail.row3_abs t ht)).1
  have hS := (R5Row3Tail.sum_log_bounds).2
  have hn : (R5Row3Tail.Smax : ℝ) ≤ ((-(99335 / 100000 : ℚ) : ℚ) : ℝ) := by exact_mod_cast R5Row3Tail.num_lo
  push_cast at hn
  have hF : ((99335 / 100000 - 400 / (t : ℚ) : ℚ) : ℝ) ≤ ((rcF 6 420 W3s 1 t : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF

theorem row3_F1_lower : ∀ t : ℕ, 25200 ≤ t → 951 / 1000 ≤ rcF 6 420 W3 1 t := by
  intro t ht
  have h1 := row3_small_lower t ht
  have h2 := row3_band_nonneg t
  have htq : (25200 : ℚ) ≤ t := by exact_mod_cast ht
  have h3 : 400 / (t : ℚ) ≤ 400 / 25200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) htq
  have h4 : (951 : ℚ) / 1000 ≤ 99335 / 100000 - 400 / 25200 := by norm_num
  rw [row3_split t]
  linarith
