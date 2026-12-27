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
import Mathlib.Data.Nat.Cast.Order.Basic
import parts.R5Rc
import parts.R5TailCheck
import parts.R5T2Frame

/-!
# R5T2CostTail (task t83, package P2 part 1), module `parts.r5p2a.R5T2CostTail`   imports R5Rc, R5TailCheck, R5T2Frame (+ Mathlib)

Row 2 cost tail: `row2_cost_tail (n : ℕ) (hn : 180001 ≤ n) : rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000` (root, old statement text, no hypotheses).
Text: parts/t2costtail/Row2CostTail.lean.  NOT copied any more: the general sharp tail lemma and the log / Abel lemmas (old lines 1-775 = `R5TC.sharp_tail_rcF`,
`R5TC.Dq`, `R5TC.log_ratio_bound` ... of R5TailCheck, text checked identical), the data and `W2`, `rt2RangeVal_big`, `mem_divs` (R5T2Frame).  Kept here, in namespace `R5T2Tail`:
the loops `pass1 pass2 bridge` (old l.777-875, denominator 10000), the band facts (`bv_mono band_* bv_step hz2`), the integer numerators and the log chain `nodes ...`.
-/

namespace R5T2Tail

open Finset R5T2
open R5TC (Dq sharp_tail_rcF log_ratio_bound)

/-! ### loops over one period, with soundness (copied from parts/SharpTailB.lean, denominator 10000) -/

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

theorem bridge (D : ℕ → ℤ) (d : ℕ → ℚ) (hd : ∀ k, d k = (D k : ℚ) / 10000) (C T mB mR : ℤ)
    (hC : C = ∑ j ∈ range 420, D (j + 1))
    (hT : T = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D (j + 1) - C))
    (hB : ∀ x < 420, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ mB)
    (hR : ∀ x < 420, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ mR) :
    ((C : ℚ) / 4200000) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, d k ∧
    ((T : ℚ) / (420 * 4200000)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 4200000) ∧
    (∀ x < 420, |(∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 4200000)) - (T : ℚ) / (420 * 4200000)| ≤
      (mB : ℚ) / (420 * 4200000)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 4200000)) -
      (T : ℚ) / (420 * 4200000))| ≤ (mR : ℚ) / (420 * 4200000)) := by
  have e1 : ∀ j, d (j + 1) - (C : ℚ) / 4200000 = ((420 * D (j + 1) - C : ℤ) : ℚ) / 4200000 := by
    intro j; rw [hd]; push_cast; ring
  have es : ∀ x, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 4200000) =
      ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 4200000 := by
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
    have : ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 4200000 - (T : ℚ) / (420 * 4200000) =
        ((420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T : ℤ) : ℚ) / (420 * 4200000) := by
      push_cast; field_simp
    rw [← hT, this, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420 * 4200000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have := hB x hx
    exact_mod_cast this
  · intro x hx
    have : ∀ j, (∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 4200000)) - (T : ℚ) / (420 * 4200000) =
        ((420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T : ℤ) : ℚ) / (420 * 4200000) := by
      intro j
      rw [es (j + 1)]
      push_cast; field_simp
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℚ) < 420 * 4200000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Int.cast_sum, ← Int.cast_abs]
    exact_mod_cast hR x hx



theorem rt2_row_small : ∀ g ∈ rt2Divs, ∀ e ∈ rt2RowOf g, e.2.1 < 60 := by decide +kernel

theorem bv_mono (l : List (Nat × Nat)) (acc s s' : ℕ) (h : ∀ e ∈ l, e.1 ≤ s') (hs : s' ≤ s) :
    rt2BandVal l s acc = rt2BandVal l s' acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 := h (b, v) (List.mem_cons_self ..)
    simp only at h1
    unfold rt2BandVal
    rw [if_pos h1, if_pos (by omega)]
    exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))

theorem band_end : rt2BandVal rt2Band 6000 0 = 0 := by decide +kernel
theorem band_le : ∀ e ∈ rt2Band, e.1 ≤ 6000 := by decide +kernel

theorem band_big (s : ℕ) (hs : 6000 ≤ s) : rt2BandVal rt2Band s 0 = 0 := by
  rw [bv_mono rt2Band 0 s 6000 band_le hs]; exact band_end

/-- the band value does not change from `t - 1` to `t` unless `t` is a band point. -/
theorem bv_step (l : List (Nat × Nat)) (acc t : ℕ) (ht : 1 ≤ t) (h : ∀ e ∈ l, e.1 ≠ t) :
    rt2BandVal l t acc = rt2BandVal l (t - 1) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 := h (b, v) (List.mem_cons_self ..)
    simp only at h1
    unfold rt2BandVal
    by_cases hb : b ≤ t - 1
    · rw [if_pos hb, if_pos (by omega)]
      exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))
    · rw [if_neg hb, if_neg (by omega)]

theorem hz2 (k s : ℕ) (hs : 6000 ≤ s) : W2 (Nat.gcd (1 * k) 420) s = 0 := by
  have hg : Nat.gcd (1 * k) 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold W2 rt2W
  by_cases h1 : Nat.gcd (1 * k) 420 = 1 ∧ 60 ≤ s
  · rw [if_pos h1, band_big s hs]; simp
  · rw [if_neg h1]
    have h2 : 60 ≤ s := by omega
    rw [rt2RangeVal_big _ (rt2_row_small _ (mem_divs _ hg)) s h2]; simp

/-! ### the step ends: `6 ≤ h ≤ 60` and the band points -/

def bandKeys : List ℕ := rt2Band.map (·.1)

theorem bk_range : ∀ h ∈ bandKeys, 1200 ≤ h ∧ h ≤ 6000 := by decide +kernel
theorem bk_nodup : bandKeys.Nodup := by decide +kernel

def bk1 : List ℕ := [1200, 1248, 1297, 1348, 1401, 1457, 1515, 1575, 1638, 1703, 1771]
def bk2 : List ℕ := [1841, 1914, 1990, 2069, 2151, 2237, 2326, 2419, 2515, 2615, 2719]
def bk3 : List ℕ := [2827, 2940, 3057, 3179, 3306, 3438, 3575, 3718, 3866, 4020, 4180]
def bk4 : List ℕ := [4347, 4520, 4700, 4888, 5083, 5286, 5497, 5716, 5944, 6000]
theorem bk_eq : bandKeys = bk1 ++ bk2 ++ bk3 ++ bk4 := by decide +kernel

theorem Dq_zero (h : ℕ) (h1 : 61 ≤ h) (hn : h ∉ bandKeys) (k : ℕ) : Dq 6 420 W2 1 h k = 0 := by
  have hg : Nat.gcd (1 * k) 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold Dq
  rw [if_pos (by omega)]
  have e : rt2W (Nat.gcd (1 * k) 420) h = rt2W (Nat.gcd (1 * k) 420) (h - 1) := by
    unfold rt2W
    by_cases hg1 : Nat.gcd (1 * k) 420 = 1
    · rw [if_pos ⟨hg1, by omega⟩, if_pos ⟨hg1, by omega⟩]
      apply bv_step _ _ _ (by omega)
      intro e he heq
      apply hn
      unfold bandKeys
      exact List.mem_map.2 ⟨e, he, heq⟩
    · rw [if_neg (by tauto), if_neg (by tauto)]
      rw [rt2RangeVal_big _ (rt2_row_small _ (mem_divs _ hg)) h (by omega),
        rt2RangeVal_big _ (rt2_row_small _ (mem_divs _ hg)) (h - 1) (by omega)]
  have e2 : W2 (Nat.gcd (1 * k) 420) h = W2 (Nat.gcd (1 * k) 420) (h - 1) := by
    unfold W2; rw [e]
  rw [e2]; ring

/-! ### integer numerators of the step weights and the loop results (denominator 10000) -/

def Dn (h k : ℕ) : ℤ :=
  (rt2W (Nat.gcd k 420) h : ℤ) - (if 6 < h then (rt2W (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k : ℕ) : Dq 6 420 W2 1 h k = (Dn h k : ℚ) / 10000 := by
  unfold Dq Dn W2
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

theorem e1s_1 : sumL (fun i => e1t (6 + i)) 11 ≤ 158900262360 := by decide +kernel
theorem e1s_2 : sumL (fun i => e1t (17 + i)) 11 ≤ 104747480880 := by decide +kernel
theorem e1s_3 : sumL (fun i => e1t (28 + i)) 11 ≤ 121273587960 := by decide +kernel
theorem e1s_4 : sumL (fun i => e1t (39 + i)) 11 ≤ 191128560000 := by decide +kernel
theorem e1s_5 : sumL (fun i => e1t (50 + i)) 11 ≤ 207580365720 := by decide +kernel
theorem e2s_1 : sumL (fun i => e2t (6 + i)) 11 ≤ 103962386048115 := by decide +kernel
theorem e2s_2 : sumL (fun i => e2t (17 + i)) 11 ≤ 198477473870130 := by decide +kernel
theorem e2s_3 : sumL (fun i => e2t (28 + i)) 11 ≤ 430593376247790 := by decide +kernel
theorem e2s_4 : sumL (fun i => e2t (39 + i)) 11 ≤ 984672281858160 := by decide +kernel
theorem e2s_5 : sumL (fun i => e2t (50 + i)) 11 ≤ 1400197191815835 := by decide +kernel
theorem e1b_1 : (bk1.map e1t).sum ≤ 140520078720 := by decide +kernel
theorem e1b_2 : (bk2.map e1t).sum ≤ 127827337680 := by decide +kernel
theorem e1b_3 : (bk3.map e1t).sum ≤ 184594611600 := by decide +kernel
theorem e1b_4 : (bk4.map e1t).sum ≤ 240363925200 := by decide +kernel
theorem e2b_1 : (bk1.map e2t).sum ≤ 9308814567534720 := by decide +kernel
theorem e2b_2 : (bk2.map e2t).sum ≤ 13845404032820640 := by decide +kernel
theorem e2b_3 : (bk3.map e2t).sum ≤ 30117485848897440 := by decide +kernel
theorem e2b_4 : (bk4.map e2t).sum ≤ 62700671761832160 := by decide +kernel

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

theorem band_blocks (g : ℕ → ℤ) (v1 v2 v3 v4 : ℤ)
    (h1 : (bk1.map g).sum ≤ v1) (h2 : (bk2.map g).sum ≤ v2)
    (h3 : (bk3.map g).sum ≤ v3) (h4 : (bk4.map g).sum ≤ v4) :
    (bandKeys.map g).sum ≤ v1 + v2 + v3 + v4 := by
  rw [bk_eq]
  simp only [List.map_append, List.sum_append]
  linarith

/-! ### the quantities of the general lemma -/

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 4200000
def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 4200000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 4200000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 4200000)

def cF (h : ℕ) : ℚ := if h ≤ 60 ∨ h ∈ bandKeys then cc h else 0
def mF (h : ℕ) : ℚ := if h ≤ 60 ∨ h ∈ bandKeys then mm h else 0
def BF (h : ℕ) : ℚ := if h ≤ 60 ∨ h ∈ bandKeys then BB h else 0
def RF (h : ℕ) : ℚ := if h ≤ 60 ∨ h ∈ bandKeys then RR h else 0

theorem bridge_h (h : ℕ) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 W2 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 W2 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 W2 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq 6 420 W2 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => Dq 6 420 W2 1 h k) (Dq_eq h) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

theorem inact (h : ℕ) (h6 : 6 ≤ h) (hn : ¬ (h ≤ 60 ∨ h ∈ bandKeys)) : 61 ≤ h ∧ h ∉ bandKeys := by
  constructor
  · omega
  · exact fun hm => hn (Or.inr hm)

theorem E1_E2_sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ h, 6 ≤ h → h ≤ 6000 → ¬ (h ≤ 60 ∨ h ∈ bandKeys) → f h = 0) :
    ∑ h ∈ Icc (6 : ℕ) 6000, f h = ∑ h ∈ Icc 6 60, f h + (bandKeys.map f).sum := by
  have hsub : Icc 6 60 ∪ bandKeys.toFinset ⊆ Icc (6 : ℕ) 6000 := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · rw [mem_Icc] at hx ⊢; omega
    · rw [List.mem_toFinset] at hx
      have := bk_range x hx
      rw [mem_Icc]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_union, List.sum_toFinset f bk_nodup]
    rw [Finset.disjoint_left]
    intro x hx hx2
    rw [mem_Icc] at hx
    rw [List.mem_toFinset] at hx2
    have := bk_range x hx2
    omega
  · intro x hx hnot
    apply hf x (by rw [mem_Icc] at hx; omega) (by rw [mem_Icc] at hx; omega)
    intro hor
    apply hnot
    rw [Finset.mem_union, mem_Icc, List.mem_toFinset]
    rcases hor with h1 | h1
    · left; rw [mem_Icc] at hx; omega
    · right; exact h1

theorem lsum_div (l : List ℕ) (g : ℕ → ℤ) (D : ℚ) :
    (l.map (fun h => (g h : ℚ) / D)).sum = (((l.map g).sum : ℤ) : ℚ) / D := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

theorem E1_le : (∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) * (BF h + |cF h| / 2)) ≤ 8373 / 10 := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 4200000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4200000)]
    push_cast
    field_simp
    ring
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    simp only [BF, cF, if_neg hn, abs_zero]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) * (BF h + |cF h| / 2) =
      ∑ h ∈ Icc 6 60, (e1t h : ℚ) / (420 * 4200000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [BF, cF, if_pos (Or.inl (mem_Icc.1 hh).2)]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) * (BF h + |cF h| / 2))).sum =
      (bandKeys.map (fun h => (e1t h : ℚ) / (420 * 4200000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro h hh
    rw [← key h]
    simp only [BF, cF, if_pos (Or.inr hh)]
  rw [e1, e2, lsum_div, ← Finset.sum_div, ← add_div, div_le_iff₀ (by norm_num)]
  have hs := blocks_sum e1t _ _ _ _ _ e1s_1 e1s_2 e1s_3 e1s_4 e1s_5
  have hb := band_blocks e1t _ _ _ _ e1b_1 e1b_2 e1b_3 e1b_4
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (783630256920 : ℤ) := by exact_mod_cast hs
  generalize (bandKeys.map e1t).sum = sb at hb ⊢
  have h3 : ((sb : ℤ) : ℚ) ≤ (693305953200 : ℤ) := by exact_mod_cast hb
  push_cast at h2 h3
  linarith

theorem E2_le : (∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h)) ≤ 33760000 := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 4200000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4200000)]
    push_cast
    field_simp
    ring
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    simp only [RF, cF, if_neg hn, abs_zero]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) =
      ∑ h ∈ Icc 6 60, (e2t h : ℚ) / (840 * 4200000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [RF, cF, if_pos (Or.inl (mem_Icc.1 hh).2)]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h))).sum =
      (bandKeys.map (fun h => (e2t h : ℚ) / (840 * 4200000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro h hh
    rw [← key h]
    simp only [RF, cF, if_pos (Or.inr hh)]
  rw [e1, e2, lsum_div, ← Finset.sum_div, ← add_div, div_le_iff₀ (by norm_num)]
  have hs := blocks_sum e2t _ _ _ _ _ e2s_1 e2s_2 e2s_3 e2s_4 e2s_5
  have hb := band_blocks e2t _ _ _ _ e2b_1 e2b_2 e2b_3 e2b_4
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (3117902709840030 : ℤ) := by exact_mod_cast hs
  generalize (bandKeys.map e2t).sum = sb at hb ⊢
  have h3 : ((sb : ℤ) : ℚ) ≤ (115972376211084960 : ℤ) := by exact_mod_cast hb
  push_cast at h2 h3
  linarith

/-! ### rational bounds for `log h` along a chain of nodes -/

def nodes : List ℕ :=
  (List.range 60).map (· + 1) ++ [72, 90, 112, 140, 175, 220, 275, 345, 430, 540, 675, 845, 1060] ++ bandKeys

def lrl (a b : ℕ) : ℚ := 2 * ∑ i ∈ range 8, (((b : ℚ) - a) / (b + a)) ^ (2 * i + 1) / (2 * i + 1)
def lre (a b : ℕ) : ℚ := 2 * (((b : ℚ) - a) / (b + a)) ^ 17 / (1 - ((b : ℚ) - a) / (b + a))
def incLo (a b : ℕ) : ℚ := ((⌊(lrl a b - lre a b) * 10 ^ 15⌋ : ℤ) : ℚ) / 10 ^ 15
def incHi (a b : ℕ) : ℚ := ((⌈(lrl a b + lre a b) * 10 ^ 15⌉ : ℤ) : ℚ) / 10 ^ 15
def LoI (i : ℕ) : ℚ := ∑ j ∈ range i, incLo (nodes.getD j 0) (nodes.getD (j + 1) 0)
def HiI (i : ℕ) : ℚ := ∑ j ∈ range i, incHi (nodes.getD j 0) (nodes.getD (j + 1) 0)
def loh (h : ℕ) : ℚ := LoI (nodes.idxOf h)
def hih (h : ℕ) : ℚ := HiI (nodes.idxOf h)

theorem nodes_inc : ∀ i < nodes.length - 1, 0 < nodes.getD i 0 ∧ nodes.getD i 0 < nodes.getD (i + 1) 0 := by
  decide +kernel

theorem inc_bounds (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    (incLo a b : ℝ) ≤ Real.log ((b : ℝ) / a) ∧ Real.log ((b : ℝ) / a) ≤ (incHi a b : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbR : (0 : ℝ) < b := by linarith
  have hy0 : (0 : ℝ) ≤ ((b : ℝ) - a) / (b + a) := by
    apply div_nonneg <;> linarith
  have hy1 : ((b : ℝ) - a) / (b + a) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h := log_ratio_bound (((b : ℝ) - a) / (b + a)) hy0 hy1 8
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

theorem node_bounds : ∀ i, i < nodes.length →
    (LoI i : ℝ) ≤ Real.log (nodes.getD i 0) ∧ Real.log (nodes.getD i 0) ≤ (HiI i : ℝ) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : nodes.getD 0 0 = 1 := by decide +kernel
    rw [h0]
    simp [LoI, HiI]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hinc := nodes_inc i (by omega)
    have hb := inc_bounds (nodes.getD i 0) (nodes.getD (i + 1) 0) hinc.1 hinc.2
    have e : Real.log ((nodes.getD (i + 1) 0 : ℕ) : ℝ) =
        Real.log ((nodes.getD i 0 : ℕ) : ℝ) +
        Real.log (((nodes.getD (i + 1) 0 : ℕ) : ℝ) / ((nodes.getD i 0 : ℕ) : ℝ)) := by
      have h1 : (0 : ℝ) < ((nodes.getD i 0 : ℕ) : ℝ) := by exact_mod_cast hinc.1
      have h2 : (0 : ℝ) < ((nodes.getD (i + 1) 0 : ℕ) : ℝ) := by
        exact_mod_cast (hinc.1.trans hinc.2)
      rw [← Real.log_mul h1.ne' (div_pos h2 h1).ne']
      congr 1
      field_simp
    have hL : (LoI (i + 1) : ℝ) = (LoI i : ℝ) + (incLo (nodes.getD i 0) (nodes.getD (i + 1) 0) : ℝ) := by
      unfold LoI; rw [Finset.sum_range_succ]; push_cast; rfl
    have hH : (HiI (i + 1) : ℝ) = (HiI i : ℝ) + (incHi (nodes.getD i 0) (nodes.getD (i + 1) 0) : ℝ) := by
      unfold HiI; rw [Finset.sum_range_succ]; push_cast; rfl
    rw [e, hL, hH]
    constructor <;> linarith [ih'.1, ih'.2, hb.1, hb.2]

theorem nodes_cover : (∀ h < 61, 6 ≤ h → nodes.idxOf h < nodes.length ∧ nodes.getD (nodes.idxOf h) 0 = h) ∧
    (∀ h ∈ bandKeys, nodes.idxOf h < nodes.length ∧ nodes.getD (nodes.idxOf h) 0 = h) := by
  constructor <;> decide +kernel

theorem log_h_bounds (h : ℕ) (hc : nodes.idxOf h < nodes.length ∧ nodes.getD (nodes.idxOf h) 0 = h) :
    (loh h : ℝ) ≤ Real.log h ∧ Real.log h ≤ (hih h : ℝ) := by
  have := node_bounds _ hc.1
  rw [hc.2] at this
  exact this

def Smn (h : ℕ) : ℚ := min (cc h * loh h) (cc h * hih h)
def SminS : ℚ := ∑ h ∈ Icc 6 60, Smn h
def SminB : ℚ := (bandKeys.map Smn).sum

theorem smS : (((-995620533 : ℚ) / 1000000000) : ℚ) ≤ SminS := by
  unfold SminS Smn cc loh hih LoI HiI incLo incHi lrl lre nodes bandKeys
  decide +kernel

theorem smB : (((-1751161 : ℚ) / 500000000) : ℚ) ≤ SminB := by
  unfold SminB Smn cc loh hih LoI HiI incLo incHi lrl lre nodes bandKeys
  decide +kernel

theorem min_max_bound (c lo hi x : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
      (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
      (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩

theorem Smn_le (h : ℕ) (hc : nodes.idxOf h < nodes.length ∧ nodes.getD (nodes.idxOf h) 0 = h) :
    (Smn h : ℝ) ≤ (cc h : ℝ) * Real.log h := by
  have := log_h_bounds h hc
  have := (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).1
  unfold Smn
  push_cast
  exact this

theorem lsum_le (l : List ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem lsum_cast (l : List ℕ) (f : ℕ → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map (fun h => (f h : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add]; rw [ih]

theorem log_sum_lower :
    ((((-995620533 : ℚ) / 1000000000) : ℚ) + (((-1751161 : ℚ) / 500000000) : ℚ) : ℚ) ≤ ∑ h ∈ Icc (6 : ℕ) 6000, (cF h : ℝ) * Real.log h := by
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    simp only [cF, if_neg hn]; simp)]
  have hS : (SminS : ℝ) ≤ ∑ h ∈ Icc 6 60, (cF h : ℝ) * Real.log h := by
    unfold SminS
    push_cast
    apply Finset.sum_le_sum
    intro h hh
    have hh' := mem_Icc.1 hh
    have := Smn_le h (nodes_cover.1 h (by omega) hh'.1)
    simp only [cF, if_pos (Or.inl hh'.2)]
    exact this
  have hB : (SminB : ℝ) ≤ (bandKeys.map (fun h => (cF h : ℝ) * Real.log h)).sum := by
    unfold SminB
    rw [lsum_cast]
    apply lsum_le
    intro h hh
    have := Smn_le h (nodes_cover.2 h hh)
    simp only [cF, if_pos (Or.inr hh)]
    exact this
  have a1 : (((-995620533 : ℚ) / 1000000000) : ℝ) ≤ (SminS : ℝ) := by exact_mod_cast smS
  have a2 : (((-1751161 : ℚ) / 500000000) : ℝ) ≤ (SminB : ℝ) := by exact_mod_cast smB
  push_cast at a1 a2 ⊢
  linarith

/-! ### the cost bound -/

theorem num_final : (8373 / 10 : ℚ) / 1080006 + 33760000 / 1080006 ^ 2 - ((((-995620533 : ℚ) / 1000000000) : ℚ) + (((-1751161 : ℚ) / 500000000) : ℚ)) ≤ 99995 / 100000 := by
  norm_num

/-- THE RESULT: table 2, `d = 1`, `F_1(6 n) ≤ 99995/100000` for every `n ≥ 180001`
(`W2 g t = rt2W g t / 10000` is table 2 of parts/RelaxedTable2.lean). -/
theorem row2_cost_tail (n : ℕ) (hn : 180001 ≤ n) : rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000 := by
  have ht : 1080006 ≤ 6 * n := by omega
  have H := sharp_tail_rcF 6 420 6000 1 W2 (by norm_num) (by norm_num) (fun k s hs => hz2 k s hs)
    cF mF BF RF
    (by
      intro h hh
      have hh' := mem_Icc.1 hh
      by_cases ha : h ≤ 60 ∨ h ∈ bandKeys
      · simp only [cF, if_pos ha]; exact (bridge_h h).1
      · obtain ⟨h1, h2⟩ := inact h hh'.1 ha
        simp only [cF, if_neg ha, Dq_zero h h1 h2, Finset.sum_const_zero, zero_mul])
    (by
      intro h hh
      have hh' := mem_Icc.1 hh
      by_cases ha : h ≤ 60 ∨ h ∈ bandKeys
      · simp only [mF, cF, if_pos ha]; exact (bridge_h h).2.1
      · obtain ⟨h1, h2⟩ := inact h hh'.1 ha
        simp [mF, cF, if_neg ha, Dq_zero h h1 h2])
    (by
      intro h hh x hx
      have hh' := mem_Icc.1 hh
      by_cases ha : h ≤ 60 ∨ h ∈ bandKeys
      · simp only [mF, cF, BF, if_pos ha]; exact (bridge_h h).2.2.1 x hx
      · obtain ⟨h1, h2⟩ := inact h hh'.1 ha
        simp [mF, cF, BF, if_neg ha, Dq_zero h h1 h2])
    (by
      intro h hh x hx
      have hh' := mem_Icc.1 hh
      by_cases ha : h ≤ 60 ∨ h ∈ bandKeys
      · simp only [mF, cF, RF, if_pos ha]; exact (bridge_h h).2.2.2 x hx
      · obtain ⟨h1, h2⟩ := inact h hh'.1 ha
        simp [mF, cF, RF, if_neg ha, Dq_zero h h1 h2])
    (6 * n) (by omega) (by omega)
  have hE1 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) ≤ 8373 / 10 := by
    calc _ ≤ ((8373 / 10 : ℚ) : ℝ) := Rat.cast_le.2 E1_le
      _ = 8373 / 10 := by norm_num
  have hE2 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) ≤ 33760000 := by
    calc _ ≤ ((33760000 : ℚ) : ℝ) := Rat.cast_le.2 E2_le
      _ = 33760000 := by norm_num
  have hL := log_sum_lower
  have hnum : (((8373 / 10 : ℚ) / 1080006 + 33760000 / 1080006 ^ 2 - ((((-995620533 : ℚ) / 1000000000) : ℚ) + (((-1751161 : ℚ) / 500000000) : ℚ)) : ℚ) : ℝ) ≤
      ((99995 / 100000 : ℚ) : ℝ) := by exact_mod_cast num_final
  push_cast at hnum hL
  have htr : (1080006 : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by exact_mod_cast ht
  have a1 : (8373 / 10 : ℝ) / ((6 * n : ℕ) : ℝ) ≤ 8373 / 10 / 1080006 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : (33760000 : ℝ) / ((6 * n : ℕ) : ℝ) ^ 2 ≤ 33760000 / 1080006 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have b1 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) / ((6 * n : ℕ) : ℝ) ≤
      (8373 / 10 : ℝ) / ((6 * n : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hE1 (by positivity)
  have b2 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) / ((6 * n : ℕ) : ℝ) ^ 2 ≤
      (33760000 : ℝ) / ((6 * n : ℕ) : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hE2 (by positivity)
  have := (abs_le.mp H).2
  have hF : ((rcF 6 420 W2 1 (6 * n) : ℚ) : ℝ) ≤ ((99995 / 100000 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF

end R5T2Tail

/-- THE RESULT: table 2, `d = 1`, `F_1(6 n) ≤ 99995/100000` for every `n ≥ 180001`. -/
theorem row2_cost_tail (n : ℕ) (hn : 180001 ≤ n) : rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000 :=
  R5T2Tail.row2_cost_tail n hn
