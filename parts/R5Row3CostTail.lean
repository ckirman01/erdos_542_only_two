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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import parts.R5Rc
import parts.R5TailCheck
import parts.R5T3Frame
import parts.R5T3Sharp
import parts.R5Row3Tail

/-!
# R5Row3CostTail (task t82, package P3 part 2), module `parts.r5p3b.R5Row3CostTail`
imports R5Rc, R5TailCheck, R5T3Frame, R5T3Sharp, R5Row3Tail (+ Mathlib)

Table 3, d = 1: `row3_cost_tail : ∀ t : ℕ, 18000000 ≤ t → rcF 6 420 W3 1 t ≤ 99995 / 100000` (root, statement text of parts/t3tail/Row3CostFinal.lean; no hypotheses).
Text of Row3CostFinal WITHOUT its copies: the generic sharp tail (odd_series .. sharp_tail_rcF, `Dq`) is `R5TC.*` (R5TailCheck), the table data / `W3` / `mem_divs` /
`rt3RangeVal_big` are R5T3Frame, `rcF` is R5Rc, and the lemmas that R5Row3Tail already proves, identical text, are used from there (`R5Row3Tail.pass1 pass1_sound pass2
pass2_sound bridge sumL sumL_eq blocks_sum lrl lre incLo incHi inc_bounds LoQ HiQ log_bounds loh hih log_h_bounds min_max_bound`).  What stays here (namespace
`R5Row3CostTail`): the band part of the weight (bv_mono .. hz3, bandKeys, dn, Dq_band), Dn / Cn / Tn / Bn / Rn / e1t / e2t over the whole table (differ from the W3s
versions of R5Row3Tail), the band certificate (D0 .. band_h), the quantities cF mF BF RF, E1_le (<= 3550), E2_le (<= 737000000), the log sum `row3_log_lower`
(small part by R5Row3Tail-style rational log bounds, band part by summation by parts), `all_h`, `main`.
The old header said: row3_cost_tail has NO hypotheses; E1_le <= 3550, E2_le <= 737000000, row3_log_lower: log sum >= -0.99975.
Wall time / peak RSS: about 97-130 s wall (box shared), 5.1 GB peak RSS
-/

open Finset

namespace R5Row3CostTail

open R5Row3Tail (pass1 pass1_sound pass2 pass2_sound bridge sumL sumL_eq blocks_sum lrl lre incLo incHi inc_bounds LoQ HiQ log_bounds loh hih log_h_bounds min_max_bound)

theorem rt3_row_small : ∀ g ∈ rt3Divs, ∀ e ∈ rt3RowOf g, e.2.1 < 60 := by decide +kernel

theorem bv_mono (l : List (Nat × Nat)) (acc s s' : ℕ) (h : ∀ e ∈ l, e.1 ≤ s') (hs : s' ≤ s) :
    rt3BandVal l s acc = rt3BandVal l s' acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 := h (b, v) (List.mem_cons_self ..)
    simp only at h1
    unfold rt3BandVal
    rw [if_pos h1, if_pos (by omega)]
    exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))

theorem band_end : rt3BandVal rt3Band 25200 0 = 0 := by decide +kernel
theorem band_le : ∀ e ∈ rt3Band, e.1 ≤ 25200 := by decide +kernel

theorem band_big (s : ℕ) (hs : 25200 ≤ s) : rt3BandVal rt3Band s 0 = 0 := by
  rw [bv_mono rt3Band 0 s 25200 band_le hs]; exact band_end

/-- the band value does not change from `t - 1` to `t` unless `t` is a band point. -/
theorem bv_step (l : List (Nat × Nat)) (acc t : ℕ) (ht : 1 ≤ t) (h : ∀ e ∈ l, e.1 ≠ t) :
    rt3BandVal l t acc = rt3BandVal l (t - 1) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 := h (b, v) (List.mem_cons_self ..)
    simp only at h1
    unfold rt3BandVal
    by_cases hb : b ≤ t - 1
    · rw [if_pos hb, if_pos (by omega)]
      exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))
    · rw [if_neg hb, if_neg (by omega)]

theorem hz3 (k s : ℕ) (hs : 25200 ≤ s) : W3 (Nat.gcd (1 * k) 420) s = 0 := by
  have hg : Nat.gcd (1 * k) 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold W3 rt3W
  by_cases h1 : Nat.gcd (1 * k) 420 = 1 ∧ 60 ≤ s
  · rw [if_pos h1, band_big s hs]; simp
  · rw [if_neg h1]
    have h2 : 60 ≤ s := by omega
    rw [R5T3.rt3RangeVal_big _ (rt3_row_small _ (R5T3.mem_divs _ hg)) s h2]; simp

/-! ### the step ends: `6 ≤ h ≤ 60` and the band points -/

def bandKeys : List ℕ := rt3Band.map (·.1)

theorem bk_range : ∀ h ∈ bandKeys, 780 ≤ h ∧ h ≤ 25200 := by decide +kernel
theorem bk_nodup : bandKeys.Nodup := by decide +kernel

theorem rt3W_big (g : ℕ) (hg : g ∣ 420) (hg1 : g ≠ 1) (t : ℕ) (ht : 60 ≤ t) : rt3W g t = 0 := by
  unfold rt3W
  rw [if_neg (by tauto)]
  exact R5T3.rt3RangeVal_big _ (rt3_row_small _ (R5T3.mem_divs _ hg)) t ht

/-- numerator (over 100000) of the step of the `d = 1` band weight at `h` -/
def dn (h : ℕ) : ℤ := (rt3W 1 h : ℤ) - (rt3W 1 (h - 1) : ℤ)

theorem dn_zero (h : ℕ) (h1 : 61 ≤ h) (hn : h ∉ bandKeys) : dn h = 0 := by
  have e : rt3W 1 h = rt3W 1 (h - 1) := by
    unfold rt3W
    rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩]
    apply bv_step _ _ _ (by omega)
    intro e he heq
    apply hn
    unfold bandKeys
    exact List.mem_map.2 ⟨e, he, heq⟩
  unfold dn; rw [e]; ring

/-- indicator of `gcd k 420 = 1` -/
def ind (k : ℕ) : ℚ := if Nat.gcd k 420 = 1 then 1 else 0

/-- at `h ≥ 61` only `gcd k 420 = 1` has a step: `D_h(k) = (dn h / 100000) * ind k`. -/
theorem Dq_band (h : ℕ) (h1 : 61 ≤ h) (k : ℕ) :
    R5TC.Dq 6 420 W3 1 h k = ((dn h : ℚ) / 100000) * ind k := by
  unfold R5TC.Dq
  rw [if_pos (by omega), one_mul]
  have hg : Nat.gcd k 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold ind dn W3
  by_cases hg1 : Nat.gcd k 420 = 1
  · rw [if_pos hg1, hg1]; push_cast; ring
  · rw [if_neg hg1, rt3W_big _ hg hg1 h (by omega), rt3W_big _ hg hg1 (h - 1) (by omega)]
    simp

/-! ### integer numerators of the step weights for `6 ≤ h ≤ 60` and the loop results (denominator 100000) -/

def Dn (h k : ℕ) : ℤ :=
  (rt3W (Nat.gcd k 420) h : ℤ) - (if 6 < h then (rt3W (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k : ℕ) : R5TC.Dq 6 420 W3 1 h k = (Dn h k : ℚ) / 100000 := by
  unfold R5TC.Dq Dn W3
  rw [one_mul]
  split_ifs <;> push_cast <;> ring

def Cn (h : ℕ) : ℤ := sumL (fun j => Dn h (j + 1)) 420
def Tn (h : ℕ) : ℤ := (pass1 (Dn h) (Cn h) 420).2
def Bn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.1
def Rn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.2

def e1t (h : ℕ) : ℤ := (h : ℤ) * (Bn h + 210 * |Cn h|)
def e2t (h : ℕ) : ℤ := (h : ℤ) ^ 2 * (315 * |Cn h| + 4 * Rn h)

theorem e1s_1 : sumL (fun i => e1t (6 + i)) 11 ≤ 1215847460520 := by decide +kernel
theorem e1s_2 : sumL (fun i => e1t (17 + i)) 11 ≤ 771623624520 := by decide +kernel
theorem e1s_3 : sumL (fun i => e1t (28 + i)) 11 ≤ 1311343472880 := by decide +kernel
theorem e1s_4 : sumL (fun i => e1t (39 + i)) 11 ≤ 1665711890640 := by decide +kernel
theorem e1s_5 : sumL (fun i => e1t (50 + i)) 11 ≤ 1479725513280 := by decide +kernel
theorem e2s_1 : sumL (fun i => e2t (6 + i)) 11 ≤ 456104919024195 := by decide +kernel
theorem e2s_2 : sumL (fun i => e2t (17 + i)) 11 ≤ 1265561032986075 := by decide +kernel
theorem e2s_3 : sumL (fun i => e2t (28 + i)) 11 ≤ 3731329788354210 := by decide +kernel
theorem e2s_4 : sumL (fun i => e2t (39 + i)) 11 ≤ 8765520863875230 := by decide +kernel
theorem e2s_5 : sumL (fun i => e2t (50 + i)) 11 ≤ 8018805057829230 := by decide +kernel

/-- band sums: `∑ h |dn h|` weighted by `h` and `h^2` over the 430 band points -/
theorem sa_val : (bandKeys.map (fun h : ℕ => (h : ℤ) * |dn h|)).sum = 210247385 := by decide +kernel
theorem sb_val : (bandKeys.map (fun h : ℕ => (h : ℤ) ^ 2 * |dn h|)).sum = 2061059431675 := by decide +kernel

/-! ### band: one loop over the indicator of `gcd k 420 = 1` (scaled by 100000) -/

def D0 (k : ℕ) : ℤ := if Nat.gcd k 420 = 1 then 100000 else 0
def C0n : ℤ := sumL (fun j => D0 (j + 1)) 420
def T0n : ℤ := (pass1 D0 C0n 420).2
def B0n : ℤ := (pass2 D0 C0n T0n 420).2.2.1
def R0n : ℤ := (pass2 D0 C0n T0n 420).2.2.2

theorem C0n_val : C0n = 9600000 := by decide +kernel
theorem T0n_val : T0n = 2016000000 := by decide +kernel
theorem B0n_val : B0n = 24696000000 := by decide +kernel
theorem R0n_val : R0n = 313992000000 := by decide +kernel

theorem band_base :
    (8 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, ind k ∧
    (4 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (ind (j + 1) - 8 / 35) ∧
    (∀ x < 420, |(∑ j ∈ range x, (ind (j + 1) - 8 / 35)) - 4 / 35| ≤ 7 / 5) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (ind (i + 1) - 8 / 35)) - 4 / 35)| ≤ 89 / 5) := by
  have hC : C0n = ∑ j ∈ range 420, D0 (j + 1) := sumL_eq _ _
  have hT : T0n = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D0 (j + 1) - C0n) :=
    (pass1_sound D0 C0n 420).2
  have p2 := pass2_sound D0 C0n T0n 420
  have hd : ∀ k, ind k = (D0 k : ℚ) / 100000 := by
    intro k; unfold ind D0; split_ifs <;> norm_num
  have H := bridge D0 ind hd C0n T0n B0n R0n hC hT p2.2.2.1 p2.2.2.2
  have e1 : (C0n : ℚ) / 42000000 = 8 / 35 := by rw [C0n_val]; norm_num
  have e2 : (T0n : ℚ) / (420 * 42000000) = 4 / 35 := by rw [T0n_val]; norm_num
  have e3 : (B0n : ℚ) / (420 * 42000000) = 7 / 5 := by rw [B0n_val]; norm_num
  have e4 : (R0n : ℚ) / (420 * 42000000) = 89 / 5 := by rw [R0n_val]; norm_num
  simp only [e1, e2, e3, e4] at H
  exact H

theorem scale_facts (d : ℕ → ℚ) (c0 m0 B0 R0 δ : ℚ)
    (h1 : c0 * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, d k)
    (h2 : m0 * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (d (j + 1) - c0))
    (h3 : ∀ x < 420, |(∑ j ∈ range x, (d (j + 1) - c0)) - m0| ≤ B0)
    (h4 : ∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (d (i + 1) - c0)) - m0)| ≤ R0) :
    (δ * c0) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, δ * d k ∧
    (δ * m0) * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (δ * d (j + 1) - δ * c0) ∧
    (∀ x < 420, |(∑ j ∈ range x, (δ * d (j + 1) - δ * c0)) - δ * m0| ≤ |δ| * B0) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (δ * d (i + 1) - δ * c0)) - δ * m0)| ≤ |δ| * R0) := by
  have e : ∀ x, ∑ j ∈ range x, (δ * d (j + 1) - δ * c0) = δ * ∑ j ∈ range x, (d (j + 1) - c0) := by
    intro x; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, ← h1]; ring
  · rw [Finset.sum_congr rfl (fun x _ => e x), ← Finset.mul_sum, ← h2]; ring
  · intro x hx
    rw [e x]
    have : δ * (∑ j ∈ range x, (d (j + 1) - c0)) - δ * m0 = δ * ((∑ j ∈ range x, (d (j + 1) - c0)) - m0) := by ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_left (h3 x hx) (abs_nonneg _)
  · intro x hx
    have : ∀ j, (∑ i ∈ range (j + 1), (δ * d (i + 1) - δ * c0)) - δ * m0 =
        δ * ((∑ i ∈ range (j + 1), (d (i + 1) - c0)) - m0) := by
      intro j; rw [e]; ring
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, abs_mul]
    exact mul_le_mul_of_nonneg_left (h4 x hx) (abs_nonneg _)

theorem band_h (h : ℕ) (h1 : 61 ≤ h) :
    ((dn h : ℚ) / 100000 * (8 / 35)) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, R5TC.Dq 6 420 W3 1 h k ∧
    ((dn h : ℚ) / 100000 * (4 / 35)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - (dn h : ℚ) / 100000 * (8 / 35)) ∧
    (∀ x < 420, |(∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - (dn h : ℚ) / 100000 * (8 / 35))) -
      (dn h : ℚ) / 100000 * (4 / 35)| ≤ |(dn h : ℚ) / 100000| * (7 / 5)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1),
      (R5TC.Dq 6 420 W3 1 h (i + 1) - (dn h : ℚ) / 100000 * (8 / 35))) - (dn h : ℚ) / 100000 * (4 / 35))| ≤
      |(dn h : ℚ) / 100000| * (89 / 5)) := by
  have H := scale_facts ind (8 / 35) (4 / 35) (7 / 5) (89 / 5) ((dn h : ℚ) / 100000)
    band_base.1 band_base.2.1 band_base.2.2.1 band_base.2.2.2
  simp only [Dq_band h h1]
  exact H

/-! ### the quantities of the general lemma -/

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 42000000
def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 42000000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 42000000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 42000000)

def cF (h : ℕ) : ℚ := if h ≤ 60 then cc h else (dn h : ℚ) / 100000 * (8 / 35)
def mF (h : ℕ) : ℚ := if h ≤ 60 then mm h else (dn h : ℚ) / 100000 * (4 / 35)
def BF (h : ℕ) : ℚ := if h ≤ 60 then BB h else |(dn h : ℚ) / 100000| * (7 / 5)
def RF (h : ℕ) : ℚ := if h ≤ 60 then RR h else |(dn h : ℚ) / 100000| * (89 / 5)

theorem bridge_h (h : ℕ) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, R5TC.Dq 6 420 W3 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (R5TC.Dq 6 420 W3 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => R5TC.Dq 6 420 W3 1 h k) (Dq_eq h) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

theorem E1_E2_sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ h, 6 ≤ h → h ≤ 25200 → ¬ (h ≤ 60 ∨ h ∈ bandKeys) → f h = 0) :
    ∑ h ∈ Icc (6 : ℕ) 25200, f h = ∑ h ∈ Icc 6 60, f h + (bandKeys.map f).sum := by
  have hsub : Icc 6 60 ∪ bandKeys.toFinset ⊆ Icc (6 : ℕ) 25200 := by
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

theorem lsum_mulr (l : List ℕ) (g : ℕ → ℤ) (r : ℚ) :
    (l.map (fun h => (g h : ℚ) * r)).sum = (((l.map g).sum : ℤ) : ℚ) * r := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; push_cast; ring

theorem abs_dn (h : ℕ) : |(dn h : ℚ) / 100000| = |(dn h : ℚ)| / 100000 := by
  rw [abs_div]; norm_num

theorem E1_le : (∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) * (BF h + |cF h| / 2)) ≤ 3550 := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 42000000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  have keyb : ∀ h ∈ bandKeys, (h : ℚ) * (BF h + |cF h| / 2) =
      (((h : ℤ) * |dn h| : ℤ) : ℚ) * (53 / 35 / 100000) := by
    intro h hh
    have := (bk_range h hh).1
    simp only [BF, cF, if_neg (show ¬ h ≤ 60 by omega)]
    have a2 : |(dn h : ℚ) / 100000 * (8 / 35)| = |(dn h : ℚ)| / 100000 * (8 / 35) := by
      rw [abs_mul, abs_dn]; norm_num
    rw [abs_dn, a2]
    push_cast
    ring
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    have h61 : 61 ≤ h := by omega
    have hnk : h ∉ bandKeys := fun hm => hn (Or.inr hm)
    simp only [BF, cF, if_neg (show ¬ h ≤ 60 by omega), dn_zero h h61 hnk]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) * (BF h + |cF h| / 2) =
      ∑ h ∈ Icc 6 60, (e1t h : ℚ) / (420 * 42000000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [BF, cF, if_pos (mem_Icc.1 hh).2]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) * (BF h + |cF h| / 2))).sum =
      (bandKeys.map (fun h : ℕ => (((h : ℤ) * |dn h| : ℤ) : ℚ) * (53 / 35 / 100000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact keyb
  rw [e1, e2, lsum_mulr, sa_val, ← Finset.sum_div]
  have hs := blocks_sum e1t _ _ _ _ _ e1s_1 e1s_2 e1s_3 e1s_4 e1s_5
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (6444251961840 : ℤ) := by exact_mod_cast hs
  push_cast at h2 ⊢
  rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
  linarith

theorem E2_le : (∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h)) ≤ 737000000 := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 42000000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 42000000)]
    push_cast
    field_simp
    ring
  have keyb : ∀ h ∈ bandKeys, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) =
      (((h : ℤ) ^ 2 * |dn h| : ℤ) : ℚ) * (1249 / 35 / 100000) := by
    intro h hh
    have := (bk_range h hh).1
    simp only [RF, cF, if_neg (show ¬ h ≤ 60 by omega)]
    have a2 : |(dn h : ℚ) / 100000 * (8 / 35)| = |(dn h : ℚ)| / 100000 * (8 / 35) := by
      rw [abs_mul, abs_dn]; norm_num
    rw [abs_dn, a2]
    push_cast
    ring
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    have h61 : 61 ≤ h := by omega
    have hnk : h ∉ bandKeys := fun hm => hn (Or.inr hm)
    simp only [RF, cF, if_neg (show ¬ h ≤ 60 by omega), dn_zero h h61 hnk]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) =
      ∑ h ∈ Icc 6 60, (e2t h : ℚ) / (840 * 42000000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [RF, cF, if_pos (mem_Icc.1 hh).2]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h))).sum =
      (bandKeys.map (fun h : ℕ => (((h : ℤ) ^ 2 * |dn h| : ℤ) : ℚ) * (1249 / 35 / 100000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact keyb
  rw [e1, e2, lsum_mulr, sb_val, ← Finset.sum_div]
  have hs := blocks_sum e2t _ _ _ _ _ e2s_1 e2s_2 e2s_3 e2s_4 e2s_5
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (22237321662068940 : ℤ) := by exact_mod_cast hs
  push_cast at h2 ⊢
  rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
  linarith

/-! ### rational bounds for `log h` (8 odd-series terms per step, as in parts/t2costtail/Row2CostTail.lean) -/

def Smin : ℚ := ∑ h ∈ Icc 6 60, min (cc h * loh h) (cc h * hih h)
theorem num_up : -(99336 / 100000 : ℚ) ≤ Smin := by
  unfold Smin cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

theorem sum_log_lower : (Smin : ℝ) ≤ ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h := by
  unfold Smin
  push_cast
  apply Finset.sum_le_sum
  intro h hh
  have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
  have := log_h_bounds h hh1
  exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).1

/-! ### band part of the log sum: summation by parts and `log x ≤ (x - 1/x)/2` (no log series)

With `v_i = W_1` on `[b_i, b_{i+1})`, `v ≥ 0` and last value `0`:
`∑ (v_i - v_{i-1}) log b_i = -∑ v_i log (b_{i+1}/b_i) ≥ -∑ v_i (b_{i+1}² - b_i²)/(2 b_i b_{i+1})`.
The right side is summed in integers, each term rounded up after scaling by `10^6`. -/

theorem log_le_half (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ (x - x⁻¹) / 2 := by
  have hx0 : 0 < x := by linarith
  rw [← Real.sinh_log hx0]
  exact Real.self_le_sinh_iff.2 (Real.log_nonneg hx)

/-- `v (b² - a²)/(2ab)`, times `10^6`, rounded up. -/
def ubt (v a b : ℕ) : ℕ := (v * (b * b - a * a) * 1000000 + (2 * a * b - 1)) / (2 * a * b)

theorem log_step (v a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (v : ℝ) * (Real.log b - Real.log a) ≤ (ubt v a b : ℝ) / 1000000 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h1 : Real.log b - Real.log a ≤ ((b : ℝ) * b - a * a) / (2 * a * b) := by
    rw [← Real.log_div hbR.ne' haR.ne']
    refine (log_le_half _ ((one_le_div haR).2 habR)).trans (le_of_eq ?_)
    field_simp
  have hD : 0 < 2 * a * b := Nat.mul_pos (Nat.mul_pos (by norm_num) ha) hb
  have h2 : v * (b * b - a * a) * 1000000 ≤ 2 * a * b * ubt v a b := by
    have e1 := Nat.div_add_mod (v * (b * b - a * a) * 1000000 + (2 * a * b - 1)) (2 * a * b)
    have e2 := Nat.mod_lt (v * (b * b - a * a) * 1000000 + (2 * a * b - 1)) hD
    unfold ubt
    omega
  have h3 : (v : ℝ) * ((b : ℝ) * b - a * a) * 1000000 ≤ 2 * a * b * (ubt v a b : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mul_le_mul hab hab)] at this
    push_cast at this
    exact this
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- the integer sum: `a` the previous band point, `v` the value from `a` on. -/
def Gs : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, _, [] => 0
  | a, v, (b, w) :: rest => ubt v a b + Gs b w rest

/-- the band points do not decrease and the last value is `0`. -/
def chkB : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, v, [] => v == 0
  | a, _, (b, w) :: rest => Nat.ble a b && chkB b w rest

/-- the steps `(b_i, v_i - v_{i-1})`. -/
def diffs : ℕ → List (ℕ × ℕ) → List (ℕ × ℤ)
  | _, [] => []
  | v, (b, w) :: rest => (b, (w : ℤ) - (v : ℤ)) :: diffs w rest

theorem band_abel (l : List (ℕ × ℕ)) : ∀ a v : ℕ, 0 < a → chkB a v l = true →
    -(v : ℝ) * Real.log a - (Gs a v l : ℝ) / 1000000 ≤
      ((diffs v l).map (fun p => (p.2 : ℝ) * Real.log p.1)).sum := by
  induction l with
  | nil =>
    intro a v _ h
    have hv : v = 0 := by simpa [chkB] using h
    subst hv
    simp [Gs, diffs]
  | cons e l ih =>
    obtain ⟨b, w⟩ := e
    intro a v ha h
    simp only [chkB, Bool.and_eq_true, Nat.ble_eq] at h
    have h1 := ih b w (lt_of_lt_of_le ha h.1) h.2
    have h2 := log_step v a b ha h.1
    simp only [Gs, diffs, List.map_cons, List.sum_cons]
    push_cast
    linarith

theorem band_chk : chkB 780 0 rt3Band = true := by decide +kernel
theorem band_diffs : bandKeys.map (fun h : ℕ => (h, dn h)) = diffs 0 rt3Band := by decide +kernel
/-- value `2790915022`; the bound is what `-639/100000` allows. -/
theorem band_num : Gs 780 0 rt3Band ≤ 2795625000 := by decide +kernel

theorem band_log : (-(2795625 / 1000) : ℝ) ≤ (bandKeys.map (fun h : ℕ => (dn h : ℝ) * Real.log h)).sum := by
  have H := band_abel rt3Band 780 0 (by norm_num) band_chk
  have e : (diffs 0 rt3Band).map (fun p => (p.2 : ℝ) * Real.log p.1) =
      bandKeys.map (fun h : ℕ => (dn h : ℝ) * Real.log h) := by
    rw [← band_diffs, List.map_map]; rfl
  rw [e, Nat.cast_zero, neg_zero, zero_mul, zero_sub] at H
  refine le_trans (neg_le_neg ?_) H
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : (Gs 780 0 rt3Band : ℝ) ≤ 2795625000 := by exact_mod_cast band_num
  linarith

/-! ### the log sum of the whole table, and the target -/

/-- The log sum is `-0.99973641`: small part `-0.99335724` (bound `-0.99336`), band part `-0.00637916`
(bound `-0.00639`). -/
theorem row3_log_lower :
    (-(99975 / 100000) : ℝ) ≤ ∑ h ∈ Icc (6 : ℕ) 25200, ((cF h : ℚ) : ℝ) * Real.log h := by
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    have h61 : 61 ≤ h := by omega
    have hnk : h ∉ bandKeys := fun hm => hn (Or.inr hm)
    simp only [cF, if_neg (show ¬ h ≤ 60 by omega), dn_zero h h61 hnk]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, ((cF h : ℚ) : ℝ) * Real.log h =
      ∑ h ∈ Icc 6 60, ((cc h : ℚ) : ℝ) * Real.log h := by
    apply Finset.sum_congr rfl
    intro h hh
    simp only [cF, if_pos (mem_Icc.1 hh).2]
  have e2 : bandKeys.map (fun h : ℕ => ((cF h : ℚ) : ℝ) * Real.log h) =
      bandKeys.map (fun h : ℕ => ((dn h : ℝ) * Real.log h) * (8 / 35 / 100000)) := by
    apply List.map_congr_left
    intro h hh
    have := (bk_range h hh).1
    simp only [cF, if_neg (show ¬ h ≤ 60 by omega)]
    push_cast
    ring
  rw [e1, e2, List.sum_map_mul_right]
  have hs : ((-(99336 / 100000 : ℚ) : ℚ) : ℝ) ≤ (Smin : ℝ) := by exact_mod_cast num_up
  push_cast at hs
  have h1 := hs.trans sum_log_lower
  have h2 := band_log
  linarith

/-- the four hypotheses of `R5TC.sharp_tail_rcF`, for every step `h` -/
theorem all_h (h : ℕ) :
    cF h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, R5TC.Dq 6 420 W3 1 h k ∧
    mF h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - cF h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (R5TC.Dq 6 420 W3 1 h (j + 1) - cF h)) - mF h| ≤ BF h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (R5TC.Dq 6 420 W3 1 h (i + 1) - cF h)) - mF h)| ≤ RF h) := by
  by_cases hh : h ≤ 60
  · simp only [cF, mF, BF, RF, if_pos hh]
    exact bridge_h h
  · simp only [cF, mF, BF, RF, if_neg hh]
    exact band_h h (by omega)

theorem main : ∀ t : ℕ, 18000000 ≤ t → rcF 6 420 W3 1 t ≤ 99995 / 100000 := by
  intro t ht
  have H := R5TC.sharp_tail_rcF 6 420 25200 1 W3 (by norm_num) (by norm_num) hz3
    cF mF BF RF (fun h _ => (all_h h).1) (fun h _ => (all_h h).2.1)
    (fun h _ => (all_h h).2.2.1) (fun h _ => (all_h h).2.2.2) t (by omega) (by omega)
  have h1 : ((∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) ≤ ((3550 : ℚ) : ℝ) :=
    Rat.cast_le.2 E1_le
  have h2 : ((∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) ≤
      ((737000000 : ℚ) : ℝ) := Rat.cast_le.2 E2_le
  rw [Rat.cast_ofNat] at h1 h2
  have htr : (18000000 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h3 : ((∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) / t ≤ 3550 / 18000000 :=
    (div_le_div_of_nonneg_right h1 ht0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr)
  have h4 : ((∑ h ∈ Icc (6 : ℕ) 25200, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) / (t : ℝ) ^ 2 ≤
      737000000 / 18000000 ^ 2 :=
    (div_le_div_of_nonneg_right h2 (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2))
  have h5 := (abs_le.mp (H.trans (add_le_add h3 h4))).2
  have hS := row3_log_lower
  have hn : (99975 : ℝ) / 100000 + 3550 / 18000000 + 737000000 / 18000000 ^ 2 ≤ 99995 / 100000 := by
    norm_num
  have hF : ((rcF 6 420 W3 1 t : ℚ) : ℝ) ≤ ((99995 / 100000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    linarith
  exact Rat.cast_le.1 hF

end R5Row3CostTail

theorem row3_cost_tail : ∀ t : ℕ, 18000000 ≤ t → rcF 6 420 W3 1 t ≤ 99995 / 100000 :=
  R5Row3CostTail.main
