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
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import parts.R5Rc
import parts.R5BandFrame
import parts.R5T4bFrame
import parts.R5TailCheck

/-!
# R5LowTail (task t80, package P5)   module `parts.r5p5.R5LowTail`
imports Mathlib, parts.r5.R5Rc (`rcF`), parts.r5p5.R5BandFrame (`wRow`), parts.r5p5.R5T4bFrame (`W4b`, table 4b data),
parts.r5tc.R5TailCheck (the generic sharp tail).
Source: t4sharp/LowTail.lean (t69), whose copies of `rcF`, of the table 4b data (l.521-733) and of `wRow` are dropped.  All helpers are in
`namespace R5LowTail` (names that other modules also define stay private);
the export is at ROOT with the old statement text: `hrow4b` (the premise `hrow` of win4b_p1 .. p4, up to `10 ^ 7` for `10000000`).
Original header (t69): `hrow4b : ∀ t : ℕ, 1950000 ≤ t → (9927319/10^7 : ℚ) - (3194/10)/t - 600000/(t:ℚ)^2 ≤ rcF 6 420 (wRow W4b) 1 t`, NO premises.
The rows' log sum is <= -0.9927319455 (10 odd-series terms), E1 <= 319.33.., E2 <= 536063..; the bound holds for every t >= 240.
DEDUP (task t88).  Removed (text equal to `R5TC.*` of parts/r5tc/R5TailCheck.lean, 22 declarations, 737 lines): odd_series log_ratio_bound
abelA eta_bound tele cube_sum harm_half block_A block_B Icc_one_eq_Ioc sharp_sum Dstep Dstep_tele W_steps Dstep_sum_zero rcF_steps per_mod
per_reduce Dq Dstep_eq Dstep_per sharp_tail_rcF.  Taken from R5TC by `open R5TC (..)`: log_ratio_bound, Dq, sharp_tail_rcF.
Kept here (R5TC has no such lemma): pass1 pass2 bridge sumL and the rest.
MEASURED (2 vCPU worker sharing its host, so wall time is noisy; old = t80 text, new = this file, same session):
  quiet run:            old  53.8 s, 4,595,768 KB      new  61.4 s, 4,440,476 KB
  3 alternating rounds: old  82.3 / 104.3 / 128.5 s     new  79.9 / 95.0 / 73.0 s;   RSS old 4.60 GB, new 4.44 GB.
(t80 had measured 117.9 s, 4,604,684 KB.)  Not slower by more than 20 %, far under 5.5 GB.
-/
open Finset
open R5TC (odd_series log_ratio_bound Dq sharp_tail_rcF)

namespace R5LowTail

/-! ### integer passes (the logs, Abel summation, blocks and `sharp_tail_rcF` are now `R5TC.*` of parts/r5tc/R5TailCheck) -/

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

theorem bridge (D : ℕ → ℤ) (d : ℕ → ℚ) (hd : ∀ k, d k = (D k : ℚ) / 1000000) (C T mB mR : ℤ)
    (hC : C = ∑ j ∈ range 420, D (j + 1))
    (hT : T = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D (j + 1) - C))
    (hB : ∀ x < 420, |420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T| ≤ mB)
    (hR : ∀ x < 420, |∑ j ∈ range x, (420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T)| ≤ mR) :
    ((C : ℚ) / 420000000) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, d k ∧
    ((T : ℚ) / (420 * 420000000)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000) ∧
    (∀ x < 420, |(∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000)) - (T : ℚ) / (420 * 420000000)| ≤
      (mB : ℚ) / (420 * 420000000)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 420000000)) -
      (T : ℚ) / (420 * 420000000))| ≤ (mR : ℚ) / (420 * 420000000)) := by
  have e1 : ∀ j, d (j + 1) - (C : ℚ) / 420000000 = ((420 * D (j + 1) - C : ℤ) : ℚ) / 420000000 := by
    intro j; rw [hd]; push_cast; ring
  have es : ∀ x, ∑ j ∈ range x, (d (j + 1) - (C : ℚ) / 420000000) =
      ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 420000000 := by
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
    have : ((∑ j ∈ range x, (420 * D (j + 1) - C) : ℤ) : ℚ) / 420000000 - (T : ℚ) / (420 * 420000000) =
        ((420 * (∑ j ∈ range x, (420 * D (j + 1) - C)) - T : ℤ) : ℚ) / (420 * 420000000) := by
      push_cast; field_simp
    rw [← hT, this, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420 * 420000000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have := hB x hx
    exact_mod_cast this
  · intro x hx
    have : ∀ j, (∑ i ∈ range (j + 1), (d (i + 1) - (C : ℚ) / 420000000)) - (T : ℚ) / (420 * 420000000) =
        ((420 * (∑ i ∈ range (j + 1), (420 * D (i + 1) - C)) - T : ℤ) : ℚ) / (420 * 420000000) := by
      intro j
      rw [es (j + 1)]
      push_cast; field_simp
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℚ) < 420 * 420000000)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Int.cast_sum, ← Int.cast_abs]
    exact_mod_cast hR x hx

theorem wRow_W4b (g s : ℕ) (hs : s ≤ 60) : wRow W4b g s = W4b g s := by
  unfold wRow
  split_ifs with h
  · rfl
  · have : s = 60 := by omega
    subst this
    unfold W4b t4bW
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem wRow_zero (g s : ℕ) (hs : 60 ≤ s) : wRow W4b g s = 0 := by
  unfold wRow; rw [if_neg (by omega)]

/-! ## Part B: the rows of `t4bW` as integers -/

/-- the rows as expanded lists, a constant (so that the kernel evaluates it once) -/
def rowsExp : List (ℕ × List ℕ) := t4bRows.map (fun r => (r.1, t4bExp r.2))

def rowW (g h : ℕ) : ℕ := ((rowsExp.find? (fun r => r.1 == g)).elim [] (·.2)).getD (h - 6) 0

theorem gcd420_mem : ∀ g ∈ List.range 421, g ∣ 420 → g ∈ t4bDivs := by decide +kernel

theorem mem_divs (g : ℕ) (hg : g ∣ 420) : g ∈ t4bDivs :=
  gcd420_mem g (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hg))) hg

theorem rowW_eq_chk : ∀ g ∈ t4bDivs, ∀ h ∈ List.range 55, rowW g (h + 6) = t4bW g (h + 6) := by decide +kernel

theorem rowW_eq (g h : ℕ) (hg : g ∣ 420) (h6 : 6 ≤ h) (h60 : h ≤ 60) : rowW g h = t4bW g h := by
  have := rowW_eq_chk g (mem_divs g hg) (h - 6) (List.mem_range.2 (by omega))
  rwa [show h - 6 + 6 = h by omega] at this


/-- `Dq` for the rows part of `W4b` as integer numerators over `1000000`, steps `6 ≤ h ≤ 60`. -/
def Dn (h k : ℕ) : ℤ :=
  (rowW (Nat.gcd k 420) h : ℤ) - (if 6 < h then (rowW (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) :
    Dq 6 420 (wRow W4b) 1 h k = (Dn h k : ℚ) / 1000000 := by
  have hg : Nat.gcd k 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold Dq Dn
  rw [wRow_W4b _ _ h60]
  by_cases h7 : 6 < h
  · rw [if_pos h7, if_pos h7, wRow_W4b _ _ (by omega)]
    unfold W4b
    rw [one_mul, rowW_eq _ _ hg h6 h60, rowW_eq _ _ hg (by omega) (by omega)]
    push_cast; ring
  · rw [if_neg h7, if_neg h7]
    unfold W4b
    rw [one_mul, rowW_eq _ _ hg h6 h60]
    push_cast; ring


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


theorem e1s_1 : sumL (fun i => e1t (6 + i)) 11 ≤ 15267914000000 := by decide +kernel
theorem e1s_2 : sumL (fun i => e1t (17 + i)) 11 ≤ 8389440000000 := by decide +kernel
theorem e1s_3 : sumL (fun i => e1t (28 + i)) 11 ≤ 9249638000000 := by decide +kernel
theorem e1s_4 : sumL (fun i => e1t (39 + i)) 11 ≤ 11518452000000 := by decide +kernel
theorem e1s_5 : sumL (fun i => e1t (50 + i)) 11 ≤ 11904345000000 := by decide +kernel
theorem e2s_1 : sumL (fun i => e2t (6 + i)) 11 ≤ 7819768311000000 := by decide +kernel
theorem e2s_2 : sumL (fun i => e2t (17 + i)) 11 ≤ 16605590438000000 := by decide +kernel
theorem e2s_3 : sumL (fun i => e2t (28 + i)) 11 ≤ 22418482591000000 := by decide +kernel
theorem e2s_4 : sumL (fun i => e2t (39 + i)) 11 ≤ 65911478732000000 := by decide +kernel
theorem e2s_5 : sumL (fun i => e2t (50 + i)) 11 ≤ 76367652485000000 := by decide +kernel

/-! ### the quantities of the general lemma -/

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 420000000
def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 420000000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 420000000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 420000000)

theorem bridge_h (h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 (wRow W4b) 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 (wRow W4b) 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 (wRow W4b) 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq 6 420 (wRow W4b) 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => Dq 6 420 (wRow W4b) 1 h k) (fun k => Dq_eq h k h6 h60) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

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


theorem E1_le : (∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) * (BB h + |cc h| / 2)) ≤ 56329789000000 / (420 * 420000000) := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 420000000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div]
  have hs := blocks_sum e1t _ _ _ _ _ e1s_1 e1s_2 e1s_3 e1s_4 e1s_5
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (56329789000000 : ℤ) := by exact_mod_cast hs
  push_cast at h2 ⊢
  exact div_le_div_of_nonneg_right h2 (by norm_num)

theorem E2_le : (∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h)) ≤ 189122972557000000 / (840 * 420000000) := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 420000000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420000000)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun h _ => key h), ← Finset.sum_div]
  have hs := blocks_sum e2t _ _ _ _ _ e2s_1 e2s_2 e2s_3 e2s_4 e2s_5
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (189122972557000000 : ℤ) := by exact_mod_cast hs
  push_cast at h2 ⊢
  exact div_le_div_of_nonneg_right h2 (by norm_num)

/-! ### rational bounds for `log h` (8 odd-series terms per step, as in parts/t2costtail/Row2CostTail.lean) -/

def lrl (a b : ℕ) : ℚ := 2 * ∑ i ∈ range 10, (((b : ℚ) - a) / (b + a)) ^ (2 * i + 1) / (2 * i + 1)
def lre (a b : ℕ) : ℚ := 2 * (((b : ℚ) - a) / (b + a)) ^ 21 / (1 - ((b : ℚ) - a) / (b + a))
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
  have h := log_ratio_bound (((b : ℝ) - a) / (b + a)) hy0 hy1 10
  have e : (1 + ((b : ℝ) - a) / (b + a)) / (1 - ((b : ℝ) - a) / (b + a)) = (b : ℝ) / a := by
    have h3 : ((b : ℝ) + a) ≠ 0 := by linarith
    have a1 : 1 + ((b : ℝ) - a) / (b + a) = (2 * b) / (b + a) := by field_simp; ring
    have a2 : 1 - ((b : ℝ) - a) / (b + a) = (2 * a) / (b + a) := by field_simp; ring
    rw [a1, a2, div_div_div_cancel_right₀ h3]
    field_simp
  rw [e] at h
  have hl : (lrl a b : ℝ) = 2 * ∑ i ∈ range 10, (((b : ℝ) - a) / (b + a)) ^ (2 * i + 1) / (2 * i + 1) := by
    unfold lrl; push_cast; rfl
  have he : (lre a b : ℝ) = 2 * (((b : ℝ) - a) / (b + a)) ^ (2 * 10 + 1) / (1 - ((b : ℝ) - a) / (b + a)) := by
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
def Smax : ℚ := ∑ h ∈ Icc 6 60, max (cc h * loh h) (cc h * hih h)

theorem num_hi : Smax ≤ -(9927319 / 10 ^ 7 : ℚ) := by
  unfold Smax cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

theorem sum_log_upper : ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ≤ (Smax : ℝ) := by
  unfold Smax
  push_cast
  apply Finset.sum_le_sum
  intro h hh
  have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
  have := log_h_bounds h hh1
  exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).2

theorem rows_log_upper :
    ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ≤ -(9927319 / 10 ^ 7 : ℝ) := by
  have h2 : (Smax : ℝ) ≤ ((-(9927319 / 10 ^ 7 : ℚ) : ℚ) : ℝ) := by exact_mod_cast num_hi
  push_cast at h2
  exact sum_log_upper.trans h2

/-- the sharp tail of the rows part of table 4b (`d = 1`), every `t ≥ 240`. -/
theorem rows_sharp (t : ℕ) (ht : 240 ≤ t) :
    |((rcF 6 420 (wRow W4b) 1 t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 60, ((cc h : ℚ) : ℝ) * Real.log h| ≤
      ((56329789000000 / (420 * 420000000) : ℚ) : ℝ) / t +
        ((189122972557000000 / (840 * 420000000) : ℚ) : ℝ) / (t : ℝ) ^ 2 := by
  have H := sharp_tail_rcF 6 420 60 1 (wRow W4b) (by norm_num) (by norm_num)
    (fun k s hs => wRow_zero _ _ hs)
    cc mm BB RR (fun h hh => (bridge_h h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2).1)
    (fun h hh => (bridge_h h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2).2.1)
    (fun h hh => (bridge_h h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2).2.2.1)
    (fun h hh => (bridge_h h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2).2.2.2) t (by omega) (by omega)
  have h1 : ((∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) * (BB h + |cc h| / 2) : ℚ) : ℝ) ≤
      ((56329789000000 / (420 * 420000000) : ℚ) : ℝ) := Rat.cast_le.2 E1_le
  have h2 : ((∑ h ∈ Icc (6 : ℕ) 60, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) : ℚ) : ℝ) ≤
      ((189122972557000000 / (840 * 420000000) : ℚ) : ℝ) := Rat.cast_le.2 E2_le
  have ht0 : (0 : ℝ) < t := by
    have : (240 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  exact H.trans (add_le_add (div_le_div_of_nonneg_right h1 ht0.le)
    (div_le_div_of_nonneg_right h2 (by positivity)))

theorem rows_lower (t : ℕ) (ht : 240 ≤ t) :
    (9927319 / 10 ^ 7 : ℚ) - (3194 / 10 : ℚ) / t - (600000 : ℚ) / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t := by
  have H := abs_le.1 (rows_sharp t ht)
  have S := rows_log_upper
  have ht0 : (0 : ℚ) < t := by
    have : (240 : ℚ) ≤ t := by exact_mod_cast ht
    linarith
  have a1 : ((56329789000000 / (420 * 420000000) : ℚ) : ℝ) / t ≤ ((3194 / 10 : ℚ) : ℝ) / t := by
    apply div_le_div_of_nonneg_right _ (by exact_mod_cast ht0.le)
    exact_mod_cast (by norm_num : (56329789000000 / (420 * 420000000) : ℚ) ≤ 3194 / 10)
  have a2 : ((189122972557000000 / (840 * 420000000) : ℚ) : ℝ) / (t : ℝ) ^ 2 ≤ ((600000 : ℚ) : ℝ) / (t : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (by norm_num : (189122972557000000 / (840 * 420000000) : ℚ) ≤ 600000)
  have hlo : (((9927319 / 10 ^ 7 : ℚ) - (3194 / 10 : ℚ) / t - (600000 : ℚ) / (t : ℚ) ^ 2 : ℚ) : ℝ) ≤
      ((rcF 6 420 (wRow W4b) 1 t : ℚ) : ℝ) := by
    push_cast at a1 a2 H ⊢
    linarith [H.1, H.2, S]
  exact_mod_cast hlo

end R5LowTail

/-- THE PREMISE `hrow` OF `win_test` (parts/t4win/WinTest.lean) FOR TABLE 4b: no hypotheses. -/
theorem hrow4b : ∀ t : ℕ, 1950000 ≤ t →
    (9927319 / 10 ^ 7 : ℚ) - (3194 / 10 : ℚ) / t - (600000 : ℚ) / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t :=
  fun t ht => R5LowTail.rows_lower t (by omega)
