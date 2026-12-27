import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import parts.R5Rc
import parts.R5TailCheck
import parts.R5T2Frame
import parts.R5T2CostTail

/-!
# R5ChainCovD1 (task t98, package P4 part 1a), module `parts.r5p4a.R5ChainCovD1`
imports R5Rc, R5TailCheck, R5T2Frame, R5T2CostTail (+ Mathlib; not R5ChainFrame: no use of `anI`)

Root `cov2t_d1 : ∀ t, 19934 ≤ t → 99 / 100 ≤ rcF 6 420 W2 1 t` (old statement of parts/chaint3/CovD1.lean, premise-free).
 * t ≥ 122500: namespace `R5ChainD1Tail` = CovD1 l.1467-1589 (the other side of the log bounds, `cov2t_d1_tail`); everything before it (CovD1 l.777-1465, the loops, band facts,
   E1 / E2 bounds, log nodes) is `R5T2Tail.*` of R5T2CostTail (identical text), the generic sharp tail is `R5TC.*`.
 * 19934 ≤ t ≤ 122500: namespace `R5ChainD1Scan` = chaint3/ScanD1.lean (lower scan, 416 windows) without its copy of table 2 (data, `rt2W`, `W2`, `rcF`, `rangeVal_big`, `bv_mono`, `band_*`,
   `bv_step`, the packed IDX are R5T2Frame / R5T2Tail names; the table-2 facts `Wx_eq_W Wx_lo Wx_hi rt2_wx` are short aliases) and without the glue of the old CovD1 that identified the copy with the root data.
Wall time / peak RSS: see R5P4aStatus.lean.
-/

namespace R5ChainD1Tail

open Finset R5T2Tail
open R5TC (Dq sharp_tail_rcF log_ratio_bound)

/-! ## The other side of the log bounds -/

def Smx (h : ℕ) : ℚ := if 0 ≤ Cn h then cc h * hih h else cc h * loh h
def SmaxS : ℚ := ∑ h ∈ Icc 6 60, Smx h
def SmaxB : ℚ := (bandKeys.map Smx).sum

theorem sxS : SmaxS ≤ (((-995619 : ℚ) / 1000000) : ℚ) := by
  unfold SmaxS Smx cc loh hih LoI HiI incLo incHi lrl lre nodes bandKeys
  decide +kernel

theorem sxB : SmaxB ≤ (((-3502 : ℚ) / 1000000) : ℚ) := by
  unfold SmaxB Smx cc loh hih LoI HiI incLo incHi lrl lre nodes bandKeys
  decide +kernel

theorem le_Smx (h : ℕ) (hc : nodes.idxOf h < nodes.length ∧ nodes.getD (nodes.idxOf h) 0 = h) :
    (cc h : ℝ) * Real.log h ≤ (Smx h : ℝ) := by
  have h1 := log_h_bounds h hc
  unfold Smx
  by_cases hs : 0 ≤ Cn h
  · rw [if_pos hs]
    have hcc : (0 : ℝ) ≤ (cc h : ℝ) := by
      have : (0 : ℚ) ≤ cc h := by
        unfold cc; exact div_nonneg (by exact_mod_cast hs) (by norm_num)
      exact_mod_cast this
    push_cast
    exact mul_le_mul_of_nonneg_left h1.2 hcc
  · rw [if_neg hs]
    have hcc : (cc h : ℝ) ≤ 0 := by
      have : cc h ≤ (0 : ℚ) := by
        unfold cc
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.1 hs))) (by norm_num)
      exact_mod_cast this
    push_cast
    exact mul_le_mul_of_nonpos_left h1.1 hcc

theorem log_sum_upper :
    ∑ h ∈ Icc (6 : ℕ) 6000, (cF h : ℝ) * Real.log h ≤
      (((-995619 : ℚ) / 1000000 : ℚ) : ℝ) + (((-3502 : ℚ) / 1000000 : ℚ) : ℝ) := by
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    simp only [cF, if_neg hn]; simp)]
  have hS : ∑ h ∈ Icc 6 60, (cF h : ℝ) * Real.log h ≤ (SmaxS : ℝ) := by
    unfold SmaxS
    push_cast
    apply Finset.sum_le_sum
    intro h hh
    have hh' := mem_Icc.1 hh
    have := le_Smx h (nodes_cover.1 h (by omega) hh'.1)
    simp only [cF, if_pos (Or.inl hh'.2)]
    exact this
  have hB : (bandKeys.map (fun h => (cF h : ℝ) * Real.log h)).sum ≤ (SmaxB : ℝ) := by
    unfold SmaxB
    rw [lsum_cast]
    apply lsum_le
    intro h hh
    have := le_Smx h (nodes_cover.2 h hh)
    simp only [cF, if_pos (Or.inr hh)]
    exact this
  exact add_le_add (le_trans hS (Rat.cast_le.2 sxS)) (le_trans hB (Rat.cast_le.2 sxB))

theorem num_tail : (99 / 100 : ℚ) ≤ -(((-995619 : ℚ) / 1000000) + (((-3502 : ℚ) / 1000000)))
    - (8373 / 10) / 122500 - 33760000 / 122500 ^ 2 := by
  norm_num

theorem cov2t_d1_tail (t : ℕ) (ht : 122500 ≤ t) : 99 / 100 ≤ rcF 6 420 W2 1 t := by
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
    t (by omega) (by omega)
  have hE1 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) ≤ 8373 / 10 := by
    calc _ ≤ ((8373 / 10 : ℚ) : ℝ) := Rat.cast_le.2 E1_le
      _ = 8373 / 10 := by norm_num
  have hE2 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) ≤ 33760000 := by
    calc _ ≤ ((33760000 : ℚ) : ℝ) := Rat.cast_le.2 E2_le
      _ = 33760000 := by norm_num
  have hL := log_sum_upper
  have hnum := (Rat.cast_le (K := ℝ)).2 num_tail
  push_cast at hnum hL
  have htr : (122500 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have a1 : (8373 / 10 : ℝ) / (t : ℝ) ≤ 8373 / 10 / 122500 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : (33760000 : ℝ) / (t : ℝ) ^ 2 ≤ 33760000 / 122500 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have b1 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) / (t : ℝ) ≤
      (8373 / 10 : ℝ) / (t : ℝ) :=
    div_le_div_of_nonneg_right hE1 (by positivity)
  have b2 : ((∑ h ∈ Icc (6 : ℕ) 6000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) / (t : ℝ) ^ 2 ≤
      (33760000 : ℝ) / (t : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hE2 (by positivity)
  have := (abs_le.mp H).1
  have hF : (((99 / 100 : ℚ)) : ℝ) ≤ ((rcF 6 420 W2 1 t : ℚ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hF


end R5ChainD1Tail

namespace R5ChainD1Scan

open R5T2Tail (band_big bv_step)
open R5T2 (mem_divs)


theorem Wx_eq_W : ∀ g, g ∣ 420 → ∀ s, rt2Wx g s = rt2W g s :=
  fun g hg s => R5T2.rt2Wx_eq g (R5T2.mem_divs g hg) s

theorem Wx_lo : ∀ g, g ∣ 420 → ∀ s, s < 6 → rt2Wx g s = 0 :=
  fun g hg s hs => R5T2.rt2Wx_lo g (R5T2.mem_divs g hg) s hs

theorem Wx_hi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → rt2Wx g s = 0 := by
  intro g hg s hs
  unfold rt2Wx
  rw [if_neg (by omega)]
  by_cases h1 : g = 1
  · rw [if_pos h1]; exact band_big s hs
  · rw [if_neg h1]

theorem rt2_wx : ∀ d ∈ rt2Divs, ∀ t < 60, rt2Wx d t = rt2W d t := R5T2.rt2_wx

/-- `rcF` for `W2` is `Fn rt2Wx`. -/
def Fn (W : ℕ → ℕ → ℕ) (d t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t / 6), (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (10000 * ((j + 1 : ℕ) : ℚ))

theorem rcF_eq_Fn (d t : ℕ) : rcF 6 420 W2 d t = Fn rt2Wx d t := by
  unfold rcF Fn
  have hI : Finset.Icc 1 (t / 6) = Finset.Ico 1 (t / 6 + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  unfold W2
  rw [show d * (1 + j) = (j + 1) * d by ring, add_comm 1 j,
    Wx_eq_W _ (Nat.gcd_dvd_right _ _)]
  push_cast
  rw [div_div]

/-! ## Copies from parts/RelaxedRow1Cost.lean (denominator 100000 -> 10000, step ends up to 6000) -/

theorem Fn_nonneg (W : ℕ → ℕ → ℕ) (d t : ℕ) : 0 ≤ Fn W d t := by
  unfold Fn
  apply Finset.sum_nonneg
  intro j _
  positivity

theorem Fn_ext (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0) (d t N : ℕ)
    (hN : t / 6 ≤ N) :
    Fn W d t = ∑ j ∈ Finset.range N,
      (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (10000 * ((j + 1 : ℕ) : ℚ)) := by
  unfold Fn
  apply Finset.sum_subset (Finset.range_subset_range.2 hN)
  intro j _ hj
  rw [Finset.mem_range] at hj
  have h6 : t / (j + 1) < 6 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  rw [hlo _ (Nat.gcd_dvd_right _ _) _ h6]; simp

/-- the jump of `F` at `N`, one divisor `m` of `N` (`s = N / m` is the step end). -/
def Phi (W : ℕ → ℕ → ℕ) (d N m : ℕ) : ℚ :=
  ((W (Nat.gcd (m * d) 420) (N / m) : ℚ) - (W (Nat.gcd (m * d) 420) (N / m - 1) : ℚ)) / (10000 * (m : ℚ))

theorem Fn_succ (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t : ℕ) :
    Fn W d (t + 1) = Fn W d t + ∑ i ∈ Finset.range 5995,
      (if (6 + i) ∣ (t + 1) then Phi W d (t + 1) ((t + 1) / (6 + i)) else 0) := by
  rw [Fn_ext W hlo d (t + 1) (t + 1) (Nat.div_le_self _ _), Fn_ext W hlo d t (t + 1) (by omega)]
  have step1 : ∀ j ∈ Finset.range (t + 1),
      (W (Nat.gcd ((j + 1) * d) 420) ((t + 1) / (j + 1)) : ℚ) / (10000 * ((j + 1 : ℕ) : ℚ)) =
      (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (10000 * ((j + 1 : ℕ) : ℚ)) +
        (if (j + 1) ∣ (t + 1) then Phi W d (t + 1) (j + 1) else 0) := by
    intro j _
    have hs : (t + 1) / (j + 1) = t / (j + 1) + if (j + 1) ∣ t + 1 then 1 else 0 := Nat.succ_div
    by_cases hdv : (j + 1) ∣ t + 1
    · rw [if_pos hdv] at hs ⊢
      rw [hs]
      unfold Phi
      rw [hs, Nat.add_sub_cancel]
      ring
    · rw [if_neg hdv] at hs ⊢
      rw [hs]; simp
  rw [Finset.sum_congr rfl step1, Finset.sum_add_distrib]
  rw [add_right_inj]
  have hN0 : t + 1 ≠ 0 := by omega
  have e1 : ∑ j ∈ Finset.range (t + 1), (if (j + 1) ∣ (t + 1) then Phi W d (t + 1) (j + 1) else 0)
      = ∑ m ∈ (t + 1).divisors, Phi W d (t + 1) m := by
    rw [← Nat.filter_dvd_eq_divisors hN0, Finset.sum_filter,
      Finset.sum_range_succ' (fun a => if a ∣ t + 1 then Phi W d (t + 1) a else 0) (t + 1)]
    simp
  rw [e1, ← Nat.sum_div_divisors (t + 1) (Phi W d (t + 1))]
  have e3 : ∑ h ∈ (t + 1).divisors, Phi W d (t + 1) ((t + 1) / h) =
      ∑ h ∈ (Finset.Icc 6 6000).filter (fun h => h ∣ t + 1), Phi W d (t + 1) ((t + 1) / h) := by
    symm
    apply Finset.sum_subset
    · intro h hh
      rw [Finset.mem_filter, Finset.mem_Icc] at hh
      rw [Nat.mem_divisors]
      exact ⟨hh.2, hN0⟩
    · intro h hh hnot
      rw [Nat.mem_divisors] at hh
      have hdv := hh.1
      have hhpos : 0 < h := Nat.pos_of_dvd_of_pos hdv (by omega)
      have hdd : (t + 1) / ((t + 1) / h) = h := Nat.div_div_self hdv hN0
      unfold Phi
      rw [hdd]
      have hg : Nat.gcd ((t + 1) / h * d) 420 ∣ 420 := Nat.gcd_dvd_right _ _
      have hout : h < 6 ∨ 6000 < h := by
        by_contra hcon
        push Not at hcon
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hcon.1, hcon.2⟩, hdv⟩)
      rcases hout with h6 | h60
      · rw [hlo _ hg _ h6, hlo _ hg _ (by omega)]; simp
      · rw [hhi _ hg _ (by omega), hhi _ hg _ (by omega)]; simp
  rw [e3, Finset.sum_filter]
  have e4 : ∑ h ∈ Finset.Icc 6 6000, (if h ∣ t + 1 then Phi W d (t + 1) ((t + 1) / h) else 0) =
      ∑ i ∈ Finset.range 5995, (if (6 + i) ∣ t + 1 then Phi W d (t + 1) ((t + 1) / (6 + i)) else 0) := by
    have := Finset.sum_Ico_eq_sum_range (fun h => if h ∣ t + 1 then Phi W d (t + 1) ((t + 1) / h) else 0) 6 6001
    have hI : Finset.Icc 6 6000 = Finset.Ico 6 6001 := by ext; simp; omega
    rw [hI]
    have e6 : (6001 : ℕ) - 6 = 5995 := rfl
    rw [e6] at this
    exact this
  exact e4


/-- `sumR f k = f 0 + ... + f (k-1)`; written with `Nat.rec` (the kernel runs it about 4 times faster than
the structural-recursion compilation). -/
noncomputable def sumR (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun k ih => ih + f k) k

theorem sumR_cast (f : ℕ → ℕ) (k : ℕ) : ((sumR f k : ℕ) : ℚ) = ∑ i ∈ Finset.range k, (f i : ℚ) := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    have : sumR f (k + 1) = sumR f k + f k := rfl
    rw [this, Nat.cast_add, ih, Finset.sum_range_succ]

theorem ceil_ge (x m : ℕ) (hm : 0 < m) : (x : ℚ) / m ≤ (((x + (m - 1)) / m : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hm)]
  have h1 := Nat.div_add_mod (x + (m - 1)) m
  have h2 := Nat.mod_lt (x + (m - 1)) hm
  generalize (x + (m - 1)) / m = c at *
  generalize (x + (m - 1)) % m = r at *
  have : x ≤ c * m := by
    have : m * c = c * m := mul_comm _ _
    omega
  exact_mod_cast this

theorem floor_le (a m : ℕ) (hm : 0 < m) : ((a / m : ℕ) : ℚ) ≤ (a : ℚ) / m := by
  rw [le_div_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast Nat.div_mul_le_self a m


def Psi (W : ℕ → ℕ → ℕ) (d h m : ℕ) : ℚ :=
  ((W (Nat.gcd (m * d) 420) h : ℚ) - (W (Nat.gcd (m * d) 420) (h - 1) : ℚ)) / (10000 * (m : ℚ))

theorem Phi_eq_Psi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hdv : h ∣ N) (hN : 0 < N) :
    Phi W d N (N / h) = Psi W d h (N / h) := by
  have hdd : N / (N / h) = h := Nat.div_div_self hdv (by omega)
  unfold Phi Psi
  rw [hdd]

theorem ite_Phi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hN : 0 < N) :
    (if h ∣ N then Phi W d N (N / h) else 0) = (if h ∣ N then Psi W d h (N / h) else 0) := by
  by_cases hdv : h ∣ N
  · rw [if_pos hdv, if_pos hdv, Phi_eq_Psi W d N h hdv hN]
  · rw [if_neg hdv, if_neg hdv]

/-! ## Window lemma: `F(t0 + L) = F(t0) + ` all jumps at multiples of the step ends in `(t0, t0+L]` -/

theorem Fn_succ' (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t : ℕ) :
    Fn W d (t + 1) = Fn W d t + ∑ h ∈ Finset.Icc 6 6000,
      (if h ∣ t + 1 then Psi W d h ((t + 1) / h) else 0) := by
  rw [Fn_succ W hlo hhi d t, add_right_inj]
  have hI : Finset.Icc 6 6000 = Finset.Ico 6 6001 := by ext; simp; omega
  rw [hI, Finset.sum_Ico_eq_sum_range (fun h => if h ∣ t + 1 then Psi W d h ((t + 1) / h) else 0) 6 6001]
  have e : (6001 : ℕ) - 6 = 5995 := rfl
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [ite_Phi W d (t + 1) (6 + i) (by omega)]

/-- all the jumps in `(t0, t1]`. -/
def EV (W : ℕ → ℕ → ℕ) (d t0 t1 : ℕ) : ℚ :=
  ∑ h ∈ Finset.Icc 6 6000, ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), Psi W d h k

theorem EV_succ (W : ℕ → ℕ → ℕ) (d t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    EV W d t0 (t1 + 1) = EV W d t0 t1 + ∑ h ∈ Finset.Icc 6 6000,
      (if h ∣ t1 + 1 then Psi W d h ((t1 + 1) / h) else 0) := by
  unfold EV
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have hh6 : 6 ≤ h := (Finset.mem_Icc.1 hh).1
  have hab : t0 / h ≤ t1 / h := Nat.div_le_div_right h01
  have hs : (t1 + 1) / h = t1 / h + if h ∣ t1 + 1 then 1 else 0 := Nat.succ_div
  by_cases hdv : h ∣ t1 + 1
  · have hs1 : (t1 + 1) / h = t1 / h + 1 := by rw [hs, if_pos hdv]
    rw [if_pos hdv, hs1, Finset.sum_Ioc_succ_top hab]
  · rw [if_neg hdv] at hs ⊢
    rw [hs]; simp

theorem EV_zero (W : ℕ → ℕ → ℕ) (d t0 : ℕ) : EV W d t0 t0 = 0 := by
  unfold EV; simp

theorem Fn_window (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t0 : ℕ) :
    ∀ L, Fn W d (t0 + L) = Fn W d t0 + EV W d t0 (t0 + L) := by
  intro L
  induction L with
  | zero => simp [EV_zero]
  | succ L ih =>
    rw [show t0 + (L + 1) = t0 + L + 1 by ring, Fn_succ' W hlo hhi, EV_succ W d t0 (t0 + L) (by omega), ih]
    ring

/-! ## The kernel part: packed jump tables, event sums -/

theorem sumR_nat (f : ℕ → ℕ) (k : ℕ) : sumR f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    have : sumR f (k + 1) = sumR f k + f k := rfl
    rw [this, ih, Finset.sum_range_succ]

theorem sum_Ioc_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ i ∈ Finset.range c, f (a + 1 + i) = ∑ k ∈ Finset.Ioc a (a + c), f k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show a + (c + 1) = (a + c) + 1 by ring,
      Finset.sum_Ioc_succ_top (by omega)]
    rw [show a + 1 + c = a + c + 1 by ring]

theorem sum_Ioc_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.range (b - a), f (a + 1 + i) = ∑ k ∈ Finset.Ioc a b, f k := by
  have := sum_Ioc_shift f a (b - a)
  rwa [show a + (b - a) = b by omega] at this

def IDX : ℕ := R5T2.IDX

def gcls (g : ℕ) : ℕ := Nat.land (Nat.shiftRight IDX (5 * g)) 31

def fld (x g : ℕ) : ℕ := Nat.land (Nat.shiftRight x (15 * gcls g)) 32767

def posE (pp d k : ℕ) : ℕ := (fld pp (Nat.gcd (k * d) 420) * 10000000000000 + (k - 1)) / k

def negE (nn d k : ℕ) : ℕ := fld nn (Nat.gcd (k * d) 420) * 10000000000000 / k

def posL (pp d k : ℕ) : ℕ := fld pp (Nat.gcd (k * d) 420) * 10000000000000 / k

def negU (nn d k : ℕ) : ℕ := (fld nn (Nat.gcd (k * d) 420) * 10000000000000 + (k - 1)) / k

noncomputable def evP (t0 t1 d h pp : ℕ) : ℕ :=
  bif pp == 0 then 0 else sumR (fun i => posL pp d (t0 / h + 1 + i)) (t1 / h - t0 / h)
noncomputable def evN (t0 t1 d h nn : ℕ) : ℕ :=
  bif nn == 0 then 0 else sumR (fun i => negU nn d (t0 / h + 1 + i)) (t1 / h - t0 / h)

/-- the step ends `h` (jump of some `W_g` at `h`), with the packed positive and negative parts
(15 bits per divisor class). -/
def Hs : List (ℕ × ℕ × ℕ) := [
  (6, 1035828704399753983018742674287612855561086378192804960002105497002932757451503330262986211093583441070434065, 0),
  (7, 397723350962625992359788123644921060155373765095346831430676857035403372499631073557375063272661056350257152, 142285319254814140936484026378675701170098157157139125091685479228923653701553356800),
  (8, 7510551644887535519326574148980367986393353922611178435343604547162036940263909333828680810496, 207570285796535987801112889583742789584837795786897550553264597410884156233337912522964992),
  (9, 1771674009600, 358371237366060928578656462811335359257769543035448025635386728878984462441350943073315065313664754030673920),
  (10, 2786895119804292973809267130003661400251655904851164996795812919830517963834470825984, 358368953305597651382598735643934789257660970313882707930303892481174025847822085501246291780351380431044608),
  (11, 19191697386382238148460544, 242407286393343667223592056857258354723373985465550995265945109508464139564235183870357143552),
  (12, 0, 517916461803236989242687616873731492250448474153864407674875922617030257080096197959556096788264290494976904),
  (13, 25648191590960633026291401189053478834326828744515127130063310829495554714632192, 18426612643468023992712058412443721361074875382366208),
  (14, 36935126933996376518693810669216894022882887858880584299111946041425920, 198895402887491674111375504260688978486267435574233003939415755546842051219075472884557863091830716697215700),
  (15, 279073928757824593818814749317525484658484115775210227851501363665897790394737183654779289600, 123794003928538027489912422400),
  (16, 103820702845258463669502359060487632781944604574165425878324045231909783741986685189160960, 279073928757824593818851684444459481035002809585879444745524247139302308465745738937030148096),
  (17, 36183818732914580036321896294252544, 7808618320704200054594243368510725009854689292314319438072970387808111588830963826688),
  (18, 1200888094510765070839394249809404466270460063774503115040337432816708246415649800192, 103816225600545912184534224363126674861160101988327470805522046158069836464405574528896208),
  (19, 534992800398158109328540961335066973135432856370825831993757807589833028742686965760, 0),
  (20, 13117824080863570490665155208671715932303563141141424175173144151832357470895603392909096340658441651486720, 85570870721536130708273105886200307758124296397146979870962656751911610),
  (21, 65610822082125154569653583872, 13117824080863423824076595006568413413946710025755080684929406611163851159247704090276781893955536532209963),
  (22, 26798186987147735955899012996497512889595321556005504290285688828461755, 146666590296082998211328089565475227595705724343947410045802112353515453582960243237120376832),
  (24, 171519180696412370373671617064260447525793922559270463709896601210191872, 1723212534860493411359821660309),
  (25, 2264714504259702464776980688268933248733026462796580535635847612989440, 67080641557180114797218299637909141952971931648),
  (26, 88489356947789267692567686832861623669073739776, 124986391733129414810101233364382292075129307874201266469619481467420672),
  (27, 380581626112244075170917328426453198944185679880216017711906468745804159617456132456596969321459089408, 88489356947780262302703665491193391089469882918),
  (28, 12852921905342462994031424029047589929309569405289161995423782543682149894062080, 114795452908727424245692150240529587408347180066564711136847829586149376),
  (29, 0, 3187590725001048825385361816472663313655524056223407144960),
  (30, 417370271508527815369019676403939503569161466852015464749926699827838426210443460608, 380581626112244074840828240440408718315437499670756157491043271035565367954499726101491535833410306048),
  (31, 10546435989861396360828254055323620812230291068846287830968566079188436036517467521400544077807616, 1846355183224909596429295439892411471983332733243118808625266428039789543424),
  (32, 28633003552779632118181252141547094613867075704306564272634575269658624, 722809421899264495066701301823670841979758727117985983097623762936897987668525187072),
  (33, 291191176335595783738576043409623748003273399804004139008, 10546435989861421023616924930593248968276968708335147439056352259267931562270517895658754249949184),
  (34, 4368862807829129811629709438552535825607239389346968020975616, 366947516573827513088504167686056311699683445004571310432125452288),
  (35, 7753176881390080269940241423830739123699712, 4368862807829129811629709438552771037010344569458028821086208),
  (36, 120298789863065656371686148034591113655078784816558869885942013156035867466014636366060996086138996196, 183433463418318390460725374318687551488),
  (37, 1178906594175122861754144210765282982652148711424, 444286230476725631381841679290551122084052359346368897881689030656),
  (38, 9435981333502723928133455280456870735773000547889200368386263587225600, 120298789863065656371686148034541830401946987123992628937833474304015012472742529008160651579190411264),
  (39, 18971375900641885458197870183823426822714860538849049391623319995356007823046606848, 16984792738320749365664300016249746018551789568311081041880185703596032),
  (40, 5447225444031503359363574497724128824159500705114797410462820518348085906304682791536197103801695356190720, 18971375900642047217877873087662194824770276405402591835091266616646703246758380221),
  (41, 1629628783211354346034648196572835665754883595999605935268174971049721273269821082019542597632, 51380916937414555718153603256429194194521686016),
  (42, 854016865249705935878429005747272943920272844484213727567028420608, 5447225444033132988146290699159156760717852337115041066930595118167616322061286348824712419952945385538343),
  (43, 0, 495152911006753211312981277047497375950370592654166223235405042393780289845992620032),
  (44, 2079262798786325070507481492859418421197067135966124143430207457909989759536049684480, 43242097274985361343855539741786112),
  (45, 1510626413443583226062323984031422285013680164496744708190695849984, 2079262798786325070003957098319129372297646566103574888905482085333400217254874841088),
  (46, 2085924841690211268663975570392467273556399114933645805415928791378474130132704585176800296960, 2014150807983872274961756575389404444382090480879935404794101891072),
  (47, 0, 2085924841690211268663975570392467273556399114933701731503497265410603957495573372026816036864),
  (48, 343381903801620607705824217819309352947960286624004090898488296853609545637520474112, 688294138250287644672),
  (49, 2899963215158453526047445755027742842878859990335488, 343381903801620607705824217819309352245746538150783727548537960304199117060171628544),
  (50, 115924288413499632572266720596882421812757875363293999192463440234494345596145517362246671422806786550, 2899961787910760823900657703588328980152824088231936),
  (51, 626055404721182220242299313348085714972995172661090755829312378813324822966802841600, 115924288413499631991742618037233932363717979837340259834198954643773681023866538324253487941458624512),
  (52, 11863549778295651529561577412700795949395784070393413313306869832351744, 1206579507280823915141386805000219636464459562023193813454308298288511726722375221750),
  (53, 4259671573410147456944676524892859739570137666818473527641202753536000, 1816637031282611470573339922168263673721067495925252507174264897536),
  (54, 1881960489732381391704473274743609390973288377233986120126898541349893902963633094656, 22915954667078390194854250965110444186658662867730612800697764168073216),
  (55, 1324202038340085465628108796612222160484157713980648302191051476882362444075665195008, 15090112745116842795416754958794752),
  (56, 65617521743490357731175066813528640960595084545111664247160071851324129720756939290823050415907274752, 3206162528072466857332582071355831551457411376968724365976150473633572049480214118400),
  (57, 14127012053586935300905202253821154403727974870225550495895928075976704, 65617521743490357731175066813528640960595084545111664247195221658697594980278852034272321556957265920),
  (58, 128349355471054071288087596239473339388653397519419229341191503872, 14127012053586935300904347341033783682786346115406438084497685056847872),
  (59, 2403673328715726989056087419939466433547710516435259062265574269773579533577980215296, 128349355471054071573571587689751326777897752335276135719072956416),
  (60, 0, 2403673328715726989056087419939466434117241669291671836016790901885324033264134914048),
  (1200, 56, 0),
  (1248, 85, 0),
  (1297, 63, 0),
  (1348, 0, 6),
  (1401, 0, 43),
  (1457, 29, 0),
  (1515, 0, 24),
  (1575, 8, 0),
  (1638, 0, 25),
  (1703, 0, 30),
  (1771, 0, 11),
  (1841, 0, 13),
  (1914, 46, 0),
  (1990, 11, 0),
  (2069, 0, 29),
  (2151, 0, 10),
  (2419, 0, 23),
  (2515, 23, 0),
  (2615, 0, 51),
  (2719, 6, 0),
  (2827, 21, 0),
  (3057, 0, 25),
  (3179, 38, 0),
  (3306, 21, 0),
  (3438, 0, 15),
  (3575, 3, 0),
  (3718, 0, 39),
  (3866, 0, 23),
  (4020, 0, 14),
  (4180, 3, 0),
  (4347, 2, 0),
  (4700, 30, 0),
  (4888, 0, 4),
  (5083, 0, 16),
  (5286, 0, 15),
  (5497, 7, 0),
  (5716, 27, 0),
  (5944, 0, 15),
  (6000, 0, 48)
]

noncomputable def PL (t0 t1 d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evP t0 t1 d e.1 e.2.1 + PL t0 t1 d r

noncomputable def NL (t0 t1 d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evN t0 t1 d e.1 e.2.2 + NL t0 t1 d r

def okE (e : ℕ × ℕ × ℕ) : Bool :=
  rt2Divs.all fun g => decide (rt2Wx g e.1 + fld e.2.2 g = rt2Wx g (e.1 - 1) + fld e.2.1 g)

theorem Hs_ok : Hs.all okE = true := by decide +kernel
theorem Hs_range : Hs.all (fun e => decide (6 ≤ e.1 ∧ e.1 ≤ 6000)) = true := by decide +kernel
theorem Hs_nodup : (Hs.map (fun e => e.1)).Nodup := by decide +kernel

def okS (i : ℕ) : Bool := decide (i < 6) || Hs.any (fun e => e.1 == i) ||
    rt2Divs.all (fun g => decide (rt2Wx g i = rt2Wx g (i - 1)))

theorem comp_small : ∀ i, i < 61 → okS i = true := by decide +kernel

theorem band_in : ∀ e ∈ rt2Band, e.1 ≤ 60 ∨ Hs.any (fun x => x.1 == e.1) = true ∨
    rt2BandVal rt2Band e.1 0 = rt2BandVal rt2Band (e.1 - 1) 0 := by decide +kernel

theorem Hs_comp (h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 6000) (hn : h ∉ Hs.map (fun e => e.1)) :
    ∀ g ∈ rt2Divs, rt2Wx g h = rt2Wx g (h - 1) := by
  have h2 : Hs.any (fun e => e.1 == h) = false := by
    rw [Bool.eq_false_iff]
    intro hh
    rw [List.any_eq_true] at hh
    obtain ⟨e, he, hee⟩ := hh
    apply hn
    rw [List.mem_map]
    exact ⟨e, he, by simpa using hee⟩
  intro g hg
  by_cases hs : h < 61
  · have h1 := comp_small h hs
    unfold okS at h1
    simp only [h2, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · omega
    · simpa using (List.all_eq_true.1 h1) g hg
  · unfold rt2Wx
    simp only [show ¬ h < 60 by omega, show ¬ h - 1 < 60 by omega, if_false]
    by_cases hg1 : g = 1
    · simp only [hg1, if_true]
      by_cases hb : ∃ e ∈ rt2Band, e.1 = h
      · obtain ⟨e, he, hne⟩ := hb
        rcases band_in e he with h3 | h3 | h3
        · omega
        · rw [hne, h2] at h3; exact absurd h3 (by decide)
        · rw [hne] at h3; exact h3
      · push_neg at hb
        exact bv_step rt2Band 0 h (by omega) hb
    · simp only [hg1, if_false]

/-! ## Soundness of the event sums -/

theorem term_bound (d h pp nn k : ℕ) (hk : 0 < k)
    (hok : ∀ g ∈ rt2Divs, rt2Wx g h + fld nn g = rt2Wx g (h - 1) + fld pp g) :
    (posL pp d k : ℚ) - (negU nn d k : ℚ) ≤ (100000000000000000 : ℚ) * Psi rt2Wx d h k := by
  have hg := mem_divs (Nat.gcd (k * d) 420) (Nat.gcd_dvd_right _ _)
  have h1 := hok _ hg
  unfold Psi posL negU
  generalize Nat.gcd (k * d) 420 = g at *
  have p1 := ceil_ge (fld nn g * 10000000000000) k hk
  have p2 := floor_le (fld pp g * 10000000000000) k hk
  push_cast at p1 p2
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have h1q : (rt2Wx g h : ℚ) + fld nn g = rt2Wx g (h - 1) + fld pp g := by exact_mod_cast h1
  have e : (100000000000000000 : ℚ) * (((rt2Wx g h : ℚ) - rt2Wx g (h - 1)) / (10000 * (k : ℚ))) =
      (fld pp g : ℚ) * 10000000000000 / k - (fld nn g : ℚ) * 10000000000000 / k := by
    have : (rt2Wx g h : ℚ) - rt2Wx g (h - 1) = (fld pp g : ℚ) - fld nn g := by linarith
    rw [this]; field_simp; ring
  rw [e]
  linarith

theorem fld_zero (g : ℕ) : fld 0 g = 0 := by
  unfold fld
  have : Nat.shiftRight 0 (15 * gcls g) = 0 := Nat.zero_shiftRight _
  rw [this]
  exact Nat.zero_and _

theorem evP_eq (t0 t1 d h pp : ℕ) (h01 : t0 ≤ t1) :
    evP t0 t1 d h pp = ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), posL pp d k := by
  unfold evP
  by_cases hp : pp = 0
  · subst hp
    rw [beq_self_eq_true, cond_true]
    symm
    apply Finset.sum_eq_zero
    intro k _
    unfold posL
    rw [fld_zero, Nat.zero_mul, Nat.zero_div]
  · rw [beq_eq_false_iff_ne.2 hp, cond_false, sumR_nat]
    exact sum_Ioc_eq (fun k => posL pp d k) _ _ (Nat.div_le_div_right h01)

theorem evN_eq (t0 t1 d h nn : ℕ) (h01 : t0 ≤ t1) :
    evN t0 t1 d h nn = ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), negU nn d k := by
  unfold evN
  by_cases hp : nn = 0
  · subst hp
    rw [beq_self_eq_true, cond_true]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    unfold negU
    have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hk).1
    rw [fld_zero, Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · rw [beq_eq_false_iff_ne.2 hp, cond_false, sumR_nat]
    exact sum_Ioc_eq (fun k => negU nn d k) _ _ (Nat.div_le_div_right h01)

theorem entry_bound (d h pp nn : ℕ)
    (hok : ∀ g ∈ rt2Divs, rt2Wx g h + fld nn g = rt2Wx g (h - 1) + fld pp g) (t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    (evP t0 t1 d h pp : ℚ) - (evN t0 t1 d h nn : ℚ) ≤
      (100000000000000000 : ℚ) * ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), Psi rt2Wx d h k := by
  rw [evP_eq t0 t1 d h pp h01, evN_eq t0 t1 d h nn h01, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have := (Finset.mem_Ioc.1 hk).1
  exact term_bound d h pp nn k (Nat.lt_of_le_of_lt (Nat.zero_le _) this) hok

theorem list_bound (d t0 t1 : ℕ) (h01 : t0 ≤ t1) : ∀ l : List (ℕ × ℕ × ℕ), l.all okE = true →
    (PL t0 t1 d l : ℚ) - (NL t0 t1 d l : ℚ) ≤
      (100000000000000000 : ℚ) * (l.map (fun e => ∑ k ∈ Finset.Ioc (t0 / e.1) (t1 / e.1),
        Psi rt2Wx d e.1 k)).sum := by
  intro l
  induction l with
  | nil => intro _; simp [PL, NL]
  | cons e r ih =>
    intro hall
    rw [List.all_cons, Bool.and_eq_true] at hall
    have hok : ∀ g ∈ rt2Divs, rt2Wx g e.1 + fld e.2.2 g = rt2Wx g (e.1 - 1) + fld e.2.1 g := by
      have := hall.1
      unfold okE at this
      rw [List.all_eq_true] at this
      intro g hg
      simpa using this g hg
    have h1 := entry_bound d e.1 e.2.1 e.2.2 hok t0 t1 h01
    have h2 := ih hall.2
    rw [List.map_cons, List.sum_cons, mul_add]
    have : (PL t0 t1 d (e :: r) : ℚ) - (NL t0 t1 d (e :: r) : ℚ) =
        ((evP t0 t1 d e.1 e.2.1 : ℚ) - (evN t0 t1 d e.1 e.2.2 : ℚ)) +
        ((PL t0 t1 d r : ℚ) - (NL t0 t1 d r : ℚ)) := by
      simp only [PL, NL]; push_cast; ring
    rw [this]
    linarith

theorem EV_bound (d t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    (PL t0 t1 d Hs : ℚ) - (NL t0 t1 d Hs : ℚ) ≤ (100000000000000000 : ℚ) * EV rt2Wx d t0 t1 := by
  have hsub : (Hs.map (fun e => e.1)).toFinset ⊆ Finset.Icc 6 6000 := by
    intro h hh
    rw [List.mem_toFinset, List.mem_map] at hh
    obtain ⟨e, he, rfl⟩ := hh
    have := List.all_eq_true.1 Hs_range e he
    simp only [decide_eq_true_eq] at this
    exact Finset.mem_Icc.2 this
  have hEV : EV rt2Wx d t0 t1 = (Hs.map (fun e => ∑ k ∈ Finset.Ioc (t0 / e.1) (t1 / e.1),
      Psi rt2Wx d e.1 k)).sum := by
    unfold EV
    rw [← Finset.sum_subset hsub]
    · rw [List.sum_toFinset _ Hs_nodup, List.map_map]; rfl
    · intro h hh hn
      apply Finset.sum_eq_zero
      intro k _
      have hn' : h ∉ Hs.map (fun e => e.1) := by
        intro hc; exact hn (List.mem_toFinset.2 hc)
      have h6 := (Finset.mem_Icc.1 hh).1
      have h60 := (Finset.mem_Icc.1 hh).2
      have hg := mem_divs (Nat.gcd (k * d) 420) (Nat.gcd_dvd_right _ _)
      have := Hs_comp h h6 h60 hn' _ hg
      unfold Psi
      generalize Nat.gcd (k * d) 420 = g at *
      have hq : (rt2Wx g h : ℚ) = rt2Wx g (h - 1) := by exact_mod_cast this
      rw [hq]; simp
  rw [hEV]
  exact list_bound d t0 t1 h01 Hs (by simpa using Hs_ok)

theorem PL_mono (t0 t1 t1' d : ℕ) (h01 : t0 ≤ t1) (h : t1 ≤ t1') :
    ∀ l : List (ℕ × ℕ × ℕ), PL t0 t1 d l ≤ PL t0 t1' d l := by
  intro l
  induction l with
  | nil => simp [PL]
  | cons e r ih =>
    simp only [PL]
    apply Nat.add_le_add _ ih
    rw [evP_eq _ _ _ _ _ h01, evP_eq _ _ _ _ _ (le_trans h01 h)]
    apply Finset.sum_le_sum_of_subset
    exact Finset.Ioc_subset_Ioc_right (Nat.div_le_div_right h)

theorem NL_mono (t0 t1 t1' d : ℕ) (h01 : t0 ≤ t1) (h : t1 ≤ t1') :
    ∀ l : List (ℕ × ℕ × ℕ), NL t0 t1 d l ≤ NL t0 t1' d l := by
  intro l
  induction l with
  | nil => simp [NL]
  | cons e r ih =>
    simp only [NL]
    apply Nat.add_le_add _ ih
    rw [evN_eq _ _ _ _ _ h01, evN_eq _ _ _ _ _ (le_trans h01 h)]
    apply Finset.sum_le_sum_of_subset
    exact Finset.Ioc_subset_Ioc_right (Nat.div_le_div_right h)

theorem window_sound (d t0 L V : ℕ) (hV : (V : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx d t0)
    (hN : NL t0 (t0 + L) d Hs ≤ V) :
    (∀ t, t0 ≤ t → t ≤ t0 + L →
      ((V - NL t0 (t0 + L) d Hs : ℕ) : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx d t) ∧
    ((V + PL t0 (t0 + L) d Hs - NL t0 (t0 + L) d Hs : ℕ) : ℚ) ≤
      (100000000000000000 : ℚ) * Fn rt2Wx d (t0 + L) := by
  constructor
  · intro t ht0 ht1
    obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le ht0
    rw [Fn_window rt2Wx Wx_lo Wx_hi d t0 L']
    have h1 := EV_bound d t0 (t0 + L') (by omega)
    have h2 : NL t0 (t0 + L') d Hs ≤ NL t0 (t0 + L) d Hs := NL_mono t0 _ _ d (by omega) (by omega) Hs
    have h3 : (NL t0 (t0 + L') d Hs : ℚ) ≤ (NL t0 (t0 + L) d Hs : ℚ) := by exact_mod_cast h2
    have h4 : (0 : ℚ) ≤ (PL t0 (t0 + L') d Hs : ℚ) := by positivity
    rw [Nat.cast_sub hN]
    linarith
  · rw [Fn_window rt2Wx Wx_lo Wx_hi d t0 L]
    have h1 := EV_bound d t0 (t0 + L) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    linarith

noncomputable def scanL (B d : ℕ) : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, V => some V
  | L :: ls, t0, V =>
    if B + NL t0 (t0 + L) d Hs ≤ V then
      scanL B d ls (t0 + L) (V + PL t0 (t0 + L) d Hs - NL t0 (t0 + L) d Hs)
    else none

theorem scanL_sound (B d : ℕ) : ∀ (l : List ℕ) (t0 V V' : ℕ),
    (V : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx d t0 → scanL B d l t0 V = some V' →
    (∀ t, t0 < t → t ≤ t0 + l.sum → (B : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx d t) ∧
    (V' : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx d (t0 + l.sum) := by
  intro l
  induction l with
  | nil =>
    intro t0 V V' hV h
    simp only [scanL, Option.some.injEq] at h
    subst h
    simp only [List.sum_nil, Nat.add_zero]
    exact ⟨fun t h1 h2 => by omega, hV⟩
  | cons L ls ih =>
    intro t0 V V' hV h
    simp only [scanL] at h
    split_ifs at h with hc
    obtain ⟨hw1, hw2⟩ := window_sound d t0 L V hV (by omega)
    obtain ⟨ih1, ih2⟩ := ih (t0 + L) _ V' hw2 h
    rw [List.sum_cons, ← Nat.add_assoc]
    refine ⟨?_, ih2⟩
    intro t ht1 ht2
    by_cases htl : t ≤ t0 + L
    · have := hw1 t (by omega) htl
      have hc' : (B : ℚ) ≤ ((V - NL t0 (t0 + L) d Hs : ℕ) : ℚ) := by
        exact_mod_cast (by omega : B ≤ V - NL t0 (t0 + L) d Hs)
      linarith
    · exact ih1 t (by omega) (by omega)

/-! ## The start value: `F(540000)` by the direct sum (chunks of 10000 terms), rounded up -/

/-- packed `rt2Wx g s`, `s < 60` (15 bits, 900 bits per divisor class). -/
def PK : ℕ := 21636371186781154507189324087300458780855882019842938938603771322308056392782658032906504283919351581699717645418603378260407762624105776223643746266693294816310992509074373454014398717655299554355605603099916073454318949716206662728695443196402384708130628597547676603363834233420935286601334065763680925637306902984410546473343757492160723442755056304645408928381345223951131899680494095172934379599405538338136093775383249295907174910613011305024848977261044809782429396038533769760037158156535423308034942361252629469052119579224257960238413859497359953191553694431014841701620792715814333249779101996260376075253990573066523954425968142705588968817468774229100109014706038999647634084648674927212523029133542402453207804080070803985727605916555504039892803150268513166368663773020883927228814307230338196901997186978181527310970578931841960257149840961379382828652554631207739261107591379474769632039343589775141999968259951167519753339691111846458012970372070646004790077480523674605692084708496734261404184172185445715656643370199539898428443212360651902192174138409349095677027957075399038455655900095204958725251182489709357498185215330593551265956713861842564778778661611583207034518216885484203649761773412402758712134291630672262760538695503929935480685541661752448073094562895025699328676945436916167416268071140502925413793066982289876920314491938922039951360300120955972025063473551113740104043463534444089542577392264598027596906743335763743164215341367436954227352271059032991706998011851655053589283781878200564662678859471605995227601228054258161081188437471051424260039536413141224972763762373731544155093768684883326490316961110468012563282233013244854169138282020500983981802350681370394291382987963670617258436125528372018549610123780564685487356270756609895493484906796249808999984879716599184740293369146901001929378938355762522277234728864190137615754393453802129816911212980544846866842905811290238408672722748790700838437394073550259846740966898414458063548504477942522636334467850523866018852489379755081905613118819660230053507059987287023913166090877445287501360281697162012227275330666045717675348457562110752695786906477196992745562388451744153278019926312155204631266553287370159591434677979546830067324595877779550755112756405003384740250142717822157497184127746886900080153446078348622775834481344558271629042749130860085102926032100805397155080142490225641680963353056951364941585702483865104965160471278409531242130126011035030934544055100299788154900108239509612384752966388416814955449128962605833227049341992894461633108012896306595648259195598185260810993700442856328894190777494898299507883655471679906508973317143097008544140340707450300418406894894748289831215714041848124709471915125319038917733343771872093036663906073694552064254528603005748075229884974142198441987064073438268527950316058704331766905374807268918125556334937060482056010714314987242418373713413493921380284646025962893767532533145332332112110406741518636647044546384387000537079608553119979359942081120425906721242010680112984126067324404768655901268897819462686350875719798335675828395139778965776865171414922870898585617833080194782315058034469047801760462345319637073098587099938819440443454101688556429721647764304690518319608084552101932479648795431136186952094689192516832085392659463273235498562097112254941706931750717748410485568514741095073349085602435342230015958907333725529993453948170406752539769188996070278018955801229362204509088825392291265225531737722871303973956345713647926656635602293603066159094027261702019824189259168547549782880603625760237091099048960619132617710673219493038207047862929370198124876546091181380769048166944347506743438124851456660684417970285052257880418113645888938136284377861287712339377329080208885265174628336956110943250575024736353076982043624743436528933809228201978587748353480600726265338821973119274025355416534854018361427824546648841127142275372576535580484823498378439287177944258719683223995016153702412028678167647936570440809117360127977211815280483659128947780215923467595417922376503089595755159403875188680170162290044545748401779225830095399523218167193695242919317429635935159742094220518666629400780625476929388344567015255793025405730776929876873306250840036774009375613966627540274054143328772871710174270462912481420216941069871480875150467822473651995895334785978808553577494372984462735116192344801342336090320528764214964112553312959512927140940339370545898850140948270228237286750406751026603174371397057113766265880760543207435483397582104352671014964940829884912011468983253151203066981582604986180209864848272445470736430910925439068811563210637429639890334747834890073534664298735754266026913274204439494369662939268209860528655147486446337623975888873566164859686472008799727473811698021358716359714745920689034702959048288625851575855216470604415185256915636352940715614022506570309182517614449902811831768467789135956667268352485512538626116004906138775828936403283818500015324408435119670750674222734793091945576865550904570426637739360707301967381090820296830193758080899879737612088001943639027115136662742155528981757260600346422612415894607337772088397246255407993514229866129040995806755134372763803866068829530241211450811783514755103356194727707721884850595603320156044413586898925333471479621196640171857805319736282381016360272776636598519527092282474587699113033910892336847572836889460046494952446845561488680793369291425091755071611713247064817966169576181212177403038073260832300866575498425803757301203219280083524183882955285617425364683045312176395817074316723688896094904468457697984055545932414794686774674913118767930149442551191612583504389865869459898089385840904956816347491965898228836336906654933001624635895394674600703998492262719721962707013288146352908676951753228442549093466282572682479226425567909995282797363746249503484455390591832548055630589174752447963805016906912923954205841070668954349463847498369535066449256263220097997669371226422133564478558876276883090426597905024794656115869456812913149374983224550105608239955140723256479728361270729786211780269104921461343829555899296840831595014637439930111130757101944563433058232859962587550052953256855167972486122598656892414553368231394541872743433396260053850194982863171309118110986741272904907119541757813789478574127870530266498952707410546160253624298222141653814855021041585841731848734058276449788174682078012748885060766138368

def Wp (g s : ℕ) : ℕ :=
  if s < 60 then Nat.land (Nat.shiftRight PK (900 * gcls g + 15 * s)) 32767
  else if g = 1 then rt2BandVal rt2Band s 0 else 0

theorem Wp_small : ∀ g ∈ rt2Divs, ∀ s, s < 60 → Wp g s = rt2Wx g s := by decide +kernel

theorem Wp_eq (g : ℕ) (hg : g ∣ 420) (s : ℕ) : Wp g s = rt2Wx g s := by
  by_cases hs : s < 60
  · exact Wp_small g (mem_divs g hg) s hs
  · unfold Wp rt2Wx; rw [if_neg hs, if_neg hs]

def termS (t j : ℕ) : ℕ := Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) * 10000000000000 / (j + 1)

noncomputable def chunkS (t a c : ℕ) : ℕ := sumR (fun i => termS t (a + i)) c

theorem chunkS_succ (t a c : ℕ) : chunkS t a (c + 1) = chunkS t a c + termS t (a + c) := rfl

theorem chunkS_add (t a b c : ℕ) : chunkS t a (b + c) = chunkS t a b + chunkS t (a + b) c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← Nat.add_assoc, chunkS_succ, ih, chunkS_succ, Nat.add_assoc a b c]
    ring

theorem chunkS_zero (t c : ℕ) : chunkS t 0 c = sumR (termS t) c := by
  unfold chunkS; simp only [Nat.zero_add]

noncomputable def startV (t : ℕ) : ℕ := chunkS t 0 (t / 6)

theorem startV_sound (t : ℕ) :
    (startV t : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 t := by
  unfold startV Fn
  rw [chunkS_zero, sumR_cast, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < j + 1 := Nat.succ_pos j
  have p1 := floor_le (Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) * 10000000000000) (j + 1) hm
  unfold termS
  rw [Nat.mul_one, ← Wp_eq _ (Nat.gcd_dvd_right _ _)]
  push_cast at p1 ⊢
  have e : (100000000000000000 : ℚ) * ((Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) : ℚ) / (10000 * ((j : ℚ) + 1))) =
      (Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) : ℚ) * 10000000000000 / ((j : ℚ) + 1) := by
    field_simp
    ring
  rw [e]
  exact p1

/-! ## Segments of the scan.  `Seg T0 V0 T1 V1`: if `V0 <= 1e17 * F(T0)` then `0.99e17 <= 1e17 * F(t)`
for `T0 < t <= T1` and `V1 <= 1e17 * F(T1)`. -/

def Seg (T0 V0 T1 V1 : ℕ) : Prop :=
  ((V0 : ℕ) : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 T0 →
    (∀ t, T0 < t → t ≤ T1 → (99000000000000000 : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 t) ∧
    ((V1 : ℕ) : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 T1

theorem Seg_trans {T0 V0 T1 V1 T2 V2 : ℕ} (a : Seg T0 V0 T1 V1) (b : Seg T1 V1 T2 V2) :
    Seg T0 V0 T2 V2 := by
  intro h0
  obtain ⟨a1, a2⟩ := a h0
  obtain ⟨b1, b2⟩ := b a2
  refine ⟨?_, b2⟩
  intro t ht1 ht2
  by_cases h : t ≤ T1
  · exact a1 t ht1 h
  · exact b1 t (by omega) ht2

theorem blk_step (l : List ℕ) (T0 V0 T1 V1 : ℕ) (hsum : T0 + l.sum = T1)
    (hs : scanL 99000000000000000 1 l T0 V0 = some V1) : Seg T0 V0 T1 V1 := by
  intro h0
  subst hsum
  exact scanL_sound 99000000000000000 1 l T0 V0 V1 h0 hs

def lens_0 : List ℕ := [69, 60, 64, 80, 72, 72, 66, 78, 60, 54, 60, 54, 66, 70, 56, 60, 66, 58, 68, 72, 72, 78, 100, 86, 96, 96, 108, 84, 90, 90, 96, 100, 110, 96, 102, 108, 96, 96, 96, 102, 102, 84, 84, 105, 111, 108, 108, 96, 106, 92, 108, 108, 102, 114, 105, 105, 105, 117, 120, 123, 105, 114, 104, 118, 116, 124, 122, 124, 108, 96, 111, 117, 108, 114, 126, 120, 128, 136, 120, 120, 116, 124, 132, 129, 123, 132, 120, 144, 129, 123, 132, 120, 132, 120, 132, 126, 117, 123, 132, 132, 138, 132, 136, 140, 138, 146, 156, 148, 132, 126, 138, 132, 126, 138, 120, 120, 120, 120, 132, 132, 144, 138]

theorem blk_0 : scanL 99000000000000000 1 lens_0 19934 99709776257108022 = some 99919024923405940 := by decide +kernel

theorem seg_0 : Seg 19934 99709776257108022 33065 99919024923405940 :=
  blk_step lens_0 19934 99709776257108022 33065 99919024923405940 (by decide +kernel) blk_0

def lens_1 : List ℕ := [144, 150, 156, 144, 138, 150, 156, 144, 156, 156, 144, 144, 138, 154, 170, 162, 168, 168, 160, 158, 150, 156, 150, 162, 152, 166, 158, 166, 150, 160, 176, 176, 178, 202, 182, 192, 198, 192, 188, 190, 190, 168, 168, 176, 186, 177, 185, 184, 180, 186, 198, 207, 201, 204, 204, 204, 192, 196, 184, 196, 204, 198, 204, 210, 180, 186, 180, 178, 176, 183, 217, 212, 216, 210, 210]

theorem blk_1 : scanL 99000000000000000 1 lens_1 33065 99919024923405940 = some 99984744090737852 := by decide +kernel

theorem seg_1 : Seg 33065 99919024923405940 46319 99984744090737852 :=
  blk_step lens_1 33065 99919024923405940 46319 99984744090737852 (by decide +kernel) blk_1

def lens_2 : List ℕ := [210, 220, 218, 200, 222, 210, 214, 234, 204, 216, 210, 218, 208, 216, 216, 216, 216, 208, 224, 222, 210, 204, 214, 210, 200, 212, 226, 228, 234, 233, 247, 240, 246, 224, 238, 252, 228, 234, 248, 256, 276, 246, 252, 258, 270, 262, 272, 288, 282, 276, 282, 270, 268, 284, 282, 282]

theorem blk_2 : scanL 99000000000000000 1 lens_2 46319 99984744090737852 = some 100035075058447472 := by decide +kernel

theorem seg_2 : Seg 46319 99984744090737852 59555 100035075058447472 :=
  blk_step lens_2 46319 99984744090737852 59555 100035075058447472 (by decide +kernel) blk_2

def lens_3 : List ℕ := [300, 288, 282, 294, 300, 300, 312, 306, 324, 304, 308, 306, 310, 310, 304, 312, 306, 312, 318, 324, 306, 290, 283, 285, 300, 300, 298, 296, 300, 284, 286, 286, 290, 303, 309, 286, 290, 282, 294, 300, 303, 303, 312, 312]

theorem blk_3 : scanL 99000000000000000 1 lens_3 59555 100035075058447472 = some 99917169580214675 := by decide +kernel

theorem seg_3 : Seg 59555 100035075058447472 72773 99917169580214675 :=
  blk_step lens_3 59555 100035075058447472 72773 99917169580214675 (by decide +kernel) blk_3

def lens_4 : List ℕ := [326, 316, 321, 327, 336, 330, 342, 330, 342, 324, 348, 344, 376, 354, 350, 340, 338, 332, 350, 342, 330, 336, 342, 354, 360, 366, 354, 372, 372, 372, 375, 381, 368, 376, 369, 387, 366, 366]

theorem blk_4 : scanL 99000000000000000 1 lens_4 72773 99917169580214675 = some 99918345804141201 := by decide +kernel

theorem seg_4 : Seg 72773 99917169580214675 86087 99918345804141201 :=
  blk_step lens_4 72773 99917169580214675 86087 99918345804141201 (by decide +kernel) blk_4

def lens_5 : List ℕ := [362, 376, 378, 380, 386, 382, 382, 390, 390, 390, 382, 386, 398, 382, 416, 412, 411, 405, 414, 414, 408, 420, 420, 426, 450, 447, 441, 440, 472, 446, 445, 453]

theorem blk_5 : scanL 99000000000000000 1 lens_5 86087 99918345804141201 = some 99942395982486561 := by decide +kernel

theorem seg_5 : Seg 86087 99918345804141201 99191 99942395982486561 :=
  blk_step lens_5 86087 99918345804141201 99191 99942395982486561 (by decide +kernel) blk_5

def lens_6 : List ℕ := [432, 438, 438, 447, 447, 438, 441, 453, 450, 456, 444, 464, 460, 460, 464, 456, 468, 477, 495, 480, 492, 508, 502, 504, 502, 504, 498, 498]

theorem blk_6 : scanL 99000000000000000 1 lens_6 99191 99942395982486561 = some 99952321197967486 := by decide +kernel

theorem seg_6 : Seg 99191 99942395982486561 112307 99952321197967486 :=
  blk_step lens_6 99191 99942395982486561 112307 99952321197967486 (by decide +kernel) blk_6

def lens_7 : List ℕ := [516, 492, 486, 489, 477, 468, 468, 462, 456, 474, 480, 474, 486, 504, 480, 504, 486, 486, 492, 516, 497]

theorem blk_7 : scanL 99000000000000000 1 lens_7 112307 99952321197967486 = some 99925154836480104 := by decide +kernel

theorem seg_7 : Seg 112307 99952321197967486 122500 99925154836480104 :=
  blk_step lens_7 112307 99952321197967486 122500 99925154836480104 (by decide +kernel) blk_7

theorem start_bound : ((99709776257108022 : ℕ) : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 19934 := by
  have h1 := startV_sound 19934
  have h2 : (99709776257108022 : ℕ) ≤ startV 19934 := by decide +kernel
  have h3 : ((99709776257108022 : ℕ) : ℚ) ≤ (startV 19934 : ℚ) := by exact_mod_cast h2
  linarith

theorem seg_all : Seg 19934 99709776257108022 122500 99925154836480104 :=
  (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans seg_0 seg_1) seg_2) seg_3) seg_4) seg_5) seg_6) seg_7)

theorem cov2t_d1_scan : ∀ t, 19934 ≤ t → t ≤ 122500 → 99 / 100 ≤ rcF 6 420 W2 1 t := by
  intro t h1 h2
  rw [rcF_eq_Fn]
  have key : (99000000000000000 : ℚ) ≤ (100000000000000000 : ℚ) * Fn rt2Wx 1 t := by
    obtain ⟨s1, _⟩ := seg_all start_bound
    by_cases h : t = 19934
    · subst h
      have h3 : (99000000000000000 : ℚ) ≤ ((99709776257108022 : ℕ) : ℚ) := by norm_num
      exact le_trans h3 start_bound
    · exact s1 t (by omega) h2
  linarith

end R5ChainD1Scan

theorem cov2t_d1 : ∀ t, 19934 ≤ t → 99 / 100 ≤ rcF 6 420 W2 1 t := by
  intro t ht
  by_cases h : t ≤ 122500
  · exact R5ChainD1Scan.cov2t_d1_scan t ht h
  · exact R5ChainD1Tail.cov2t_d1_tail t (by omega)
