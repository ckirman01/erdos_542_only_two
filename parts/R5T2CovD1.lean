import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import parts.R5Rc
import parts.R5ScanFrame
import parts.R5T2Frame


/-!
# R5T2CovD1 (task t84, package P2 part 2), module `parts.r5p2b.R5T2CovD1`
imports: Mathlib, `parts.r5.R5Rc`, `parts.r5sf.R5ScanFrame`, `parts.r5p2a.R5T2Frame` (data, `W2`, `rt2Wx` and its facts).

Table 2 coverage for d = 1, 6 ≤ t ≤ 19933.  Roots (old statement text, premise-free; text of parts/t2cov/Cov2D1.lean):
  theorem cov2_d1_F1    : ∀ t, 6 ≤ t → t ≤ 19933 → t < 6 * 1000 → 1 ≤ rcF 6 420 W2 1 t
  theorem cov2_d1_Fbeta : ∀ t, 6 * 1000 ≤ t → t ≤ 19933 → 99 / 100 ≤ rcF 6 420 W2 1 t
NOT copied any more: the data (R5T2Frame), rcF (R5Rc), `Fn Phi Fn_succ lsumT posT negT stepV term_bound stepV_sound scan scan_sound` (R5ScanFrame:
`R5SF.scan 10000000000000 Wp ends1 lo2 1 k N V` is the old `scan Wp ends1 lo2 1 k N V`, K = 10000, S = 10^13).  Kept here (names in `namespace R5T2D1`):
the step ends1 of d = 1 (`ends1` = 6..60 and the 43 band points 1200 .. 6000), the band step lemma, the packed weights `Wp` (BIG / IDX of R5T2Frame, plus the
band for s ≥ 60, g = 1), `lo2`, the 14 scan blocks of 1500 steps, `cov2_d1_scan`.  The two exports stand at root after `end R5T2D1`.
MEASURED (scratch tree, `lean --root=/work/build/tree -o`, 2 vCPU / 6 GiB box, shared): 113 s wall, 4.12 GB peak RSS, exit 0, no unproved goal (old Cov2D1: 136 s, 4.1 GB).
-/

namespace R5T2D1

def ends1 : List ℕ := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 1200, 1248, 1297, 1348, 1401, 1457, 1515, 1575, 1638, 1703, 1771, 1841, 1914, 1990, 2069, 2151, 2237, 2326, 2419, 2515, 2615, 2719, 2827, 2940, 3057, 3179, 3306, 3438, 3575, 3718, 3866, 4020, 4180, 4347, 4520, 4700, 4888, 5083, 5286, 5497, 5716, 5944, 6000]

theorem ends_mem_small : ∀ s ∈ List.range 61, 6 ≤ s → s ∈ ends1 := by decide +kernel

theorem bandVal_congr (l : List (ℕ × ℕ)) (s s' : ℕ) (h : ∀ e ∈ l, (e.1 ≤ s ↔ e.1 ≤ s')) :
    ∀ acc, rt2BandVal l s acc = rt2BandVal l s' acc := by
  induction l with
  | nil => intro acc; rfl
  | cons e l ih =>
    intro acc
    obtain ⟨b, v⟩ := e
    have hb := h (b, v) (List.mem_cons_self ..)
    have hl : ∀ e ∈ l, (e.1 ≤ s ↔ e.1 ≤ s') := fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [rt2BandVal]
    by_cases hbs : b ≤ s
    · have : b ≤ s' := hb.1 hbs
      rw [if_pos hbs, if_pos this]; exact ih hl v
    · have : ¬ b ≤ s' := fun x => hbs (hb.2 x)
      rw [if_neg hbs, if_neg this]

theorem band_mem_ends : ∀ e ∈ rt2Band, e.1 ∈ ends1 := by decide

theorem band_step (s : ℕ) (hs : 61 ≤ s) (hn : s ∉ ends1) :
    rt2BandVal rt2Band s 0 = rt2BandVal rt2Band (s - 1) 0 := by
  apply bandVal_congr
  intro e he
  have h1 : e.1 ≠ s := fun h => hn (h ▸ band_mem_ends e he)
  constructor <;> intro _ <;> omega

theorem rt2Wx_step : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ ends1 → rt2Wx g s = rt2Wx g (s - 1) := by
  intro g hg s h6 hn
  have h61 : 61 ≤ s := by
    by_contra hc
    exact hn (ends_mem_small s (List.mem_range.2 (by omega)) h6)
  have a : ¬ s < 60 := by omega
  have b : ¬ s - 1 < 60 := by omega
  simp only [rt2Wx, if_neg a, if_neg b]
  by_cases h1 : g = 1
  · simp only [if_pos h1]; exact band_step s h61 hn
  · simp only [if_neg h1]


theorem ends1_nodup : ends1.Nodup := by decide

theorem rt2Wx_lo' : ∀ g, g ∣ 420 → ∀ s, s < 6 → rt2Wx g s = 0 :=
  fun g hg s hs => R5T2.rt2Wx_lo g (R5T2.mem_divs g hg) s hs

def lo2 (N : ℕ) : ℕ := if N < 6000 then 100000000000000000 else 99000000000000000

/-- packed weights: the rows of `R5T2.BIG` / `R5T2.IDX` for `s < 60`, the band for `g = 1`, `s ≥ 60` -/
def Wp (g s : ℕ) : ℕ :=
  cond (Nat.ble 60 s) (cond (Nat.beq g 1) (rt2BandVal rt2Band s 0) 0)
    (Nat.land (Nat.shiftRight R5T2.BIG (960 * Nat.land (Nat.shiftRight R5T2.IDX (5 * g)) 31 + 16 * s)) 65535)

theorem Wp_eq_small : ∀ g ∈ rt2Divs, ∀ s < 60, Wp g s = rt2Wx g s := by decide +kernel

theorem Wp_eq_wx : ∀ g ∈ rt2Divs, ∀ s, Wp g s = rt2Wx g s := by
  intro g hg s
  by_cases hs : s < 60
  · exact Wp_eq_small g hg s hs
  · have : Nat.ble 60 s = true := by simpa using (by omega : 60 ≤ s)
    unfold Wp rt2Wx
    rw [this, if_neg hs]
    by_cases h1 : g = 1
    · subst h1; rfl
    · have : Nat.beq g 1 = false := by
        cases hb : Nat.beq g 1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h1
      rw [this, if_neg h1]; rfl

theorem Wp_lo' : ∀ g, g ∣ 420 → ∀ s, s < 6 → Wp g s = 0 := by
  intro g hg s hs
  rw [Wp_eq_wx g (R5T2.mem_divs g hg) s]; exact rt2Wx_lo' g hg s hs

theorem Wp_step : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ ends1 → Wp g s = Wp g (s - 1) := by
  intro g hg s h6 hn
  rw [Wp_eq_wx g (R5T2.mem_divs g hg) s, Wp_eq_wx g (R5T2.mem_divs g hg) (s - 1)]
  exact rt2Wx_step g hg s h6 hn

/-! ## Bridge: `rcF 6 420 W2 d t = Fn Wp d t` -/

theorem rcF_eq_Fn (d t : ℕ) : rcF 6 420 W2 d t = R5SF.Fn 10000 Wp d t := by
  unfold rcF R5SF.Fn
  have hI : Finset.Icc 1 (t / 6) = Finset.Ico 1 (t / 6 + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  unfold W2
  rw [show d * (1 + j) = (j + 1) * d by ring, add_comm 1 j,
    Wp_eq_wx _ (R5T2.mem_divs _ (Nat.gcd_dvd_right _ _)),
    R5T2.rt2Wx_eq _ (R5T2.mem_divs _ (Nat.gcd_dvd_right _ _))]
  push_cast
  rw [div_div]

/-! ## Scan blocks (kernel) -/

theorem blk_0 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 6 0 = some 100016349165843997 := by decide +kernel
theorem blk_1 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 1506 100016349165843997 = some 100113063924193620 := by decide +kernel
theorem blk_2 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 3006 100113063924193620 = some 100074368878186516 := by decide +kernel
theorem blk_3 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 4506 100074368878186516 = some 99437757266091137 := by decide +kernel
theorem blk_4 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 6006 99437757266091137 = some 99619654930706330 := by decide +kernel
theorem blk_5 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 7506 99619654930706330 = some 99795624259100824 := by decide +kernel
theorem blk_6 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 9006 99795624259100824 = some 99704503249481252 := by decide +kernel
theorem blk_7 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 10506 99704503249481252 = some 99588915518920261 := by decide +kernel
theorem blk_8 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 12006 99588915518920261 = some 99597856156503429 := by decide +kernel
theorem blk_9 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 13506 99597856156503429 = some 99779104343405880 := by decide +kernel
theorem blk_10 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 15006 99779104343405880 = some 99878957517853029 := by decide +kernel
theorem blk_11 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 16506 99878957517853029 = some 99809587957413976 := by decide +kernel
theorem blk_12 : R5SF.scan 10000000000000 Wp ends1 lo2 1 1500 18006 99809587957413976 = some 99680069616646083 := by decide +kernel
theorem blk_13 : R5SF.scan 10000000000000 Wp ends1 lo2 1 428 19506 99680069616646083 = some 99709776257078981 := by decide +kernel

theorem cov2_d1_scan : ∀ N, 6 ≤ N → N ≤ 19933 → (lo2 N : ℚ) ≤ 100000000000000000 * R5SF.Fn 10000 Wp 1 N := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 10000000000000 * (10000 : ℕ) * R5SF.Fn 10000 Wp 1 5 := by
    have := R5SF.Fn_nonneg 10000 Wp 1 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 5 0 100016349165843997 blk_0 (by simpa using h0)
  obtain ⟨v1, c1⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 1505 100016349165843997 100113063924193620 blk_1 (by simpa using v0)
  obtain ⟨v2, c2⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 3005 100113063924193620 100074368878186516 blk_2 (by simpa using v1)
  obtain ⟨v3, c3⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 4505 100074368878186516 99437757266091137 blk_3 (by simpa using v2)
  obtain ⟨v4, c4⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 6005 99437757266091137 99619654930706330 blk_4 (by simpa using v3)
  obtain ⟨v5, c5⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 7505 99619654930706330 99795624259100824 blk_5 (by simpa using v4)
  obtain ⟨v6, c6⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 9005 99795624259100824 99704503249481252 blk_6 (by simpa using v5)
  obtain ⟨v7, c7⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 10505 99704503249481252 99588915518920261 blk_7 (by simpa using v6)
  obtain ⟨v8, c8⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 12005 99588915518920261 99597856156503429 blk_8 (by simpa using v7)
  obtain ⟨v9, c9⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 13505 99597856156503429 99779104343405880 blk_9 (by simpa using v8)
  obtain ⟨v10, c10⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 15005 99779104343405880 99878957517853029 blk_10 (by simpa using v9)
  obtain ⟨v11, c11⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 16505 99878957517853029 99809587957413976 blk_11 (by simpa using v10)
  obtain ⟨v12, c12⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 1500 18005 99809587957413976 99680069616646083 blk_12 (by simpa using v11)
  obtain ⟨v13, c13⟩ := R5SF.scan_sound 10000 10000000000000 (by norm_num) Wp ends1 ends1_nodup Wp_lo' Wp_step lo2 1 428 19505 99680069616646083 99709776257078981 blk_13 (by simpa using v12)
  intro N h1 h2
  push_cast at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  by_cases a0 : N ≤ 1505
  · have := c0 N (by omega) (by omega); linarith
  by_cases a1 : N ≤ 3005
  · have := c1 N (by omega) (by omega); linarith
  by_cases a2 : N ≤ 4505
  · have := c2 N (by omega) (by omega); linarith
  by_cases a3 : N ≤ 6005
  · have := c3 N (by omega) (by omega); linarith
  by_cases a4 : N ≤ 7505
  · have := c4 N (by omega) (by omega); linarith
  by_cases a5 : N ≤ 9005
  · have := c5 N (by omega) (by omega); linarith
  by_cases a6 : N ≤ 10505
  · have := c6 N (by omega) (by omega); linarith
  by_cases a7 : N ≤ 12005
  · have := c7 N (by omega) (by omega); linarith
  by_cases a8 : N ≤ 13505
  · have := c8 N (by omega) (by omega); linarith
  by_cases a9 : N ≤ 15005
  · have := c9 N (by omega) (by omega); linarith
  by_cases a10 : N ≤ 16505
  · have := c10 N (by omega) (by omega); linarith
  by_cases a11 : N ≤ 18005
  · have := c11 N (by omega) (by omega); linarith
  by_cases a12 : N ≤ 19505
  · have := c12 N (by omega) (by omega); linarith
  have := c13 N (by omega) (by omega); linarith

theorem cov2_d1_F1' : ∀ t, 6 ≤ t → t ≤ 19933 → t < 6 * 1000 → 1 ≤ rcF 6 420 W2 1 t := by
  intro t h1 h2 h3
  have h := cov2_d1_scan t h1 h2
  have e : lo2 t = 100000000000000000 := by unfold lo2; rw [if_pos (by omega)]
  rw [e] at h
  rw [rcF_eq_Fn]
  push_cast at h
  linarith

theorem cov2_d1_Fbeta' : ∀ t, 6 * 1000 ≤ t → t ≤ 19933 → 99 / 100 ≤ rcF 6 420 W2 1 t := by
  intro t h1 h2
  have h := cov2_d1_scan t (by omega) h2
  have e : lo2 t = 99000000000000000 := by unfold lo2; rw [if_neg (by omega)]
  rw [e] at h
  rw [rcF_eq_Fn]
  push_cast at h
  linarith

end R5T2D1

theorem cov2_d1_F1 : ∀ t, 6 ≤ t → t ≤ 19933 → t < 6 * 1000 → 1 ≤ rcF 6 420 W2 1 t := R5T2D1.cov2_d1_F1'

theorem cov2_d1_Fbeta : ∀ t, 6 * 1000 ≤ t → t ≤ 19933 → 99 / 100 ≤ rcF 6 420 W2 1 t := R5T2D1.cov2_d1_Fbeta'
