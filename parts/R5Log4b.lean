import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import parts.R5Rc
import parts.R5BandFrame
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5TailCheck

/-!
# R5Log4b (task t80, package P5)   module `parts.r5p5.R5Log4b`
imports Mathlib, parts.r5.R5Rc (`rcF`), parts.r5p5.R5BandFrame, parts.r5p5.R5T4bFrame (table 4b data), parts.r5p5.R5Sharp4bEps (`Dq`, `cS`, `SumsTailStmt`, `LogSumStmt`), parts.r5tc.R5TailCheck (the two log series lemmas).
Source: t4sharp/Sharp4bLog.lean (t68).  Dropped: the copies of `rcF`, of the table 4b data (and `example`), of `Dq` and `cS` (now imported).  All helpers
stand in `namespace R5Log4b` (`bridge`-like helper names are also in other modules: names stay private);
the export `log_sum_two` is at ROOT with the old statement text: `log_sum_two : LogSumStmt` (same text).
DEDUP (task t88).  Removed (text equal to `R5TC.*` of parts/r5tc/R5TailCheck.lean): odd_series, log_ratio_bound; both now come from R5TC by
`open R5TC (..)`.  This file held no copy of Dstep / rcF_steps / per_reduce / sharp_tail_rcF (the t80 note was wrong about that); `Dq` stays
the root one of R5Sharp4bEps (same text as R5TC.Dq; that module is not changed).
MEASURED (2 vCPU worker sharing its host, so wall time is noisy; old = t80 text, new = this file, same session):
  quiet run:            old 25.1 s, 4,455,564 KB        new 28.4 s, 4,449,476 KB
  3 alternating rounds: old 52.9 / 39.3 / 53.2 s        new 46.2 / 46.9 / 22.2 s;   RSS 4.45 GB both.
(t80 had measured 26.1 s, 4,454,772 KB.)  Not slower by more than 20 %, far under 5.5 GB.
-/
open Finset
open R5TC (odd_series log_ratio_bound)

namespace R5Log4b


/-! ## Part B: table 4b: the weights `t4bW` (data above, copied verbatim from parts/t4b/Table4b.lean) -/

/-- the last band ends at `t = 300000` -/
theorem t4b_bands_end : t4bBandEnd = 300000 := by decide +kernel

theorem t4bW_big (g : ℕ) (hg : g ≠ 1) (t : ℕ) (ht : 60 ≤ t) : t4bW g t = 0 := by
  unfold t4bW
  rw [if_neg (by tauto), if_neg (by omega)]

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

/-- `Dq` for `W4b` as integer numerators over `1000000`, steps `6 ≤ h ≤ 60`. -/
def Dn (h k : ℕ) : ℤ :=
  (rowW (Nat.gcd k 420) h : ℤ) - (if 6 < h then (rowW (Nat.gcd k 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) : Dq 6 420 W4b 1 h k = (Dn h k : ℚ) / 1000000 := by
  have hg : Nat.gcd k 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold Dq Dn W4b
  rw [one_mul, rowW_eq _ _ hg h6 h60]
  by_cases h7 : 6 < h
  · rw [if_pos h7, if_pos h7, rowW_eq _ _ hg (by omega) (by omega)]
    push_cast; ring
  · rw [if_neg h7, if_neg h7]; push_cast; ring



def bandPts : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | pos, [] => [(pos, 0)]
  | pos, (w, v) :: rest => (pos, v) :: bandPts (pos + w) rest

def bandKeys : List ℕ := (bandPts 210 t4bBands).map (·.1)

theorem bk_range : ∀ h ∈ bandKeys, 210 ≤ h ∧ h ≤ 300000 := by decide +kernel
theorem bk_chain : List.IsChain (· < ·) bandKeys := by decide +kernel
theorem bk_nodup : bandKeys.Nodup := (bk_chain.pairwise).imp (fun h => Nat.ne_of_lt h)

theorem bp_head (l : List (ℕ × ℕ)) (p : ℕ) : ∃ v, (p, v) ∈ bandPts p l := by
  cases l with
  | nil => exact ⟨0, by simp [bandPts]⟩
  | cons e l => obtain ⟨w, v⟩ := e; exact ⟨v, by simp [bandPts]⟩

/-- the band value does not change from `t - 1` to `t` unless `t` is a band point. -/
theorem bv_step (l : List (Nat × Nat)) : ∀ (pos t : ℕ), 1 ≤ t → (∀ e ∈ bandPts pos l, e.1 ≠ t) →
    t4bBandVal pos l t = t4bBandVal pos l (t - 1) := by
  induction l with
  | nil => intro pos t _ _; rfl
  | cons e l ih =>
    obtain ⟨w, v⟩ := e
    intro pos t ht h
    have h0 : pos ≠ t := h (pos, v) (by simp [bandPts])
    have h1 : ∀ e ∈ bandPts (pos + w) l, e.1 ≠ t := fun e he => h e (by simp [bandPts, he])
    have h2 : pos + w ≠ t := by
      obtain ⟨v', hv'⟩ := bp_head l (pos + w)
      exact h1 _ hv'
    unfold t4bBandVal
    by_cases hlt : t < pos
    · rw [if_pos hlt, if_pos (show t - 1 < pos by omega)]
    · rw [if_neg hlt, if_neg (show ¬ (t - 1 < pos) by omega)]
      by_cases hl2 : t < pos + w
      · rw [if_pos hl2, if_pos (show t - 1 < pos + w by omega)]
      · rw [if_neg hl2, if_neg (show ¬ (t - 1 < pos + w) by omega)]
        exact ih (pos + w) t ht h1

/-- numerator (over 1000000) of the step of the `d = 1` band weight at `h` -/
def dn (h : ℕ) : ℤ := (t4bW 1 h : ℤ) - (t4bW 1 (h - 1) : ℤ)

theorem dn_zero (h : ℕ) (h1 : 61 ≤ h) (hn : h ∉ bandKeys) : dn h = 0 := by
  by_cases h2 : h < 210
  · unfold dn t4bW
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · have h3 : 211 ≤ h := by
      by_contra hc
      apply hn
      have : h = 210 := by omega
      subst this
      unfold bandKeys
      obtain ⟨v, hv⟩ := bp_head t4bBands 210
      exact List.mem_map.2 ⟨_, hv, rfl⟩
    have e : t4bW 1 h = t4bW 1 (h - 1) := by
      unfold t4bW
      rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩]
      apply bv_step _ _ _ (by omega)
      intro e he heq
      apply hn
      unfold bandKeys
      exact List.mem_map.2 ⟨e, he, heq⟩
    unfold dn; rw [e]; ring


/-- indicator of `gcd k 420 = 1` -/
def ind (k : ℕ) : ℚ := if Nat.gcd k 420 = 1 then 1 else 0

/-- at `h ≥ 61` only `gcd k 420 = 1` has a step: `D_h(k) = (dn h / 1000000) * ind k`. -/
theorem Dq_band (h : ℕ) (h1 : 61 ≤ h) (k : ℕ) :
    Dq 6 420 W4b 1 h k = ((dn h : ℚ) / 1000000) * ind k := by
  unfold Dq
  rw [if_pos (by omega), one_mul]
  unfold ind dn W4b
  by_cases hg1 : Nat.gcd k 420 = 1
  · rw [if_pos hg1, hg1]; push_cast; ring
  · rw [if_neg hg1, t4bW_big _ hg1 h (by omega), t4bW_big _ hg1 (h - 1) (by omega)]
    simp


/-- the steps `(b_i, v_i - v_{i-1})` of the band points. -/
def diffs : ℕ → List (ℕ × ℕ) → List (ℕ × ℤ)
  | _, [] => []
  | v, (b, w) :: rest => (b, (w : ℤ) - (v : ℤ)) :: diffs w rest

theorem bv_lt (l : List (ℕ × ℕ)) (pos t : ℕ) (h : t < pos) : t4bBandVal pos l t = 0 := by
  cases l with
  | nil => simp [t4bBandVal]
  | cons e l => obtain ⟨w, v⟩ := e; simp [t4bBandVal, h]

/-- structural: the steps of `g = t4bBandVal` at the points of `bandPts`, no scanning of the band list per point -/
theorem bv_diffs (l : List (ℕ × ℕ)) : ∀ (pos u : ℕ), (∀ e ∈ l, 0 < e.1) → 1 ≤ pos →
    t4bBandVal 210 t4bBands (pos - 1) = u → (∀ t, pos ≤ t → t4bBandVal 210 t4bBands t = t4bBandVal pos l t) →
    (bandPts pos l).map (fun p => (p.1, (t4bBandVal 210 t4bBands p.1 : ℤ) - (t4bBandVal 210 t4bBands (p.1 - 1) : ℤ))) =
      diffs u (bandPts pos l) := by
  induction l with
  | nil =>
    intro pos u _ hpos hu hg
    have h0 : t4bBandVal 210 t4bBands pos = 0 := by rw [hg pos le_rfl]; simp [t4bBandVal]
    simp [bandPts, diffs, h0, hu]
  | cons e l ih =>
    obtain ⟨w, v⟩ := e
    intro pos u hw hpos hu hg
    have hw0 : 0 < w := hw (w, v) (by simp)
    have hv : t4bBandVal 210 t4bBands pos = v := by
      rw [hg pos le_rfl]; simp [t4bBandVal, hw0]
    have hv2 : t4bBandVal 210 t4bBands (pos + w - 1) = v := by
      rw [hg (pos + w - 1) (by omega)]
      simp only [t4bBandVal]
      rw [if_neg (by omega), if_pos (by omega)]
    have := ih (pos + w) v (fun e he => hw e (by simp [he])) (by omega) hv2 (by
      intro t ht
      rw [hg t (by omega)]
      simp only [t4bBandVal]
      rw [if_neg (by omega), if_neg (by omega)])
    simp only [bandPts, List.map_cons, diffs]
    rw [this, hv, hu]

theorem bands_pos : ∀ e ∈ t4bBands, 0 < e.1 := by decide +kernel

theorem dn_eq (h : ℕ) (h1 : 210 ≤ h) :
    dn h = (t4bBandVal 210 t4bBands h : ℤ) - (t4bBandVal 210 t4bBands (h - 1) : ℤ) := by
  have hW : ∀ t, 210 ≤ t → t4bW 1 t = t4bBandVal 210 t4bBands t := fun t ht => by
    unfold t4bW; rw [if_pos ⟨rfl, ht⟩]
  unfold dn
  rw [hW h h1]
  by_cases h2 : h = 210
  · subst h2
    have e1 : t4bW 1 (210 - 1) = 0 := by unfold t4bW; norm_num
    rw [e1, bv_lt _ _ _ (by norm_num : 210 - 1 < 210)]
  · rw [hW (h - 1) (by omega)]

theorem band_diffs : bandKeys.map (fun h : ℕ => (h, dn h)) = diffs 0 (bandPts 210 t4bBands) := by
  have := bv_diffs t4bBands 210 0 bands_pos (by norm_num) (bv_lt _ _ _ (by norm_num)) (fun t _ => rfl)
  rw [← this]
  unfold bandKeys
  rw [List.map_map]
  apply List.map_congr_left
  intro p hp
  have hk : p.1 ∈ bandKeys := List.mem_map_of_mem hp
  have := (bk_range p.1 hk).1
  simp only [Function.comp, dn_eq p.1 this]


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

def D0 (k : ℕ) : ℤ := if Nat.gcd k 420 = 1 then 1000000 else 0
def C0n : ℤ := sumL (fun j => D0 (j + 1)) 420
theorem C0n_val : C0n = 96000000 := by decide +kernel

theorem E1_E2_sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ h, 6 ≤ h → h ≤ 300000 → ¬ (h ≤ 60 ∨ h ∈ bandKeys) → f h = 0) :
    ∑ h ∈ Icc (6 : ℕ) 300000, f h = ∑ h ∈ Icc 6 60, f h + (bandKeys.map f).sum := by
  have hsub : Icc 6 60 ∪ bandKeys.toFinset ⊆ Icc (6 : ℕ) 300000 := by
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



def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 420000000

theorem icc_range (f : ℕ → ℚ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ j ∈ range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem cS_row (h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) : cS h = cc h := by
  unfold cS cc
  rw [icc_range]
  simp_rw [Dq_eq h _ h6 h60]
  rw [← Finset.sum_div]
  have : ∑ j ∈ range 420, (Dn h (j + 1) : ℚ) = (Cn h : ℚ) := by
    have h1 : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
    rw [h1]; push_cast; rfl
  rw [this]; field_simp; ring

theorem cS_band (h : ℕ) (h1 : 61 ≤ h) : cS h = (dn h : ℚ) / 1000000 * (8 / 35) := by
  unfold cS
  rw [icc_range]
  simp_rw [Dq_band h h1]
  rw [← Finset.mul_sum]
  have hd : ∀ k, ind k = (D0 k : ℚ) / 1000000 := by
    intro k; unfold ind D0; split_ifs <;> norm_num
  have : ∑ j ∈ range 420, ind (j + 1) = 96 := by
    simp_rw [hd]
    rw [← Finset.sum_div]
    have h1 : C0n = ∑ j ∈ range 420, D0 (j + 1) := sumL_eq _ _
    have h2 : ((∑ j ∈ range 420, D0 (j + 1) : ℤ) : ℚ) = 96000000 := by rw [← h1, C0n_val]; norm_num
    push_cast at h2
    rw [h2]; norm_num
  rw [this]; ring



/-! ### rational bounds for `log h` (10 odd-series terms per step, as in parts/t2costtail/Row2CostTail.lean) -/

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

def Smin : ℚ := ∑ h ∈ Icc 6 60, min (cc h * loh h) (cc h * hih h)

theorem sum_log_lower : (Smin : ℝ) ≤ ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h := by
  unfold Smin
  push_cast
  apply Finset.sum_le_sum
  intro h hh
  have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
  have := log_h_bounds h hh1
  exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).1

def Smax : ℚ := ∑ h ∈ Icc 6 60, max (cc h * loh h) (cc h * hih h)

theorem sum_log_upper : ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ≤ (Smax : ℝ) := by
  unfold Smax
  push_cast
  apply Finset.sum_le_sum
  intro h hh
  have hh1 : 1 ≤ h := by have := (mem_Icc.mp hh).1; omega
  have := log_h_bounds h hh1
  exact (min_max_bound (cc h : ℝ) _ _ _ this.1 this.2).2


theorem num_lo : -(9927319478 / 10 ^ 10 : ℚ) ≤ Smin := by
  unfold Smin cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

theorem num_hi : Smax ≤ -(9927319455 / 10 ^ 10 : ℚ) := by
  unfold Smax cc loh hih LoQ HiQ incLo incHi lrl lre
  decide +kernel

theorem rows_log_two :
    -(9927319478 / 10 ^ 10 : ℝ) ≤ ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ∧
    ∑ h ∈ Icc 6 60, (cc h : ℝ) * Real.log h ≤ -(9927319455 / 10 ^ 10 : ℝ) := by
  have h1 : ((-(9927319478 / 10 ^ 10 : ℚ) : ℚ) : ℝ) ≤ (Smin : ℝ) := by exact_mod_cast num_lo
  have h2 : (Smax : ℝ) ≤ ((-(9927319455 / 10 ^ 10 : ℚ) : ℚ) : ℝ) := by exact_mod_cast num_hi
  push_cast at h1 h2
  exact ⟨h1.trans sum_log_lower, sum_log_upper.trans h2⟩

/-! ### band part of the log sum, two-sided: summation by parts and the odd series of `log ((a+p)/a)` with 2 terms

With `v_i = W_1` on `[b_i, b_{i+1})` and last value `0`:
`∑ (v_i - v_{i-1}) log b_i = -v_0 log b_0 - ∑ v_i log (b_{i+1}/b_i)`.  For `b = a + p`, `q = 2a + p`, `y = p/q`:
`log (b/a) = 2 (y + y³/3) ± p⁵/(a q⁴)` (from `log_ratio_bound`, 2 terms, `1 - y = 2a/q`), i.e.
`log (b/a) ∈ [numL, numU] / (3 a q⁴)`.  Each term is rounded to the unit `10^-12` (up for the upper, down for the lower). -/

def numU (a p : ℕ) : ℕ := 2 * p * (3 * (2 * a + p) ^ 2 + p ^ 2) * a * (2 * a + p) + 3 * p ^ 5
def numL (a p : ℕ) : ℤ :=
  2 * (p : ℤ) * (3 * (2 * (a : ℤ) + p) ^ 2 + (p : ℤ) ^ 2) * a * (2 * (a : ℤ) + p) - 3 * (p : ℤ) ^ 5
def denS (a p : ℕ) : ℕ := 3 * a * (2 * a + p) ^ 4

/-- `v log (b/a)` from above, times `10^12`, rounded up (`b = a + p`). -/
def ubt2 (v a p : ℕ) : ℕ := (v * numU a p * 10 ^ 12 + (denS a p - 1)) / denS a p
/-- `v log (b/a)` from below, times `10^12`, rounded down. -/
def lbt2 (v a p : ℕ) : ℤ := ((v : ℤ) * numL a p * 10 ^ 12) / (denS a p : ℤ)

theorem log_two (a p : ℕ) (ha : 0 < a) (hp : 0 < p) :
    (numL a p : ℝ) / (denS a p : ℝ) ≤ Real.log ((a + p : ℕ) : ℝ) - Real.log a ∧
    Real.log ((a + p : ℕ) : ℝ) - Real.log a ≤ (numU a p : ℝ) / (denS a p : ℝ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (0 : ℝ) < 2 * a + p := by linarith
  set y : ℝ := (p : ℝ) / (2 * a + p) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hq]; linarith
  have h := log_ratio_bound y hy0 hy1 2
  have e : (1 + y) / (1 - y) = (((a + p : ℕ) : ℝ)) / a := by
    rw [hy]; push_cast; field_simp; ring
  rw [e, Real.log_div (by positivity) haR.ne'] at h
  have hs : ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1) = y + y ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; ring
  have hs' : ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * i + 1) = y + y ^ 3 / 3 := by
    rw [← hs]
  rw [hs'] at h
  have h1 : (numU a p : ℝ) / (denS a p : ℝ) = 2 * (y + y ^ 3 / 3) + 2 * y ^ (2 * 2 + 1) / (1 - y) := by
    rw [hy]; unfold numU denS; push_cast; field_simp; ring
  have h2 : (numL a p : ℝ) / (denS a p : ℝ) = 2 * (y + y ^ 3 / 3) - 2 * y ^ (2 * 2 + 1) / (1 - y) := by
    rw [hy]; unfold numL denS; push_cast; field_simp; ring
  rw [h1, h2]
  have := abs_le.mp h
  constructor <;> linarith [this.1, this.2]

theorem log_step2 (v a p : ℕ) (ha : 0 < a) (hp : 0 < p) :
    (lbt2 v a p : ℝ) / 10 ^ 12 ≤ (v : ℝ) * (Real.log ((a + p : ℕ) : ℝ) - Real.log a) ∧
    (v : ℝ) * (Real.log ((a + p : ℕ) : ℝ) - Real.log a) ≤ (ubt2 v a p : ℝ) / 10 ^ 12 := by
  have H := log_two a p ha hp
  have hD : 0 < denS a p := by unfold denS; positivity
  have hDR : (0 : ℝ) < (denS a p : ℝ) := by exact_mod_cast hD
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  constructor
  · have h1 : lbt2 v a p * (denS a p : ℤ) ≤ (v : ℤ) * numL a p * 10 ^ 12 := by
      unfold lbt2
      exact Int.ediv_mul_le _ (by exact_mod_cast hD.ne')
    have h2 : ((lbt2 v a p : ℤ) : ℝ) * (denS a p : ℝ) ≤ (v : ℝ) * (numL a p : ℝ) * 10 ^ 12 := by
      exact_mod_cast h1
    have h3 : (lbt2 v a p : ℝ) / 10 ^ 12 ≤ (v : ℝ) * ((numL a p : ℝ) / (denS a p : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hDR]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left H.1 hv)
  · have h1 : v * numU a p * 10 ^ 12 ≤ denS a p * ubt2 v a p := by
      have e1 := Nat.div_add_mod (v * numU a p * 10 ^ 12 + (denS a p - 1)) (denS a p)
      have e2 := Nat.mod_lt (v * numU a p * 10 ^ 12 + (denS a p - 1)) hD
      unfold ubt2
      omega
    have h2 : (v : ℝ) * (numU a p : ℝ) * 10 ^ 12 ≤ (denS a p : ℝ) * (ubt2 v a p : ℝ) := by
      exact_mod_cast h1
    have h3 : (v : ℝ) * ((numU a p : ℝ) / (denS a p : ℝ)) ≤ (ubt2 v a p : ℝ) / 10 ^ 12 := by
      rw [mul_div_assoc', div_le_div_iff₀ hDR (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left H.2 hv).trans h3

/-- the integer sums: `a` the previous band point, `v` the value from `a` on. -/
def GsU : ℕ → ℕ → List (ℕ × ℕ) → ℕ
  | _, _, [] => 0
  | a, v, (b, w) :: rest => ubt2 v a (b - a) + GsU b w rest

def GsL : ℕ → ℕ → List (ℕ × ℕ) → ℤ
  | _, _, [] => 0
  | a, v, (b, w) :: rest => lbt2 v a (b - a) + GsL b w rest

/-- the band points increase strictly and the last value is `0`. -/
def chkB : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, v, [] => v == 0
  | a, _, (b, w) :: rest => Nat.blt a b && chkB b w rest

theorem band_abel (l : List (ℕ × ℕ)) : ∀ a v : ℕ, 0 < a → chkB a v l = true →
    -(v : ℝ) * Real.log a - (GsU a v l : ℝ) / 10 ^ 12 ≤ ((diffs v l).map (fun p => (p.2 : ℝ) * Real.log p.1)).sum ∧
    ((diffs v l).map (fun p => (p.2 : ℝ) * Real.log p.1)).sum ≤ -(v : ℝ) * Real.log a - (GsL a v l : ℝ) / 10 ^ 12 := by
  induction l with
  | nil =>
    intro a v _ h
    have hv : v = 0 := by simpa [chkB] using h
    subst hv
    simp [GsU, GsL, diffs]
  | cons e l ih =>
    obtain ⟨b, w⟩ := e
    intro a v ha h
    simp only [chkB, Bool.and_eq_true, Nat.blt_eq] at h
    have hb : 0 < b := lt_trans ha h.1
    have h1 := ih b w hb h.2
    have hab : b = a + (b - a) := by omega
    have h2 := log_step2 v a (b - a) ha (by omega)
    rw [← hab] at h2
    simp only [GsU, GsL, diffs, List.map_cons, List.sum_cons]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem band_chk : chkB 210 10761 (bandPts 210 t4bBands).tail = true := by decide +kernel
theorem band_head : (bandPts 210 t4bBands).head? = some (210, 10761) := by decide +kernel
theorem band_numU : GsU 210 10761 (bandPts 210 t4bBands).tail ≤ 33033291533289548 := by decide +kernel
theorem band_numL : 33033291314585286 ≤ GsL 210 10761 (bandPts 210 t4bBands).tail := by decide +kernel

/-- `∑ dn_h log h` over the band points lies in `[-33033.29153329, -33033.29131458]`. -/
theorem band_log :
    (-(33033291533289548 / 10 ^ 12 : ℝ) ≤ (bandKeys.map (fun h : ℕ => (dn h : ℝ) * Real.log h)).sum) ∧
    ((bandKeys.map (fun h : ℕ => (dn h : ℝ) * Real.log h)).sum ≤ -(33033291314585286 / 10 ^ 12 : ℝ)) := by
  have e : (diffs 0 (bandPts 210 t4bBands)).map (fun p => (p.2 : ℝ) * Real.log p.1) =
      bandKeys.map (fun h : ℕ => (dn h : ℝ) * Real.log h) := by
    rw [← band_diffs, List.map_map]; rfl
  rw [← e]
  have hc := band_chk
  have hh := band_head
  have hU0 := band_numU
  have hL0 := band_numL
  generalize hl : (bandPts 210 t4bBands) = l at hc hh hU0 hL0
  cases l with
  | nil => simp at hh
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.tail_cons] at hc hU0 hL0
    have H := band_abel rest 210 10761 (by norm_num) hc
    simp only [diffs, List.map_cons, List.sum_cons]
    have hU : (GsU 210 10761 rest : ℝ) ≤ 33033291533289548 := by exact_mod_cast hU0
    have hL : (33033291314585286 : ℝ) ≤ (GsL 210 10761 rest : ℝ) := by exact_mod_cast hL0
    push_cast
    constructor <;> linarith [H.1, H.2]


/-- THE LOG SUM of the whole table: `-∑ cS h log h = L ∈ [1.0002824120, 1.0002824145]`
(rows `0.99273194662`, band `0.0075504666`; the `10^-9` slack comes from the 10-term odd series of the rows part). -/

theorem log_sum_two_inner :
    -(10002824145 / 10 ^ 10 : ℝ) ≤ ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ∧
    ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ≤ -(10002824120 / 10 ^ 10 : ℝ) := by
  rw [E1_E2_sum_split _ (by
    intro h h6 _ hn
    have h61 : 61 ≤ h := by omega
    have hnk : h ∉ bandKeys := fun hm => hn (Or.inr hm)
    simp only [cS_band h h61, dn_zero h h61 hnk]; simp)]
  have e1 : ∑ h ∈ Icc (6 : ℕ) 60, ((cS h : ℚ) : ℝ) * Real.log h =
      ∑ h ∈ Icc 6 60, ((cc h : ℚ) : ℝ) * Real.log h := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [cS_row h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2]
  have e2 : bandKeys.map (fun h : ℕ => ((cS h : ℚ) : ℝ) * Real.log h) =
      bandKeys.map (fun h : ℕ => ((dn h : ℝ) * Real.log h) * (8 / 35 / 1000000)) := by
    apply List.map_congr_left
    intro h hh
    have := (bk_range h hh).1
    rw [cS_band h (by omega)]
    push_cast
    ring
  rw [e1, e2, List.sum_map_mul_right]
  have h1 := rows_log_two
  have h2 := band_log
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end R5Log4b

theorem log_sum_two :
    -(10002824145 / 10 ^ 10 : ℝ) ≤ ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ∧
    ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ≤ -(10002824120 / 10 ^ 10 : ℝ) := R5Log4b.log_sum_two_inner
