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
# R5Sums4b (task t80, package P5)   module `parts.r5p5.R5Sums4b`
imports Mathlib, parts.r5.R5Rc (`rcF`), parts.r5p5.R5BandFrame, parts.r5p5.R5T4bFrame (table 4b data), parts.r5p5.R5Sharp4bEps (`Dq`, `cS`,
`SumsTailStmt`, `LogSumStmt`), parts.r5tc.R5TailCheck (the sharp tail, `R5TC.sharp_tail_rcF`).
Source: t4sharp/Sharp4bSums.lean (t68).  Dropped: the copies of `rcF`, of the table 4b data (and `example`), of `Dq` and `cS` (now imported).  All helpers
stand in `namespace R5Sums4b`; the export `sums_tail` is at ROOT with the old statement text: `sums_tail : SumsTailStmt` (same text, with explicit t, ht).

DEDUP (task t89): the local copy of the sharp tail (21 declarations, text equal to `R5TC.*`: odd_series log_ratio_bound abelA eta_bound tele cube_sum
harm_half block_A block_B Icc_one_eq_Ioc sharp_sum Dstep Dstep_tele W_steps Dstep_sum_zero rcF_steps per_mod per_reduce Dstep_eq Dstep_per
sharp_tail_rcF) is removed.  `Dq` here is still the root one of R5Sharp4bEps; it has the same body as `R5TC.Dq`, so `all_h` feeds `R5TC.sharp_tail_rcF`
with no bridge lemma.  Do NOT `open R5TC` as a whole: `R5Sums4b.Tn` (below) is not `R5TC.Tn`.  `pass1`, `pass2`, `bridge`, `sumL` stay here (not in R5TC).
The other constants of the module keep their types; `#print axioms sums_tail`: propext, Classical.choice, Quot.sound.
MEASURED (plain `lean -o`, real oleans, 2 vCPU worker, exit 0, no sorry; old and new file run alternately).  Wall time depends on the load of
the host, so compare only runs of the same window:
  quiet window   old 44.3 / 48.9 / 52.2 s     new 35.5 / 45.6 / 42.1 s
  loaded window  old 131.0 / 115.8 s          new 89.9 / 58.9 s
  peak RSS       old 3.53 - 3.55 GB (3,549,392 KB max)     new 3.37 - 3.39 GB (3,388,596 KB max)
  R5TailCheck must be built first (10.4 s, 3,018,832 KB).
-/
open Finset

namespace R5Sums4b

open R5TC (sharp_tail_rcF)

/-! ### integer loops and bridge for the band data (the sharp tail itself is `R5TC.sharp_tail_rcF`) -/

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


/-! ## the band: points and steps -/

theorem bv_big (l : List (Nat × Nat)) : ∀ (pos t : ℕ), pos + (l.map (·.1)).sum ≤ t → t4bBandVal pos l t = 0 := by
  induction l with
  | nil => intro pos t _; rfl
  | cons e l ih =>
    obtain ⟨w, v⟩ := e
    intro pos t h
    simp only [List.map_cons, List.sum_cons] at h
    unfold t4bBandVal
    rw [if_neg (by omega), if_neg (by omega)]
    exact ih (pos + w) t (by omega)

theorem hz4 (k s : ℕ) (hs : 300000 ≤ s) : W4b (Nat.gcd (1 * k) 420) s = 0 := by
  unfold W4b
  by_cases h1 : Nat.gcd (1 * k) 420 = 1
  · have : t4bW (Nat.gcd (1 * k) 420) s = 0 := by
      unfold t4bW
      rw [if_pos ⟨h1, by omega⟩]
      apply bv_big
      have := t4b_bands_end
      unfold t4bBandEnd at this
      omega
    rw [this]; simp
  · rw [t4bW_big _ h1 s (by omega)]; simp

/-- the band points `(b_i, v_i)`: the band `i` starts at `b_i` with value `v_i`; the last point is the end `300000`
(value `0`). -/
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
def Tn (h : ℕ) : ℤ := (pass1 (Dn h) (Cn h) 420).2
def Bn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.1
def Rn (h : ℕ) : ℤ := (pass2 (Dn h) (Cn h) (Tn h) 420).2.2.2

def e1t (h : ℕ) : ℤ := (h : ℤ) * (Bn h + 210 * |Cn h|)
def e2t (h : ℕ) : ℤ := (h : ℤ) ^ 2 * (315 * |Cn h| + 4 * Rn h)


/-- bounds of the 11 chunks (5 steps each) of the sums over `6 ≤ h ≤ 60`; the kernel loops are cut into chunks
so that no single kernel call needs much memory -/
def e1v (c : ℕ) : ℤ := [8699843411280, 5634084510600, 5675385732240, 3334576351680, 2361286828740, 3579918279840, 5806327853760, 4431835920120, 5987646310800, 6208656404160, 4610224755360].getD c 0
def e2v (c : ℕ) : ℤ := [3833791112998980, 3447362574512640, 7667870225996400, 8994702316217100, 6345394555218285, 9272009263393170, 12501259205193885, 15313124829687615, 47651164220163630, 43223917737584430, 30872376513583080].getD c 0

theorem e1c_0 : sumL (fun i => e1t (6 + 5 * 0 + i)) 5 ≤ e1v 0 := by decide +kernel
theorem e1c_1 : sumL (fun i => e1t (6 + 5 * 1 + i)) 5 ≤ e1v 1 := by decide +kernel
theorem e1c_2 : sumL (fun i => e1t (6 + 5 * 2 + i)) 5 ≤ e1v 2 := by decide +kernel
theorem e1c_3 : sumL (fun i => e1t (6 + 5 * 3 + i)) 5 ≤ e1v 3 := by decide +kernel
theorem e1c_4 : sumL (fun i => e1t (6 + 5 * 4 + i)) 5 ≤ e1v 4 := by decide +kernel
theorem e1c_5 : sumL (fun i => e1t (6 + 5 * 5 + i)) 5 ≤ e1v 5 := by decide +kernel
theorem e1c_6 : sumL (fun i => e1t (6 + 5 * 6 + i)) 5 ≤ e1v 6 := by decide +kernel
theorem e1c_7 : sumL (fun i => e1t (6 + 5 * 7 + i)) 5 ≤ e1v 7 := by decide +kernel
theorem e1c_8 : sumL (fun i => e1t (6 + 5 * 8 + i)) 5 ≤ e1v 8 := by decide +kernel
theorem e1c_9 : sumL (fun i => e1t (6 + 5 * 9 + i)) 5 ≤ e1v 9 := by decide +kernel
theorem e1c_10 : sumL (fun i => e1t (6 + 5 * 10 + i)) 5 ≤ e1v 10 := by decide +kernel
theorem e2c_0 : sumL (fun i => e2t (6 + 5 * 0 + i)) 5 ≤ e2v 0 := by decide +kernel
theorem e2c_1 : sumL (fun i => e2t (6 + 5 * 1 + i)) 5 ≤ e2v 1 := by decide +kernel
theorem e2c_2 : sumL (fun i => e2t (6 + 5 * 2 + i)) 5 ≤ e2v 2 := by decide +kernel
theorem e2c_3 : sumL (fun i => e2t (6 + 5 * 3 + i)) 5 ≤ e2v 3 := by decide +kernel
theorem e2c_4 : sumL (fun i => e2t (6 + 5 * 4 + i)) 5 ≤ e2v 4 := by decide +kernel
theorem e2c_5 : sumL (fun i => e2t (6 + 5 * 5 + i)) 5 ≤ e2v 5 := by decide +kernel
theorem e2c_6 : sumL (fun i => e2t (6 + 5 * 6 + i)) 5 ≤ e2v 6 := by decide +kernel
theorem e2c_7 : sumL (fun i => e2t (6 + 5 * 7 + i)) 5 ≤ e2v 7 := by decide +kernel
theorem e2c_8 : sumL (fun i => e2t (6 + 5 * 8 + i)) 5 ≤ e2v 8 := by decide +kernel
theorem e2c_9 : sumL (fun i => e2t (6 + 5 * 9 + i)) 5 ≤ e2v 9 := by decide +kernel
theorem e2c_10 : sumL (fun i => e2t (6 + 5 * 10 + i)) 5 ≤ e2v 10 := by decide +kernel


theorem sa_val : (bandKeys.map (fun h : ℕ => (h : ℤ) * |dn h|)).sum = 6995019925 := by
  have h := congrArg (fun l => (l.map (fun p : ℕ × ℤ => (p.1 : ℤ) * |p.2|)).sum) band_diffs
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  decide +kernel

theorem sb_val : (bandKeys.map (fun h : ℕ => (h : ℤ) ^ 2 * |dn h|)).sum = 519384733216313 := by
  have h := congrArg (fun l => (l.map (fun p : ℕ × ℤ => (p.1 : ℤ) ^ 2 * |p.2|)).sum) band_diffs
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  decide +kernel

/-! ### band: one loop over the indicator of `gcd k 420 = 1` (scaled by 1000000) -/

def D0 (k : ℕ) : ℤ := if Nat.gcd k 420 = 1 then 1000000 else 0
def C0n : ℤ := sumL (fun j => D0 (j + 1)) 420
def T0n : ℤ := (pass1 D0 C0n 420).2
def B0n : ℤ := (pass2 D0 C0n T0n 420).2.2.1
def R0n : ℤ := (pass2 D0 C0n T0n 420).2.2.2

theorem C0n_val : C0n = 96000000 := by decide +kernel
theorem T0n_val : T0n = 20160000000 := by decide +kernel
theorem B0n_val : B0n = 246960000000 := by decide +kernel
theorem R0n_val : R0n = 3139920000000 := by decide +kernel

theorem band_base :
    (8 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, ind k ∧
    (4 / 35 : ℚ) * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (ind (j + 1) - 8 / 35) ∧
    (∀ x < 420, |(∑ j ∈ range x, (ind (j + 1) - 8 / 35)) - 4 / 35| ≤ 7 / 5) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (ind (i + 1) - 8 / 35)) - 4 / 35)| ≤ 89 / 5) := by
  have hC : C0n = ∑ j ∈ range 420, D0 (j + 1) := sumL_eq _ _
  have hT : T0n = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * D0 (j + 1) - C0n) :=
    (pass1_sound D0 C0n 420).2
  have p2 := pass2_sound D0 C0n T0n 420
  have hd : ∀ k, ind k = (D0 k : ℚ) / 1000000 := by
    intro k; unfold ind D0; split_ifs <;> norm_num
  have H := bridge D0 ind hd C0n T0n B0n R0n hC hT p2.2.2.1 p2.2.2.2
  have e1 : (C0n : ℚ) / 420000000 = 8 / 35 := by rw [C0n_val]; norm_num
  have e2 : (T0n : ℚ) / (420 * 420000000) = 4 / 35 := by rw [T0n_val]; norm_num
  have e3 : (B0n : ℚ) / (420 * 420000000) = 7 / 5 := by rw [B0n_val]; norm_num
  have e4 : (R0n : ℚ) / (420 * 420000000) = 89 / 5 := by rw [R0n_val]; norm_num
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
    ((dn h : ℚ) / 1000000 * (8 / 35)) * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 W4b 1 h k ∧
    ((dn h : ℚ) / 1000000 * (4 / 35)) * ((420 : ℕ) : ℚ) =
      ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - (dn h : ℚ) / 1000000 * (8 / 35)) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - (dn h : ℚ) / 1000000 * (8 / 35))) -
      (dn h : ℚ) / 1000000 * (4 / 35)| ≤ |(dn h : ℚ) / 1000000| * (7 / 5)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1),
      (Dq 6 420 W4b 1 h (i + 1) - (dn h : ℚ) / 1000000 * (8 / 35))) - (dn h : ℚ) / 1000000 * (4 / 35))| ≤
      |(dn h : ℚ) / 1000000| * (89 / 5)) := by
  have H := scale_facts ind (8 / 35) (4 / 35) (7 / 5) (89 / 5) ((dn h : ℚ) / 1000000)
    band_base.1 band_base.2.1 band_base.2.2.1 band_base.2.2.2
  simp only [Dq_band h h1]
  exact H

/-! ### the quantities of the general lemma -/

def cc (h : ℕ) : ℚ := (Cn h : ℚ) / 420000000
def BB (h : ℕ) : ℚ := (Bn h : ℚ) / (420 * 420000000)
def RR (h : ℕ) : ℚ := (Rn h : ℚ) / (420 * 420000000)
def mm (h : ℕ) : ℚ := (Tn h : ℚ) / (420 * 420000000)

def cF (h : ℕ) : ℚ := if h ≤ 60 then cc h else (dn h : ℚ) / 1000000 * (8 / 35)
def mF (h : ℕ) : ℚ := if h ≤ 60 then mm h else (dn h : ℚ) / 1000000 * (4 / 35)
def BF (h : ℕ) : ℚ := if h ≤ 60 then BB h else |(dn h : ℚ) / 1000000| * (7 / 5)
def RF (h : ℕ) : ℚ := if h ≤ 60 then RR h else |(dn h : ℚ) / 1000000| * (89 / 5)

theorem bridge_h (h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 60) :
    cc h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 W4b 1 h k ∧
    mm h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - cc h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - cc h)) - mm h| ≤ BB h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq 6 420 W4b 1 h (i + 1) - cc h)) - mm h)| ≤ RR h) := by
  have hC : Cn h = ∑ j ∈ range 420, Dn h (j + 1) := sumL_eq _ _
  have hT : Tn h = ∑ x ∈ range 420, ∑ j ∈ range x, (420 * Dn h (j + 1) - Cn h) :=
    (pass1_sound (Dn h) (Cn h) 420).2
  have p2 := pass2_sound (Dn h) (Cn h) (Tn h) 420
  exact bridge (Dn h) (fun k => Dq 6 420 W4b 1 h k) (fun k => Dq_eq h k h6 h60) (Cn h) (Tn h) (Bn h) (Rn h) hC hT p2.2.2.1 p2.2.2.2

theorem blocks_sum (g : ℕ → ℤ) (v : ℕ → ℤ) (hv : ∀ c < 11, sumL (fun i => g (6 + 5 * c + i)) 5 ≤ v c) :
    ∑ h ∈ Icc 6 60, g h ≤ ∑ c ∈ range 11, v c := by
  have key : ∀ n, n ≤ 11 → ∑ h ∈ Ico 6 (6 + 5 * n), g h ≤ ∑ c ∈ range n, v c := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hv n (by omega)
      rw [sumL_eq] at h2
      rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive g (show 6 ≤ 6 + 5 * n by omega)
        (show 6 + 5 * n ≤ 6 + 5 * (n + 1) by omega)]
      have e : ∑ h ∈ Ico (6 + 5 * n) (6 + 5 * (n + 1)), g h = ∑ k ∈ range 5, g (6 + 5 * n + k) := by
        rw [Finset.sum_Ico_eq_sum_range g, show 6 + 5 * (n + 1) - (6 + 5 * n) = 5 by omega]
      linarith
  have := key 11 le_rfl
  have hI : Icc 6 60 = Ico 6 61 := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [hI]
  simpa using this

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

theorem abs_dn (h : ℕ) : |(dn h : ℚ) / 1000000| = |(dn h : ℚ)| / 1000000 := by
  rw [abs_div]; norm_num

theorem E1_le : (∑ h ∈ Icc (6 : ℕ) 300000, (h : ℚ) * (BF h + |cF h| / 2)) ≤ 1091179 / 100 := by
  have key : ∀ h : ℕ, (h : ℚ) * (BB h + |cc h| / 2) = (e1t h : ℚ) / (420 * 420000000) := by
    intro h
    unfold BB cc e1t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420000000)]
    push_cast
    field_simp
    ring
  have keyb : ∀ h ∈ bandKeys, (h : ℚ) * (BF h + |cF h| / 2) =
      (((h : ℤ) * |dn h| : ℤ) : ℚ) * (53 / 35 / 1000000) := by
    intro h hh
    have := (bk_range h hh).1
    simp only [BF, cF, if_neg (show ¬ h ≤ 60 by omega)]
    have a2 : |(dn h : ℚ) / 1000000 * (8 / 35)| = |(dn h : ℚ)| / 1000000 * (8 / 35) := by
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
      ∑ h ∈ Icc 6 60, (e1t h : ℚ) / (420 * 420000000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [BF, cF, if_pos (mem_Icc.1 hh).2]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) * (BF h + |cF h| / 2))).sum =
      (bandKeys.map (fun h : ℕ => (((h : ℤ) * |dn h| : ℤ) : ℚ) * (53 / 35 / 1000000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact keyb
  rw [e1, e2, lsum_mulr, sa_val, ← Finset.sum_div]
  have hs := blocks_sum e1t e1v (fun c hc => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
    · exact e1c_0
    · exact e1c_1
    · exact e1c_2
    · exact e1c_3
    · exact e1c_4
    · exact e1c_5
    · exact e1c_6
    · exact e1c_7
    · exact e1c_8
    · exact e1c_9
    · exact e1c_10)
  have hsv : ∑ c ∈ range 11, e1v c = 56329786358580 := by decide +kernel
  rw [hsv] at hs
  have h2 : ((∑ h ∈ Icc 6 60, e1t h : ℤ) : ℚ) ≤ (56329789000000 : ℤ) := by exact_mod_cast hs.trans (by norm_num)
  push_cast at h2 ⊢
  rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
  linarith

theorem E2_le : (∑ h ∈ Icc (6 : ℕ) 300000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h)) ≤ 18535152000 := by
  have key : ∀ h : ℕ, (h : ℚ) ^ 2 * (3 * |cc h| / 8 + 2 * RR h) = (e2t h : ℚ) / (840 * 420000000) := by
    intro h
    unfold RR cc e2t
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 420000000)]
    push_cast
    field_simp
    ring
  have keyb : ∀ h ∈ bandKeys, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) =
      (((h : ℤ) ^ 2 * |dn h| : ℤ) : ℚ) * (1249 / 35 / 1000000) := by
    intro h hh
    have := (bk_range h hh).1
    simp only [RF, cF, if_neg (show ¬ h ≤ 60 by omega)]
    have a2 : |(dn h : ℚ) / 1000000 * (8 / 35)| = |(dn h : ℚ)| / 1000000 * (8 / 35) := by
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
      ∑ h ∈ Icc 6 60, (e2t h : ℚ) / (840 * 420000000) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [← key h]
    simp only [RF, cF, if_pos (mem_Icc.1 hh).2]
  have e2 : (bandKeys.map (fun h : ℕ => (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h))).sum =
      (bandKeys.map (fun h : ℕ => (((h : ℤ) ^ 2 * |dn h| : ℤ) : ℚ) * (1249 / 35 / 1000000))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact keyb
  rw [e1, e2, lsum_mulr, sb_val, ← Finset.sum_div]
  have hs := blocks_sum e2t e2v (fun c hc => by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
    · exact e2c_0
    · exact e2c_1
    · exact e2c_2
    · exact e2c_3
    · exact e2c_4
    · exact e2c_5
    · exact e2c_6
    · exact e2c_7
    · exact e2c_8
    · exact e2c_9
    · exact e2c_10)
  have hsv : ∑ c ∈ range 11, e2v c = 189122972554549215 := by decide +kernel
  rw [hsv] at hs
  have h2 : ((∑ h ∈ Icc 6 60, e2t h : ℤ) : ℚ) ≤ (189122972557000000 : ℤ) := by exact_mod_cast hs.trans (by norm_num)
  push_cast at h2 ⊢
  rw [div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
  linarith


/-- the four hypotheses of `sharp_tail_rcF`, for every step `h` -/
theorem all_h (h : ℕ) (h6 : 6 ≤ h) :
    cF h * ((420 : ℕ) : ℚ) = ∑ k ∈ Icc 1 420, Dq 6 420 W4b 1 h k ∧
    mF h * ((420 : ℕ) : ℚ) = ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - cF h) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 W4b 1 h (j + 1) - cF h)) - mF h| ≤ BF h) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq 6 420 W4b 1 h (i + 1) - cF h)) - mF h)| ≤ RF h) := by
  by_cases hh : h ≤ 60
  · simp only [cF, mF, BF, RF, if_pos hh]
    exact bridge_h h h6 hh
  · simp only [cF, mF, BF, RF, if_neg hh]
    exact band_h h (by omega)

theorem cS_eq (h : ℕ) (h6 : 6 ≤ h) (h3 : h ≤ 300000) : cS h = cF h := by
  have := (all_h h h6).1
  unfold cS
  rw [← this]
  push_cast
  field_simp

theorem sums_tail_inner (t : ℕ) (ht : 1200000 ≤ t) :
    |((rcF 6 420 W4b 1 t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h| ≤
      (1091179 / 100 : ℝ) / t + (18535152000 : ℝ) / (t : ℝ) ^ 2 := by
  have H := sharp_tail_rcF 6 420 300000 1 W4b (by norm_num) (by norm_num) hz4
    cF mF BF RF (fun h hh => (all_h h (mem_Icc.1 hh).1).1) (fun h hh => (all_h h (mem_Icc.1 hh).1).2.1)
    (fun h hh => (all_h h (mem_Icc.1 hh).1).2.2.1) (fun h hh => (all_h h (mem_Icc.1 hh).1).2.2.2) t (by omega) (by omega)
  have e : ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h =
      ∑ h ∈ Icc (6 : ℕ) 300000, ((cF h : ℚ) : ℝ) * Real.log h := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [cS_eq h (mem_Icc.1 hh).1 (mem_Icc.1 hh).2]
  rw [e]
  have h1 : ((∑ h ∈ Icc (6 : ℕ) 300000, (h : ℚ) * (BF h + |cF h| / 2) : ℚ) : ℝ) ≤ 1091179 / 100 := by
    have := (Rat.cast_le (K := ℝ)).2 E1_le
    rwa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at this
  have h2 : ((∑ h ∈ Icc (6 : ℕ) 300000, (h : ℚ) ^ 2 * (3 * |cF h| / 8 + 2 * RF h) : ℚ) : ℝ) ≤ 18535152000 := by
    have := (Rat.cast_le (K := ℝ)).2 E2_le
    rwa [Rat.cast_ofNat] at this
  have ht0 : (0 : ℝ) < t := by
    have : (1200000 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine H.trans (add_le_add (div_le_div_of_nonneg_right h1 ht0.le)
    (div_le_div_of_nonneg_right h2 (by positivity)))

end R5Sums4b

theorem sums_tail (t : ℕ) (ht : 1200000 ≤ t) :
    |((rcF 6 420 W4b 1 t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h| ≤
      (1091179 / 100 : ℝ) / t + (18535152000 : ℝ) / (t : ℝ) ^ 2 := R5Sums4b.sums_tail_inner t ht
