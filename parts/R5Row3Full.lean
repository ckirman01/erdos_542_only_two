import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import parts.R5Rc
import parts.R5ChainStep
import parts.R5T3Frame
import parts.R5Row3Tail
import parts.R5T3BandFinal
import parts.R5Row3CostTail
import parts.R5Row3One
import parts.R5Cov3Scan2
import parts.R5Cov3Scan3
import parts.R5Cov3Scan5
import parts.R5Cov3Scan7
import parts.R5Cov3Tail2
import parts.R5Cov3Tail3
import parts.R5Cov3Tail5
import parts.R5Cov3Tail7
import parts.R5Cov3A
import parts.R5Cov3B
import parts.R5Cov3C
import parts.R5Cov3D
import parts.R5Cov3E
import parts.R5Row2Chain

/-!
# R5Row3Full (task t103, P4 part 1b): `row3_full_le`, 1000001 ≤ n ≤ 17640000, premise-free.

Source: parts/Row3Full.lean.  The structure `Row3Prem` (33 fields) is gone: every field is an imported root theorem of the P3 leaves
 split, small_upper, F1_lower (R5Row3Tail: row3_split, row3_small_upper, row3_F1_lower); band0..band3 (R5T3BandFinal: row3_band_free, which
 packs band0_first_file, band1..3_seg_file, the old `row3_band` with its premises); cost_tail (R5Row3CostTail: row3_cost_tail); cov_one (R5Row3One:
 row3_cov_one); cov_scan_d2/3/5, cov_d7 (R5Cov3Scan2/3/5/7: cov3_scan_d2, _d3, _d5, cov3_d7); cov_tail_d2/3/5/7 (R5Cov3Tail*); cov_d4 .. cov_d420
 (R5Cov3A..E: cov3_dD); chain1000 = `row2_chain` (R5Row2Chain).  Copies of table 3 (R5T3Frame), rcF (R5Rc), the chain step (R5ChainStep), Seg/Seg_trans
 (R5T3Band) are gone.  Root export: `row3_full_le` (statement text of the old theorem, no `P`).  Helpers in namespace R5Row3Full.
-/

namespace R5Row3Full

theorem W3_nonneg (g t : ℕ) : 0 ≤ W3 g t := by
  unfold W3; positivity

theorem dvd420_list : ∀ d ∈ List.range 421, d ∣ 420 →
    d ∈ [1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420] := by decide +kernel

/-- (1) the cost of row 3, every `n ≥ 1000001`. -/
theorem row3_cost (n : ℕ) (hn : 1000001 ≤ n) :
    rcF 6 420 W3 1 (6 * n) ≤ 99995 / 100000 := by
  by_cases h : 6 * n ≤ 18000000
  · have hpos : (0 : ℚ) < ((6 * n : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 6 * n)
    have h1 := row3_small_upper (6 * n) (by omega)
    have h2 := row3_band_free (6 * n) (by omega) h
    rw [row3_split]
    linarith
  · exact row3_cost_tail (6 * n) (by omega)

/-- coverage for `d ∣ 420`, `t ≥ 6`; `d = 1` only for `t < 25200`. -/
theorem row3_cov (d t : ℕ) (hd : d ∣ 420) (ht : 6 ≤ t) (h1 : d = 1 → t < 25200) :
    1 ≤ rcF 6 420 W3 d t := by
  have hle : d ≤ 420 := Nat.le_of_dvd (by norm_num) hd
  have hm := R5Row3Full.dvd420_list d (List.mem_range.2 (by omega)) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3_cov_one t ht (h1 rfl)
  · by_cases h : t ≤ 19999
    · exact cov3_scan_d2 t ht h
    · exact cov3_tail_d2 t (by omega)
  · by_cases h : t ≤ 9999
    · exact cov3_scan_d3 t ht h
    · exact cov3_tail_d3 t (by omega)
  · exact cov3_d4 t ht
  · by_cases h : t ≤ 9999
    · exact cov3_scan_d5 t ht h
    · exact cov3_tail_d5 t (by omega)
  · exact cov3_d6 t ht
  · by_cases h : t ≤ 9999
    · exact cov3_d7 t ht h
    · exact cov3_tail_d7 t (by omega)
  · exact cov3_d10 t ht
  · exact cov3_d12 t ht
  · exact cov3_d14 t ht
  · exact cov3_d15 t ht
  · exact cov3_d20 t ht
  · exact cov3_d21 t ht
  · exact cov3_d28 t ht
  · exact cov3_d30 t ht
  · exact cov3_d35 t ht
  · exact cov3_d42 t ht
  · exact cov3_d60 t ht
  · exact cov3_d70 t ht
  · exact cov3_d84 t ht
  · exact cov3_d105 t ht
  · exact cov3_d140 t ht
  · exact cov3_d210 t ht
  · exact cov3_d420 t ht

theorem row3_gap : (1 - 951 / 1000 : ℚ) / ((1000 + 1 : ℕ) : ℚ) < 1 - 99995 / 100000 := by norm_num

theorem row3_chain_aux (n : ℕ) (hn : 1000001 ≤ n) :
    (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ 4200) → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧
    (n ≤ 4200 * 4200 → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (1 ∉ B → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧ ∑ a ∈ B, (1 : ℚ) / a ≤ 1) :=
  rc_chain_step_t' 6 420 n 1000 4200 (by norm_num) W3 R5Row3Full.W3_nonneg (99995 / 100000) (951 / 1000) (by norm_num)
    (row3_cost n hn)
    (fun d t hd h6 _ h1 => row3_cov d t hd h6 (fun h => by have := h1 h; omega))
    (fun t ht _ => by
      have := row3_F1_lower t (by omega)
      exact this)
    row3_gap (row2_chain n hn)

end R5Row3Full

open R5Row3Full in
/-- MAIN: `S ≤ 1` for `1000001 ≤ n ≤ 17640000` and every valid `A`. -/
theorem row3_full_le (n : ℕ) (hn : 1000001 ≤ n) (hn2 : n ≤ 17640000) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 :=
  ((row3_chain_aux n hn).2 (by omega) A hA1 hA2).2
