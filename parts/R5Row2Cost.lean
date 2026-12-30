module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import parts.R5Rc
public import parts.R5T2Frame
public import parts.R5T2CostFrame
public import parts.R5T2Cost0
public import parts.R5T2Cost1
public import parts.R5T2Cost2
public import parts.R5T2Cost3
public import parts.R5T2Cost4
public import parts.R5T2Cost5
public import parts.R5T2Cost6
public import parts.R5T2Cost7
public import parts.R5T2Cost8
public import parts.R5T2CostTail

@[expose] public section

/-!
# R5Row2Cost
-/

open R5T2Cost in
theorem row2_cost_scan : ∀ n : ℕ, 90001 ≤ n → n ≤ 180000 → rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000 := by
  intro n h1 h2
  have h : Seg 540000 99908322211108175 1080000 99912001402529359 :=
    (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans (Seg_trans
      cost0_seg_file cost1_seg_file) cost2_seg_file) cost3_seg_file) cost4_seg_file) cost5_seg_file)
      cost6_seg_file) cost7_seg_file) cost8_seg_file)
  exact cost_of_bound 540000 1080000 (h cost0_start_bound).1 n (by omega) (by omega)

/-- the cost bound of table 2 for EVERY `n ≥ 90001`: scan up to `180000`, tail from `180001`. -/
theorem row2_cost_all : ∀ n : ℕ, 90001 ≤ n → rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000 := by
  intro n h1
  by_cases h : n ≤ 180000
  · exact row2_cost_scan n h1 h
  · exact row2_cost_tail n (by omega)
