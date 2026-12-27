import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import parts.R5Rc
import parts.R5T2Frame
import parts.R5T2CostFrame
import parts.R5T2Cost0
import parts.R5T2Cost1
import parts.R5T2Cost2
import parts.R5T2Cost3
import parts.R5T2Cost4
import parts.R5T2Cost5
import parts.R5T2Cost6
import parts.R5T2Cost7
import parts.R5T2Cost8
import parts.R5T2CostTail

/-!
# R5Row2Cost (task t83, package P2 part 1), module `parts.r5p2a.R5Row2Cost`

TABLE 2 COST for every n >= 90001 (t = 6n), premise-free:  `row2_cost_all : ∀ n, 90001 ≤ n → rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000`.
Joins the start value (R5T2Cost0.cost0_start_bound), the nine segments (cost0_seg_file .. cost8_seg_file, t in (540000, 1080000]: n = 90001..180000) and the
tail `row2_cost_tail` (n >= 180001, R5T2CostTail).  Text of the old parts/Row2Cost.lean (named premises seg1..seg9, row2_cost_tail now discharged by the imports).
`row2_cost_scan` (the scan range alone, old name) is kept.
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
