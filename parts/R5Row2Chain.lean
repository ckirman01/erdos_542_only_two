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
import parts.R5T2Frame
import parts.R5T2CostTail
import parts.R5T2CovD1
import parts.R5T2DivScan
import parts.R5Row1All
import parts.R5ChainFrame
import parts.R5ChainCovA
import parts.R5ChainCovB
import parts.R5ChainCovC
import parts.R5ChainCovD
import parts.R5ChainCovD1

/-!
# R5Row2Chain (task t103, P4 part 1b): `row2_chain`, n ≥ 1000001, premise-free.

Source: parts/chaint3/Chain.lean (theorem `row2_chain`; the copies of the chain step, rcF and table 2 are gone: they are
R5ChainStep, R5Rc, R5T2Frame).  Statement text = the old conclusion with the 48 named premises dropped; each premise is an imported root theorem:
 * row2_cost_tail (R5T2CostTail); cov2_d1_F1, cov2_d1_Fbeta (R5T2CovD1); cov2_d2 .. cov2_d420 (R5T2DivScan);
 * cov2t_d2 .. cov2t_d420 (R5ChainCovA..D), cov2t_d1 (R5ChainCovD1); row1_all (R5Row1All).
Root export: `row2_chain`.  Names `R5Row2Chain.*` are local helpers.
-/

namespace R5Row2Chain

theorem W2_nonneg (g t : ℕ) : 0 ≤ W2 g t := by
  unfold W2; positivity

theorem dvd420_list : ∀ d ∈ List.range 421, d ∣ 420 →
    d ∈ [1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420] := by decide +kernel

end R5Row2Chain

theorem row2_chain :
    ∀ n : ℕ, 1000001 ≤ n → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) → 1 ∉ B → (∃ s ∈ B, s ≤ 1000) →
      ∑ a ∈ B, (1 : ℚ) / a < 1 := by
  intro n hn
  have hF1 : ∀ d t, d ∣ 420 → 6 ≤ t → t ≤ 6 * n / (300 + 1) → (d = 1 → t < 6 * 1000) →
      1 ≤ rcF 6 420 W2 d t := by
    intro d t hd h6 _ h1
    have hle : d ≤ 420 := Nat.le_of_dvd (by norm_num) hd
    have hm := R5Row2Chain.dvd420_list d (List.mem_range.2 (by omega)) hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    by_cases ht : t ≤ 19933
    · rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cov2_d1_F1 t h6 ht (h1 rfl)
      · exact cov2_d2 t h6 ht
      · exact cov2_d3 t h6 ht
      · exact cov2_d4 t h6 ht
      · exact cov2_d5 t h6 ht
      · exact cov2_d6 t h6 ht
      · exact cov2_d7 t h6 ht
      · exact cov2_d10 t h6 ht
      · exact cov2_d12 t h6 ht
      · exact cov2_d14 t h6 ht
      · exact cov2_d15 t h6 ht
      · exact cov2_d20 t h6 ht
      · exact cov2_d21 t h6 ht
      · exact cov2_d28 t h6 ht
      · exact cov2_d30 t h6 ht
      · exact cov2_d35 t h6 ht
      · exact cov2_d42 t h6 ht
      · exact cov2_d60 t h6 ht
      · exact cov2_d70 t h6 ht
      · exact cov2_d84 t h6 ht
      · exact cov2_d105 t h6 ht
      · exact cov2_d140 t h6 ht
      · exact cov2_d210 t h6 ht
      · exact cov2_d420 t h6 ht
    · have ht' : 19934 ≤ t := by omega
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (h1 rfl) (by omega)
      · exact cov2t_d2 t ht'
      · exact cov2t_d3 t ht'
      · exact cov2t_d4 t ht'
      · exact cov2t_d5 t ht'
      · exact cov2t_d6 t ht'
      · exact cov2t_d7 t ht'
      · exact cov2t_d10 t ht'
      · exact cov2t_d12 t ht'
      · exact cov2t_d14 t ht'
      · exact cov2t_d15 t ht'
      · exact cov2t_d20 t ht'
      · exact cov2t_d21 t ht'
      · exact cov2t_d28 t ht'
      · exact cov2t_d30 t ht'
      · exact cov2t_d35 t ht'
      · exact cov2t_d42 t ht'
      · exact cov2t_d60 t ht'
      · exact cov2t_d70 t ht'
      · exact cov2t_d84 t ht'
      · exact cov2t_d105 t ht'
      · exact cov2t_d140 t ht'
      · exact cov2t_d210 t ht'
      · exact cov2t_d420 t ht'
  have hFb : ∀ t, 6 * 1000 ≤ t → t ≤ 6 * n / (300 + 1) → (99 : ℚ) / 100 ≤ rcF 6 420 W2 1 t := by
    intro t h1 _
    by_cases ht : t ≤ 19933
    · exact cov2_d1_Fbeta t h1 ht
    · exact cov2t_d1 t (by omega)
  exact (rc_chain_step_t' 6 420 n 300 1000 (by norm_num) W2 R5Row2Chain.W2_nonneg (99995 / 100000) (99 / 100)
    (by norm_num) (row2_cost_tail n (by omega)) hF1 hFb (by norm_num)
    (row1_all n (by omega))).1

