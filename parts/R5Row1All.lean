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
import parts.R5ChainStep
import parts.R5T1Cost
import parts.R5T1CovSmall
import parts.R5T1CovRest
import parts.R5Row1Full
import parts.R5SharpTailB

/-!
# R5Row1All (task t102, package P2 part 3), module `parts.r5p2b.R5Row1All`

Text of the old parts/Row1NoBound.lean (task t9) with the structure `Row1Prem` replaced by the imported theorems:
  cost_mid  = `row1_cost` (R5T1Cost)                     cost_tail = `F1_upper` (R5SharpTailB, t >= 540006)
  cov2..cov6 = `cov_2`..`cov_6` (R5T1CovSmall)           covRest = `covAll_rest` (R5T1CovRest)
  cov1a, cov1b = `cov_1a`, `cov_1b` (R5T1CovSmall)       cov1tail = `F1_lower` (R5SharpTailB, t >= 40000)
`rcD0 rcMult rc_lemma1 rc_lemma2 rc_sum_eq_F rc_mult_eq_F rc_chain_step_t'` come from R5ChainStep (root names), the member bound
`rc_D0_ge_eleven` from R5Row1Full.  The 37-line `rc_table_H'` stays (new name R5Row1All.rc_table_H').

Root exports (old statement text, premise `P : Row1Prem` dropped):
  row1_all : 50001 <= n, members, lcm > n, 1 not in A, a member <= 300 -> sum < 1   (no upper bound on n)
  row1_hchain, row1_feeds_chain_step.
-/

namespace R5Row1All

/-- (copy of RelaxedRow1.lean) the covering hypotheses in the weak form: `d = 1` only below `q*T`. -/
theorem rc_table_H' (q P n T : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (C β : ℚ)
    (hF0 : rcF q P W 1 (q * n) ≤ C)
    (hF1 : ∀ d t, d ∣ P → q ≤ t → t ≤ q * n → (d = 1 → t < q * T) → 1 ≤ rcF q P W d t)
    (hFβ : ∀ t, q * T ≤ t → t ≤ q * n → β ≤ rcF q P W 1 t) :
    ∑ m ∈ Finset.Icc 1 n, rcw q P n W m ≤ C ∧
    (∀ a, 1 ≤ a → a ≤ n → ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a (rcw q P n W)) ∧
    (∀ a, 1 ≤ a → a ≤ n → (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a (rcw q P n W)) := by
  refine ⟨by rw [rc_sum_eq_F q P n hq]; exact hF0, ?_, ?_⟩
  · intro a ha han hnot
    rw [rc_mult_eq_F q P n a hq ha]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha
    have hq1 : q ≤ q * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left q han
    have hd1 : Nat.gcd a P = 1 → q * n / a < q * T := by
      intro hg
      have hc : Nat.Coprime a P := hg
      have hlt : n < a * T := by
        by_contra hh
        exact hnot ⟨hc, by omega⟩
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc q * n < q * (a * T) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = q * T * a := by ring
    have hq2 : q * n / a ≤ q * n := Nat.div_le_self _ _
    have := hF1 (Nat.gcd a P) (q * n / a) (Nat.gcd_dvd_right a P) hq1 hq2 hd1
    exact div_le_div_of_nonneg_right this hpos.le
  · rintro a ha han ⟨hc, haT⟩
    rw [rc_mult_eq_F q P n a hq ha, Nat.Coprime.gcd_eq_one hc]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha
    have : q * T ≤ q * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc q * T * a = q * (a * T) := by ring
        _ ≤ q * n := Nat.mul_le_mul_left q haT
    have := hFβ (q * n / a) this (Nat.div_le_self _ _)
    exact div_le_div_of_nonneg_right this hpos.le

/-! ## The premises and the main theorem -/

theorem dvd420_cases : ∀ d ∈ List.range 421, d ∣ 420 →
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d ∈ covRestDs := by decide +kernel

/-- Table 1, cost: `F_1(6n) ≤ 99808/100000` for every `n ≥ 50001`. -/
theorem row1_cost_all (n : ℕ) (hn : 50001 ≤ n) :
    rcF 6 420 Wq 1 (6 * n) ≤ 99808 / 100000 := by
  by_cases h : n ≤ 90000
  · have := row1_cost n hn h
    linarith
  · exact F1_upper (6 * n) (by omega)

/-- Table 1, coverage `hF1`: `1 ≤ F_d(t)` for `d ∣ 420`, `t ≥ 6`, and `d = 1` only for `t < 1800`. -/
theorem row1_cov_one (d t : ℕ) (hd : d ∣ 420) (ht : 6 ≤ t) (hd1 : d = 1 → t < 1800) :
    1 ≤ rcF 6 420 Wq d t := by
  have hle : d ≤ 420 := Nat.le_of_dvd (by norm_num) hd
  rcases dvd420_cases d (List.mem_range.2 (by omega)) hd with h | h | h | h | h | h | h
  · subst h; exact cov_1a t ht (hd1 rfl)
  · subst h; exact cov_2 t ht
  · subst h; exact cov_3 t ht
  · subst h; exact cov_4 t ht
  · subst h; exact cov_5 t ht
  · subst h; exact cov_6 t ht
  · exact covAll_rest d h t ht

/-- Table 1, coverage `hFβ`: `979/1000 ≤ F_1(t)` for `t ≥ 1800`. -/
theorem row1_cov_beta (t : ℕ) (ht : 1800 ≤ t) : (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t := by
  by_cases h : t ≤ 40000
  · exact cov_1b t ht h
  · exact F1_lower t (by omega)

end R5Row1All

/-- MAIN THEOREM.  No upper bound on `n`; `1 ∉ A`; a member `≤ 300`: the sum is `< 1`. -/
theorem row1_all (n : ℕ) (hn : 50001 ≤ n) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) (hs : ∃ s ∈ A, s ≤ 300) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  obtain ⟨H1, H2, H3⟩ := R5Row1All.rc_table_H' 6 420 n 300 (by norm_num) Wq (99808 / 100000) (979 / 1000)
    (R5Row1All.row1_cost_all n hn)
    (fun d t hd ht _ hd1 => R5Row1All.row1_cov_one d t hd ht hd1)
    (fun t ht _ => R5Row1All.row1_cov_beta t ht)
  by_contra h
  push Not at h
  obtain ⟨s, hsA, hsT⟩ := hs
  have := (rc_lemma2 n 300 420 A hA1 hA2 (rcw 6 420 n Wq)
    (fun m => div_nonneg (Wq_nonneg _ _) (Nat.cast_nonneg m))
    (99808 / 100000) (979 / 1000) (by norm_num) H1
    (fun a ha => H2 a (hA1 a ha).1 (hA1 a ha).2) (fun a ha => H3 a (hA1 a ha).1 (hA1 a ha).2)
    11 (by norm_num) (by norm_num) (R5Row1Full.rc_D0_ge_eleven n 300 A hA1 h1) h).1 s hsA
  omega

/-- The premise `hchain'` of `rc_chain_step_t'`/`_tM'`/`rc_chain_step_gt'` for `T1 = 300`, every `n ≥ 50001`. -/
theorem row1_hchain (n : ℕ) (hn : 50001 ≤ n) :
    ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ 300) → ∑ a ∈ B, (1 : ℚ) / a < 1 :=
  fun B hB1 hB2 h1 hs => row1_all n hn B hB1 hB2 h1 hs

/-- `rc_chain_step_t'` with `T1 = 300` and `n ≥ 50001`: its `hchain` is `row1_hchain`. -/
theorem row1_feeds_chain_step (q P' n T2 : ℕ) (hn : 50001 ≤ n) (hq : 1 ≤ q)
    (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t) (C β : ℚ) (hβ : β ≤ 1)
    (hF0 : rcF q P' W 1 (q * n) ≤ C)
    (hF1 : ∀ d t, d ∣ P' → q ≤ t → t ≤ q * n / (300 + 1) → (d = 1 → t < q * T2) →
      1 ≤ rcF q P' W d t)
    (hFβ : ∀ t, q * T2 ≤ t → t ≤ q * n / (300 + 1) → β ≤ rcF q P' W 1 t)
    (hgap : (1 - β) / ((300 + 1 : ℕ) : ℚ) < 1 - C) :
    (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T2) → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧
    (n ≤ T2 * T2 → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (1 ∉ B → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧ ∑ a ∈ B, (1 : ℚ) / a ≤ 1) :=
  rc_chain_step_t' q P' n 300 T2 hq W hW C β hβ hF0 hF1 hFβ hgap (row1_hchain n hn)
