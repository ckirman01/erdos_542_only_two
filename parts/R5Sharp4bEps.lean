import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import parts.R5Rc
import parts.R5T4bFrame

/-!
# R5Sharp4bEps (task t80, package P5)   module `parts.r5p5.R5Sharp4bEps`
imports Mathlib, parts.r5.R5Rc (`rcF`), parts.r5p5.R5T4bFrame (table 4b data, `W4b`).  Source: t4sharp/Sharp4bEps.lean (the copy of `rcF` and of the table 4b
data, l.33-246, is dropped; the text from `Dq` on is unchanged).  Exports (root names): `Dq`, `cS`, `SumsTailStmt`, `LogSumStmt`, `SmallStmt`,
`sharp4b`, `F1_ge_one`, `sharp4b'`, `eps_core`, `F1_eps`, `F1_eps_all` (premises `hS : SumsTailStmt`, `hL : LogSumStmt`, `hSmall : SmallStmt` stay hypotheses).
`SumsTailStmt` is the statement of `sums_tail` (R5Sums4b), `LogSumStmt` of `log_sum_two` (R5Log4b), `SmallStmt` of `small_join` (R5SmallJoin).
Original header (t72): F1_eps gives one rational eps for each n >= 10^7: 2824/10^7 <= eps <= 2825/10^7,
rcF 6 420 W4b 1 (6n) <= 1 + eps + 1872/n, and for 1 <= a <= n with 40268000 <= 6n/a: 1 + eps - 3640*a/n <= rcF 6 420 W4b 1 (6n/a).
MEASURED: wall 7.5 s, peak RSS 2,624,164 KB.
-/
open Finset

/-- the same step weights as a rational. -/
def Dq (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) : ℚ :=
  W (Nat.gcd (d * k) P) h - (if q < h then W (Nat.gcd (d * k) P) (h - 1) else 0)

/-- the mean over a period of the step weights of `W4b` (same definition as in Sharp4bSums.lean / Sharp4bLog.lean) -/
def cS (h : ℕ) : ℚ := (∑ k ∈ Icc 1 420, Dq 6 420 W4b 1 h k) / 420

/-- literally the statement of `sums_tail` of parts/t4sharp/Sharp4bSums.lean (checked there, exit=0) -/
def SumsTailStmt : Prop := ∀ t : ℕ, 1200000 ≤ t →
    |((rcF 6 420 W4b 1 t : ℚ) : ℝ) + ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h| ≤
      (1091179 / 100 : ℝ) / t + (18535152000 : ℝ) / (t : ℝ) ^ 2

/-- literally the statement of `log_sum_two` of parts/t4sharp/Sharp4bLog.lean (checked there, exit=0) -/
def LogSumStmt : Prop :=
    -(10002824145 / 10 ^ 10 : ℝ) ≤ ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ∧
    ∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h ≤ -(10002824120 / 10 ^ 10 : ℝ)

/-- (a) -/
theorem sharp4b (hS : SumsTailStmt) (hL : LogSumStmt) :
    ∃ L : ℝ, (10002824 : ℝ) / 10 ^ 7 ≤ L ∧ L ≤ (10002825 : ℝ) / 10 ^ 7 ∧ ∀ t : ℕ, 1200000 ≤ t →
      |((rcF 6 420 W4b 1 t : ℚ) : ℝ) - L| ≤ (10912 : ℝ) / t + (18600000000 : ℝ) / (t : ℝ) ^ 2 := by
  refine ⟨-∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h, by linarith [hL.2], by linarith [hL.1], ?_⟩
  intro t ht
  have H := hS t ht
  have ht0 : (0 : ℝ) < t := by
    have : (1200000 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have h1 : (1091179 / 100 : ℝ) / t ≤ 10912 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le
  have h2 : (18535152000 : ℝ) / (t : ℝ) ^ 2 ≤ 18600000000 / (t : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [sub_neg_eq_add]
  linarith

/-- (b) -/
theorem F1_ge_one (hS : SumsTailStmt) (hL : LogSumStmt) (t : ℕ) (ht : 40268000 ≤ t) :
    1 ≤ rcF 6 420 W4b 1 t := by
  have H := abs_le.1 (hS t (by omega))
  have htr : (40268000 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have a1 : (1091179 / 100 : ℝ) / t ≤ (1091179 / 100 : ℝ) / 40268000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) htr
  have a2 : (18535152000 : ℝ) / (t : ℝ) ^ 2 ≤ (18535152000 : ℝ) / 40268000 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) htr 2)
  have hn : (1 : ℝ) + ((1091179 / 100 : ℝ) / 40268000 + (18535152000 : ℝ) / 40268000 ^ 2) ≤
      10002824120 / 10 ^ 10 := by norm_num
  have : (1 : ℝ) ≤ ((rcF 6 420 W4b 1 t : ℚ) : ℝ) := by linarith [H.1, hL.2]
  exact_mod_cast this

/-- (a'): `sharp4b` with the sharper bounds of `LogSumStmt` for `L` -/
theorem sharp4b' (hS : SumsTailStmt) (hL : LogSumStmt) :
    ∃ L : ℝ, (10002824120 : ℝ) / 10 ^ 10 ≤ L ∧ L ≤ (10002824145 : ℝ) / 10 ^ 10 ∧ ∀ t : ℕ, 1200000 ≤ t →
      |((rcF 6 420 W4b 1 t : ℚ) : ℝ) - L| ≤ (10912 : ℝ) / t + (18600000000 : ℝ) / (t : ℝ) ^ 2 := by
  refine ⟨-∑ h ∈ Icc (6 : ℕ) 300000, ((cS h : ℚ) : ℝ) * Real.log h, by linarith [hL.2], by linarith [hL.1], ?_⟩
  intro t ht
  have H := hS t ht
  have ht0 : (0 : ℝ) < t := by
    have : (1200000 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have h1 : (1091179 / 100 : ℝ) / t ≤ 10912 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le
  have h2 : (18535152000 : ℝ) / (t : ℝ) ^ 2 ≤ 18600000000 / (t : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [sub_neg_eq_add]
  linarith

/-! ## PART (c): `F1_eps` -/

/-- the abstract core: `F` is any function with a two-sided sharp tail around `L ∈ [1.0002824120, 1.0002824145]` -/
theorem eps_core (F : ℕ → ℚ) (L : ℝ) (hL1 : (10002824120 : ℝ) / 10 ^ 10 ≤ L)
    (hL2 : L ≤ (10002824145 : ℝ) / 10 ^ 10)
    (hF : ∀ t : ℕ, 1200000 ≤ t → |((F t : ℚ) : ℝ) - L| ≤ (10912 : ℝ) / t + (18600000000 : ℝ) / (t : ℝ) ^ 2)
    (n : ℕ) (hn : 10 ^ 7 ≤ n) :
    ∃ eps : ℚ, (2824 : ℚ) / 10 ^ 7 ≤ eps ∧ eps ≤ (2825 : ℚ) / 10 ^ 7 ∧
      F (6 * n) ≤ 1 + eps + 1872 / n ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ n → 40268000 ≤ 6 * n / a →
        1 + eps - 3640 * (a : ℚ) / n ≤ F (6 * n / a)) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ n → 6 * n / a < 40268000 → eps ≤ 3640 * (a : ℚ) / n) := by
  have hnR : (10 ^ 7 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < 1000 * n := by positivity
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊(L - 1) * (1000 * n)⌋ := ⟨_, rfl⟩
  have hz1 : (z : ℝ) ≤ (L - 1) * (1000 * n) := by rw [hz]; exact Int.floor_le _
  have hz2 : (L - 1) * (1000 * n) < z + 1 := by rw [hz]; exact Int.lt_floor_add_one _
  obtain ⟨eps, heps⟩ : ∃ eps : ℚ, eps = (z : ℚ) / (1000 * n) := ⟨_, rfl⟩
  have hec : (eps : ℝ) = (z : ℝ) / (1000 * n) := by rw [heps]; push_cast; ring
  have he1 : (eps : ℝ) ≤ L - 1 := by
    rw [hec, div_le_iff₀ hN0]; linarith
  have he2 : L - 1 < (eps : ℝ) + 1 / (1000 * n) := by
    rw [hec, ← add_div, lt_div_iff₀ hN0]; linarith
  have hsmall : (1 : ℝ) / (1000 * n) ≤ 1 / 10 ^ 10 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hlo : (2824 : ℝ) / 10 ^ 7 ≤ eps := by linarith
  have hhi : (eps : ℝ) ≤ (2825 : ℝ) / 10 ^ 7 := by linarith
  refine ⟨eps, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((2824 : ℚ) / 10 ^ 7 : ℚ) ≤ eps := by
      have h : (((2824 : ℚ) / 10 ^ 7 : ℚ) : ℝ) ≤ (eps : ℝ) := by push_cast; exact hlo
      exact_mod_cast h
    exact this
  · have h : (eps : ℝ) ≤ (((2825 : ℚ) / 10 ^ 7 : ℚ) : ℝ) := by push_cast; exact hhi
    exact_mod_cast h
  · -- (ii)
    have H := abs_le.1 (hF (6 * n) (by omega))
    have hc : ((6 * n : ℕ) : ℝ) = 6 * n := by push_cast; ring
    rw [hc] at H
    have hu : (1 : ℝ) / n ≤ 1 / 10 ^ 7 := one_div_le_one_div_of_le (by norm_num) hnR
    have hu0 : (0 : ℝ) < 1 / n := by positivity
    have e1 : (10912 : ℝ) / (6 * n) = (10912 / 6) * (1 / n) := by field_simp
    have e2 : (18600000000 : ℝ) / (6 * n) ^ 2 = (18600000000 / 36 * (1 / n)) * (1 / n) := by
      field_simp; norm_num
    have e3 : (1 : ℝ) / (1000 * n) = (1 / 1000) * (1 / n) := by field_simp
    have e4 : (1872 : ℝ) / n = 1872 * (1 / n) := by ring
    have k1 : ((18600000000 : ℝ) / 36 * (1 / n)) ≤ 52 := by nlinarith
    have k2 : ((18600000000 : ℝ) / 36 * (1 / n)) * (1 / n) ≤ 52 * (1 / n) :=
      mul_le_mul_of_nonneg_right k1 hu0.le
    have : (((F (6 * n) : ℚ) : ℝ)) ≤ ((1 + eps + 1872 / n : ℚ) : ℝ) := by
      rw [e1, e2] at H
      rw [e3] at he2
      push_cast
      rw [e4]
      linarith [H.2]
    exact_mod_cast this
  · -- (iii)
    intro a ha1 han ht
    have H := abs_le.1 (hF (6 * n / a) (by omega))
    set t' := 6 * n / a with ht'
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
    have htR : (40268000 : ℝ) ≤ t' := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t' := by linarith
    have hlt : 6 * n < a * (t' + 1) := by
      have := Nat.lt_mul_div_succ (6 * n) (show 0 < a by omega)
      rw [ht']; exact this
    have hltR : (6 : ℝ) * n < a * (t' + 1) := by exact_mod_cast hlt
    -- error ≤ 11374 / t'
    have g1 : (18600000000 : ℝ) / (t' : ℝ) ^ 2 ≤ 462 / t' := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      nlinarith
    have g2 : (10912 : ℝ) / t' + 462 / t' = 11374 / t' := by ring
    have g3 : (11374 : ℝ) / t' ≤ 3640 * a / n := by
      rw [div_le_div_iff₀ ht0 hn0]
      have : (a : ℝ) * 1 ≤ a * t' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have : ((1 + eps - 3640 * (a : ℚ) / n : ℚ) : ℝ) ≤ ((F t' : ℚ) : ℝ) := by
      have := H.1
      push_cast
      linarith
    exact_mod_cast this
  · -- small t'
    intro a ha1 han ht
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have ht' : 6 * n / a + 1 ≤ 40268000 := by omega
    have hlt : 6 * n < a * (6 * n / a + 1) := Nat.lt_mul_div_succ (6 * n) (show 0 < a by omega)
    have hlt2 : 6 * n < a * 40268000 :=
      lt_of_lt_of_le hlt (Nat.mul_le_mul_left a ht')
    have hlt2R : (6 : ℝ) * n < a * 40268000 := by exact_mod_cast hlt2
    have : (eps : ℝ) ≤ ((3640 * (a : ℚ) / n : ℚ) : ℝ) := by
      push_cast
      rw [le_div_iff₀ hn0]
      nlinarith
    exact_mod_cast this

/-- (c) `F1_eps`, for `d = 1`, table 4b -/
theorem F1_eps (hS : SumsTailStmt) (hL : LogSumStmt) (n : ℕ) (hn : 10 ^ 7 ≤ n) :
    ∃ eps : ℚ, (2824 : ℚ) / 10 ^ 7 ≤ eps ∧ eps ≤ (2825 : ℚ) / 10 ^ 7 ∧
      rcF 6 420 W4b 1 (6 * n) ≤ 1 + eps + 1872 / n ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → 40268000 ≤ 6 * n / a →
        1 + eps - 3640 * (a : ℚ) / n ≤ rcF 6 420 W4b 1 (6 * n / a) := by
  obtain ⟨L, hL1, hL2, hLt⟩ := sharp4b' hS hL
  obtain ⟨eps, h1, h2, h3, h4, -⟩ := eps_core (rcF 6 420 W4b 1) L hL1 hL2 hLt n hn
  exact ⟨eps, h1, h2, h3, h4⟩

/-- the finite table check (step 3 premise; NOT proved in any file yet) -/
def SmallStmt : Prop := ∀ t : ℕ, 6 ≤ t → t ≤ 40300000 → 1 ≤ rcF 6 420 W4b 1 t

/-- (c) with (iii) for every `1 ≤ a ≤ n` -/
theorem F1_eps_all (hS : SumsTailStmt) (hL : LogSumStmt) (hSmall : SmallStmt) (n : ℕ) (hn : 10 ^ 7 ≤ n) :
    ∃ eps : ℚ, (2824 : ℚ) / 10 ^ 7 ≤ eps ∧ eps ≤ (2825 : ℚ) / 10 ^ 7 ∧
      rcF 6 420 W4b 1 (6 * n) ≤ 1 + eps + 1872 / n ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → 1 + eps - 3640 * (a : ℚ) / n ≤ rcF 6 420 W4b 1 (6 * n / a) := by
  obtain ⟨L, hL1, hL2, hLt⟩ := sharp4b' hS hL
  obtain ⟨eps, h1, h2, h3, h4, h5⟩ := eps_core (rcF 6 420 W4b 1) L hL1 hL2 hLt n hn
  refine ⟨eps, h1, h2, h3, fun a ha1 han => ?_⟩
  by_cases ht : 40268000 ≤ 6 * n / a
  · exact h4 a ha1 han ht
  · have ht' : 6 * n / a < 40268000 := by omega
    have hge : 6 ≤ 6 * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    have := hSmall (6 * n / a) hge (by omega)
    have := h5 a ha1 han ht'
    linarith
