import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# R5PrimeWin (task t80, package P5)   module `parts.r5p5.R5PrimeWin`   Mathlib only (no parts import)
Source: parts/ThetaBounds.lean (t55), text unchanged (namespace `ThetaBounds`: Chebyshev bounds for θ and primes in windows, 620 l).
EXPORT (root): `sum_inv_primes_window`, with the text of the premise `hw` of T4bAssembly (explicit binders; `ThetaBounds.sum_inv_primes_window`
has implicit ones): a one-line wrapper at the end of the file.
MEASURED: wall 10.2 s, peak RSS 3,437,268 KB.
Original header of ThetaBounds.lean follows.
-/
/-!
# Chebyshev bounds for θ, and primes in intervals (task t55).  Self-contained.

The method is Chebyshev's combination `⌊x⌋!⌊x/30⌋! / (⌊x/2⌋!⌊x/3⌋!⌊x/5⌋!)`; the layout of
steps follows `QL/Num/Prime/Between.lean` (Anthropic, Apache 2.0), written again here.

## Proved (namespace `ThetaBounds`), `A = log 2/2 + log 3/3 + log 5/5 - log 30/30 ∈ [0.92129, 0.921293]`
Chebyshev functions:
* `cheb_bounds`     y ≥ 30    : |cheb y - A y| ≤ (5/2) log y
* `psi_ge`          y ≥ 30    : A y - (5/2) log y ≤ ψ y
* `psi_sub_psi_le`  y ≥ 30    : ψ y - ψ (y/6) ≤ A y + (5/2) log y
* `psi_le`          y ≥ 0     : ψ y ≤ (6/5) A y + log² y + 50          (6A/5 = 1.10555…)
* `psi_le'`         y ≥ 210   : ψ y ≤ 1.0845 y + 2 log² y + 5 log y + 100
* `theta_ge`        y ≥ 20000 : 0.9 y ≤ θ y
* `theta_le`        y ≥ 10000 : θ y ≤ 1.12 y
(1) `theta_sub_half`  x ≥ 20000 : 0.34 x ≤ θ x - θ (x/2)
Primes (sums are `∑ q ∈ Ioc ⌊·⌋₊ ⌊·⌋₊ with q.Prime, 1/q` in ℝ):
(3) `sum_inv_ge_of_theta`  general a, b: θ t ≥ a t on [b y/a, z], θ y ≤ b y, 0 < a ≤ b, 1 < y ≤ z
        ⇒ a log (a z / (b y)) / log z ≤ ∑_{y<q≤z} 1/q
    `sum_inv_primes_window`  1 ≤ u ≤ v, n/v ≥ 16100 :
        0.9 log (0.9 v / (1.12 u)) / log n ≤ ∑_{n/v<q≤n/u} 1/q
    `sum_inv_primes_half`    n ≥ 32200 : 0.42 / log n ≤ ∑_{n/2<q≤n} 1/q      (c₂ = 0.42)

## Only measured or classical, NOT proved here
The truth is θ x ~ x, so θ x - θ (x/2) ~ x/2 (proved: 0.34), and
`∑_{n/2<q≤n} 1/q ~ log 2 / log n = 0.693…/ log n` (proved: 0.42).
The window bound has `0.9 log(0.804 v/u)`; the truth is `log (v/u)`.  It says nothing if v/u ≤ 1.245.
-/

open Finset Real MeasureTheory Chebyshev
open ArithmeticFunction (vonMangoldt)
open scoped Nat

namespace ThetaBounds

/-! ## Factorials -/

/-- `log ⌊y⌋!` -/
noncomputable def logFact (y : ℝ) : ℝ := Real.log ⌊y⌋₊ !

theorem log_factorial_eq {n N : ℕ} (le : n ≤ N) :
    Real.log (n ! : ℝ) = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  have h1 : Real.log (n ! : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
    clear le
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le n), ← ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
  have h2 := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum vonMangoldt n
  rw [ArithmeticFunction.vonMangoldt_mul_zeta] at h2
  have h3 : Real.log (n ! : ℝ) = ∑ d ∈ Ioc 0 n, vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    rw [h1]; simpa [ArithmeticFunction.log_apply] using h2
  rw [h3]
  refine sum_subset (Ioc_subset_Ioc_right le) fun d hd out => ?_
  rw [mem_Ioc] at hd out
  rw [Nat.div_eq_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Stirling for real arguments, both sides. -/
theorem logFact_bounds {y : ℝ} (hy : 1 ≤ y) :
    y * Real.log y - y - Real.log y / 2 + 4 / 5 ≤ logFact y ∧
      logFact y ≤ y * Real.log y - y + Real.log y / 2 + 1 := by
  set n := ⌊y⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hy)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y < n + 1 := Nat.lt_floor_add_one y
  have hy0 : 0 < y := by linarith
  have hl : Real.log n ≤ Real.log y := Real.log_le_log hn0 hny
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- y log y - y - (n log n - n) lies between 0 and log y
  have h1 : y - n ≤ y * (Real.log y - Real.log n) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hn0)
    rw [Real.log_div hy0.ne' hn0.ne', inv_div] at this
    have := mul_le_mul_of_nonneg_left this hy0.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hy0.ne'] at this
  have h2 : (n : ℝ) * (Real.log y - Real.log n) ≤ y - n := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hn0)
    rw [Real.log_div hy0.ne' hn0.ne'] at this
    have := mul_le_mul_of_nonneg_left this hn0.le
    rwa [mul_sub (n : ℝ) (y / n), mul_one, mul_div_cancel₀ _ hn0.ne'] at this
  have lo : (n : ℝ) * Real.log n - n ≤ y * Real.log y - y := by
    nlinarith [mul_le_mul_of_nonneg_right hny hln]
  -- Stirling
  have up : Real.log (n ! : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hm]
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp] at h
    have hm0 : (0 : ℝ) < (m.succ : ℝ) := by positivity
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      Real.log_div (Real.exp_ne_zero 1) h2, Real.log_exp, Real.log_sqrt (by norm_num),
      Real.log_mul two_ne_zero hm0.ne', Real.log_div hm0.ne' (Real.exp_ne_zero 1),
      Real.log_exp] at h
    nlinarith [h]
  have low := Stirling.le_log_factorial_stirling (n := n + 1) (by omega)
  have fs : Real.log ((n + 1)! : ℝ) = Real.log (n + 1) + Real.log (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast; ring
  rw [fs] at low
  push_cast at low
  -- `x log x - x - log x / 2` hardly decreases between `y` and `n + 1`
  have mono : y * Real.log y - y - Real.log y / 2 - 1 / 10 ≤
      (n + 1) * Real.log (n + 1) - (n + 1) - Real.log (n + 1) / 2 := by
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hm : (0 : ℝ) < n + 1 := by positivity
    set d : ℝ := n + 1 - y with hd
    have d0 : 0 ≤ d := by linarith
    have d1 : d ≤ 1 := by linarith
    have l2 : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log (by norm_num) (by linarith)
    have r : d / (n + 1) ≤ Real.log (n + 1) - Real.log y := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hm hy0)
      rw [Real.log_div hm.ne' hy0.ne', inv_div] at this
      refine le_trans (le_of_eq ?_) this
      rw [hd]; field_simp
    have q : d * (1 / 4) ≤ (y - 1 / 2) * (d / (n + 1)) := by
      have : 1 / 4 ≤ (y - 1 / 2) / (n + 1) := by
        rw [le_div_iff₀ hm]; linarith
      calc d * (1 / 4) ≤ d * ((y - 1 / 2) / (n + 1)) := mul_le_mul_of_nonneg_left this d0
        _ = (y - 1 / 2) * (d / (n + 1)) := by ring
    have q2 := mul_le_mul_of_nonneg_left r (show 0 ≤ y - 1 / 2 by linarith)
    have q3 := mul_le_mul_of_nonneg_left l2 d0
    have e : (n + 1) * Real.log (n + 1) - (n + 1) - Real.log (n + 1) / 2
        - (y * Real.log y - y - Real.log y / 2)
        = d * Real.log (n + 1) - d + (y - 1 / 2) * (Real.log (n + 1) - Real.log y) := by
      rw [hd]; ring
    have q4 := mul_le_mul_of_nonneg_left (Real.log_two_gt_d9.le) d0
    linarith
  have pi : (9 : ℝ) / 10 ≤ Real.log (2 * π) / 2 := by
    have h6 : Real.log (25 / 4) ≤ Real.log (2 * π) :=
      Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d2])
    have h7 : Real.log (25 / 4) = 2 * Real.log 5 - 2 * Real.log 2 := by
      rw [show (25 : ℝ) / 4 = (5 / 2) ^ 2 by norm_num, Real.log_pow,
        Real.log_div (by norm_num) (by norm_num)]
      push_cast; ring
    rw [h7] at h6
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  unfold logFact
  rw [← hn]
  constructor <;> linarith

/-! ## Chebyshev's combination -/

noncomputable def cheb (y : ℝ) : ℝ :=
  logFact y - logFact (y / 2) - logFact (y / 3) - logFact (y / 5) + logFact (y / 30)

noncomputable def A : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem A_bounds : (92129 : ℝ) / 100000 ≤ A ∧ A ≤ 921293 / 1000000 := by
  unfold A
  rw [log_30]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

def weight (u : ℕ) : ℤ := u - (u / 2 : ℕ) - (u / 3 : ℕ) - (u / 5 : ℕ) + (u / 30 : ℕ)

theorem weight_nonneg (u : ℕ) : 0 ≤ weight u := by unfold weight; omega

theorem weight_le_one (u : ℕ) : weight u ≤ 1 := by unfold weight; omega

theorem cheb_eq (y : ℝ) : cheb y = ∑ d ∈ Ioc 0 ⌊y⌋₊, vonMangoldt d * weight (⌊y⌋₊ / d) := by
  simp only [cheb, logFact, Nat.floor_div_ofNat, log_factorial_eq (Nat.div_le_self ..)]
  simp only [log_factorial_eq (le_refl ⌊y⌋₊), ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight, Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.div_div_eq_div_mul,
    mul_comm d]
  ring

theorem cheb_bounds {y : ℝ} (hy : 30 ≤ y) :
    A * y - 5 / 2 * Real.log y ≤ cheb y ∧ cheb y ≤ A * y + 5 / 2 * Real.log y := by
  have hy0 : 0 < y := by linarith
  have h1 := logFact_bounds (y := y) (by linarith)
  have h2 := logFact_bounds (y := y / 2) (by linarith)
  have h3 := logFact_bounds (y := y / 3) (by linarith)
  have h5 := logFact_bounds (y := y / 5) (by linarith)
  have h30 := logFact_bounds (y := y / 30) (by linarith)
  rw [Real.log_div hy0.ne' (by norm_num)] at h2 h3 h5 h30
  have l30 := log_30
  have a2 := Real.log_two_gt_d9
  have a3 := Real.log_three_gt_d9
  have a5 := Real.log_five_gt_d9
  have b2 := Real.log_two_lt_d9
  have b3 := Real.log_three_lt_d9
  have b5 := Real.log_five_lt_d9
  have hA : A * y = y * (Real.log 2 / 2) + y * (Real.log 3 / 3) + y * (Real.log 5 / 5)
      - y * (Real.log 30 / 30) := by unfold A; ring
  unfold cheb
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h30.1, h30.2]

/-! ## Bounds for ψ -/

theorem cheb_le_psi (y : ℝ) : cheb y ≤ ψ y := by
  rw [cheb_eq, psi]
  exact sum_le_sum fun d _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
    (by exact_mod_cast weight_le_one _)

theorem psi_eq_sum_of_le {x y : ℝ} (h : x ≤ y) :
    ψ x = ∑ d ∈ Ioc 0 ⌊y⌋₊, if d ≤ ⌊x⌋₊ then vonMangoldt d else 0 := by
  have : (Ioc 0 ⌊y⌋₊).filter (· ≤ ⌊x⌋₊) = Ioc 0 ⌊x⌋₊ := by
    have := Nat.floor_mono h
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  rw [psi, ← sum_filter, this]

/-- The weight is at least `1[u ≥ 1] - 1[u ≥ 6] + 1[u ≥ 7] - 1[u ≥ 10]`. -/
theorem psi_le_cheb {y : ℝ} (hy : 0 ≤ y) :
    ψ y ≤ cheb y + ψ (y / 6) - ψ (y / 7) + ψ (y / 10) := by
  rw [cheb_eq, psi_eq_sum_of_le (le_refl y), psi_eq_sum_of_le (show y / 6 ≤ y by linarith),
    psi_eq_sum_of_le (show y / 7 ≤ y by linarith), psi_eq_sum_of_le (show y / 10 ≤ y by linarith),
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mem_Ioc] at hd
  set N := ⌊y⌋₊ with hN
  have key : ∀ k : ℕ, 0 < k → (d ≤ N / k ↔ k ≤ N / d) := fun k hk => by
    rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hd.1, mul_comm]
  simp only [Nat.floor_div_ofNat, ← hN, key 6 (by norm_num), key 7 (by norm_num),
    key 10 (by norm_num), ite_eq_left hd.2]
  have hu : 1 ≤ N / d := Nat.div_pos hd.2 hd.1
  have hv := ArithmeticFunction.vonMangoldt_nonneg (n := d)
  have w0 : (0 : ℝ) ≤ weight (N / d) := by exact_mod_cast weight_nonneg _
  have w1 : N / d < 6 ∨ (7 ≤ N / d ∧ N / d < 10) → (weight (N / d) : ℝ) = 1 := fun h => by
    have : weight (N / d) = 1 := by unfold weight; omega
    exact_mod_cast this
  have hvw := mul_nonneg hv w0
  by_cases h6 : 6 ≤ N / d
  · by_cases h7 : 7 ≤ N / d
    · by_cases h10 : 10 ≤ N / d
      · simp only [ite_eq_left h6, ite_eq_left h7, ite_eq_left h10]; linarith
      · rw [w1 (Or.inr ⟨h7, by omega⟩)]
        simp only [ite_eq_left h6, ite_eq_left h7, ite_eq_right h10]; linarith
    · simp only [ite_eq_left h6, ite_eq_right h7, ite_eq_right (show ¬ 10 ≤ N / d by omega)]; linarith
  · rw [w1 (Or.inl (by omega))]
    simp only [ite_eq_right h6, ite_eq_right (show ¬ 7 ≤ N / d by omega),
      ite_eq_right (show ¬ 10 ≤ N / d by omega)]
    linarith

theorem psi_ge {y : ℝ} (hy : 30 ≤ y) : A * y - 5 / 2 * Real.log y ≤ ψ y :=
  (cheb_bounds hy).1.trans (cheb_le_psi y)

theorem psi_sub_psi_le {y : ℝ} (hy : 30 ≤ y) : ψ y - ψ (y / 6) ≤ A * y + 5 / 2 * Real.log y := by
  have h1 := psi_le_cheb (y := y) (by linarith)
  have h2 : ψ (y / 10) ≤ ψ (y / 7) := psi_mono (by linarith)
  linarith [(cheb_bounds hy).2]

theorem psi_le {y : ℝ} (hy : 0 ≤ y) : ψ y ≤ 6 / 5 * A * y + Real.log y ^ 2 + 50 := by
  have hA := A_bounds
  have main : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ 30 * 6 ^ k →
      ψ y ≤ 6 / 5 * A * y + Real.log y ^ 2 + 50 := by
    have base : ∀ y : ℝ, 0 ≤ y → y ≤ 30 → ψ y ≤ 6 / 5 * A * y + Real.log y ^ 2 + 50 := by
      intro y hy h30
      have hAy : 11 / 10 * y ≤ 6 / 5 * A * y :=
        mul_le_mul_of_nonneg_right (by linarith [hA.1]) hy
      rcases le_total y 1 with h1 | h1
      · rw [psi_eq_zero_of_le_one h1]; nlinarith [sq_nonneg (Real.log y)]
      have h := Chebyshev.psi_le h1
      have hy0 : 0 < y := by linarith
      have hs : √y ≤ 11 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have h4 : Real.log 4 ≤ 1.3863 := by
        rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
      have h5 : Real.log 4 * y ≤ 1.3863 * y := mul_le_mul_of_nonneg_right h4 hy
      have h6 : 2 * √y * Real.log y ≤ 11 * Real.log y :=
        mul_le_mul_of_nonneg_right (by linarith) hl
      nlinarith [sq_nonneg (Real.log y - 11 / 2)]
    intro k
    induction k with
    | zero => intro y hy h; exact base y hy (by simpa using h)
    | succ k ih =>
      intro y hy h
      rcases le_total y 30 with h30 | h30
      · exact base y hy h30
      have hy0 : 0 < y := by linarith
      have h6 := ih (y / 6) (by positivity) (by rw [pow_succ] at h; linarith)
      have hs := psi_sub_psi_le h30
      rw [Real.log_div hy0.ne' (by norm_num)] at h6
      have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have a1 : (179 : ℝ) / 100 ≤ Real.log 6 := by
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have a2 : Real.log 6 ≤ 180 / 100 := by
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
      have l30 : (340 : ℝ) / 100 ≤ Real.log y := by
        refine le_trans ?_ (Real.log_le_log (by norm_num) h30)
        linarith [log_30, Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
      have : 5 / 2 * Real.log y ≤ Real.log 6 * (2 * Real.log y - Real.log 6) := by
        have := mul_le_mul a1 (show 2 * Real.log y - 180 / 100 ≤ 2 * Real.log y - Real.log 6 by
          linarith) (by linarith) (by linarith)
        linarith
      nlinarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt y (show (1 : ℝ) < 6 by norm_num)
  have : (0 : ℝ) ≤ 6 ^ k := by positivity
  exact main k y hy (by linarith)

theorem psi_le' {y : ℝ} (hy : 210 ≤ y) :
    ψ y ≤ 1.0845 * y + 2 * Real.log y ^ 2 + 5 * Real.log y + 100 := by
  have hA := A_bounds
  have hy0 : 0 < y := by linarith
  have h := psi_le_cheb (y := y) hy0.le
  have h1 := (cheb_bounds (y := y) (by linarith)).2
  have h7 := psi_ge (y := y / 7) (by linarith)
  have h6 := psi_le (y := y / 6) (by positivity)
  have h10 := psi_le (y := y / 10) (by positivity)
  have mono : ∀ c : ℝ, 1 ≤ c → c ≤ y → Real.log (y / c) ^ 2 ≤ Real.log y ^ 2 ∧
      Real.log (y / c) ≤ Real.log y := by
    intro c hc hcy
    have h2 : Real.log (y / c) ≤ Real.log y :=
      Real.log_le_log (by positivity) (div_le_self hy0.le hc)
    have h3 : 0 ≤ Real.log (y / c) := Real.log_nonneg ((one_le_div (by linarith)).2 hcy)
    exact ⟨pow_le_pow_left₀ h3 h2 2, h2⟩
  have m6 := (mono 6 (by norm_num) (by linarith)).1
  have m7 := (mono 7 (by norm_num) (by linarith)).2
  have m10 := (mono 10 (by norm_num) (by linarith)).1
  have hAy : A * y ≤ 921293 / 1000000 * y := mul_le_mul_of_nonneg_right hA.2 hy0.le
  nlinarith

/-! ## Bounds for θ -/

/-- `log t ≤ c t` for all `t ≥ t₀`, if it holds at `t₀ ≥ e`. -/
theorem log_le_mul {t0 t c : ℝ} (h0 : 3 ≤ t0) (h : t0 ≤ t) (hc : Real.log t0 ≤ c * t0) :
    Real.log t ≤ c * t := by
  have e3 : Real.exp 1 ≤ t0 := by linarith [Real.exp_one_lt_three]
  have := Real.log_div_self_antitoneOn (Set.mem_Ici.2 e3) (Set.mem_Ici.2 (e3.trans h)) h
  have ht : 0 < t := by linarith
  have h1 : Real.log t0 / t0 ≤ c := (div_le_iff₀ (by linarith)).2 hc
  exact (div_le_iff₀ ht).1 (this.trans h1)

theorem theta_le {y : ℝ} (hy : 10000 ≤ y) : θ y ≤ 1.12 * y := by
  have hy0 : 0 < y := by linarith
  set t := √(√y) with ht
  have ht2 : t ^ 2 = √y := Real.sq_sqrt (Real.sqrt_nonneg y)
  have hs2 : √y ^ 2 = y := Real.sq_sqrt hy0.le
  have hs : 100 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
  have ht10 : 10 ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have lt : Real.log y = 4 * Real.log t := by
    rw [ht, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hy0.le]; ring
  have l10 : Real.log t ≤ 0.2303 * t := by
    refine log_le_mul (by norm_num) ht10 ?_
    rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have l0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have q : Real.log y ^ 2 ≤ 0.8487 * √y := by
    have := pow_le_pow_left₀ l0 l10 2
    rw [lt, ← ht2]; nlinarith
  have q1 : Real.log y ≤ 0.09212 * √y := by
    rw [lt, ← ht2]
    nlinarith [mul_le_mul_of_nonneg_left ht10 (show 0 ≤ t by linarith)]
  have q2 : 100 * √y ≤ y := by
    nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg y)]
  linarith [theta_le_psi y, psi_le' (y := y) (by linarith)]

theorem theta_ge {y : ℝ} (hy : 20000 ≤ y) : 0.9 * y ≤ θ y := by
  have hy0 : 0 < y := by linarith
  have hA := A_bounds
  set s := √y with hsdef
  have hs2 : s ^ 2 = y := Real.sq_sqrt hy0.le
  have hs : 141.42 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  set t := √s with ht
  have ht2 : t ^ 2 = s := Real.sq_sqrt (Real.sqrt_nonneg y)
  have ht0 : 11.89 ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have lt : Real.log y = 4 * Real.log t := by
    rw [ht, Real.log_sqrt (Real.sqrt_nonneg _)]
    rw [Real.log_sqrt hy0.le]; ring
  have l10 : Real.log t ≤ 0.2083 * t := by
    refine log_le_mul (by norm_num) ht0 ?_
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11.89 / 12 by norm_num)
    have h2 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h2] at h1
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have l0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have q : Real.log y ^ 2 ≤ 0.6943 * s := by
    have := pow_le_pow_left₀ l0 l10 2
    rw [lt, ← ht2]; nlinarith
  have q1 : Real.log y ≤ 0.0701 * s := by
    rw [lt, ← ht2]
    nlinarith [mul_le_mul_of_nonneg_left ht0 (show 0 ≤ t by linarith)]
  -- the roots
  have root : ∀ k : ℕ, k ≠ 0 → ∀ m : ℕ, (y ^ ((k : ℝ))⁻¹) ^ m = y ^ ((m : ℝ) / k) := by
    intro k _ m
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, inv_mul_eq_div]
  have r3 : y ^ (3 : ℝ)⁻¹ ≤ s / 5 := by
    set w := y ^ (6 : ℝ)⁻¹ with hw
    have w0 : 0 ≤ w := Real.rpow_nonneg hy0.le _
    have h3 : y ^ (3 : ℝ)⁻¹ = w ^ 2 := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have h2 : s = w ^ 3 := by
      rw [hsdef, Real.sqrt_eq_rpow, hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have w6 : w ^ 6 = y := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have w5 : 5 ≤ w := by
      refine le_of_pow_le_pow_left₀ (show (6 : ℕ) ≠ 0 by norm_num) w0 ?_
      rw [w6]; norm_num; linarith
    rw [h3, h2]
    nlinarith [mul_le_mul_of_nonneg_right w5 (sq_nonneg w)]
  have r5 : y ^ (5 : ℝ)⁻¹ ≤ s / 18 := by
    set w := y ^ (10 : ℝ)⁻¹ with hw
    have w0 : 0 ≤ w := Real.rpow_nonneg hy0.le _
    have h3 : y ^ (5 : ℝ)⁻¹ = w ^ 2 := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have h2 : s = w ^ 5 := by
      rw [hsdef, Real.sqrt_eq_rpow, hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have w10 : w ^ 10 = y := by
      rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    have w5 : 2.65 ≤ w := by
      refine le_of_pow_le_pow_left₀ (show (10 : ℕ) ≠ 0 by norm_num) w0 ?_
      rw [w10]; refine le_trans ?_ hy; norm_num
    have w3 : 18 ≤ w ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w5 3)
    rw [h3, h2]
    nlinarith [mul_le_mul_of_nonneg_right w3 (sq_nonneg w)]
  have p2 := psi_le (y := y ^ (2 : ℝ)⁻¹) (Real.rpow_nonneg hy0.le _)
  have p3 := psi_le (y := y ^ (3 : ℝ)⁻¹) (Real.rpow_nonneg hy0.le _)
  have p5 := psi_le (y := y ^ (5 : ℝ)⁻¹) (Real.rpow_nonneg hy0.le _)
  have e2 : y ^ (2 : ℝ)⁻¹ = s := by rw [hsdef, Real.sqrt_eq_rpow, one_div]
  rw [Real.log_rpow hy0] at p2 p3 p5
  rw [e2] at p2
  have B : 6 / 5 * A ≤ 1.10556 := by linarith [hA.2]
  have B0 : 0 ≤ 6 / 5 * A := by linarith [hA.1]
  have m2 : 6 / 5 * A * s ≤ 1.10556 * s := mul_le_mul_of_nonneg_right B (by linarith)
  have m3 : 6 / 5 * A * y ^ (3 : ℝ)⁻¹ ≤ 1.10556 * (s / 5) :=
    mul_le_mul B r3 (Real.rpow_nonneg hy0.le _) (by norm_num)
  have m5 : 6 / 5 * A * y ^ (5 : ℝ)⁻¹ ≤ 1.10556 * (s / 18) :=
    mul_le_mul B r5 (Real.rpow_nonneg hy0.le _) (by norm_num)
  have hAy : 92129 / 100000 * y ≤ A * y := mul_le_mul_of_nonneg_right hA.1 hy0.le
  have fin : 1.846 * s + 150 ≤ 0.02129 * y := by
    rw [← hs2]; nlinarith
  have hdiff := psi_sub_theta_le_psi_add_psi_add_psi y
  rw [e2] at hdiff
  linarith [psi_ge (y := y) (by linarith)]

/-- **(1)** -/
theorem theta_sub_half {x : ℝ} (hx : 20000 ≤ x) : 0.34 * x ≤ θ x - θ (x / 2) := by
  linarith [theta_ge hx, theta_le (y := x / 2) (by linarith)]

/-! ## Sums of `1/q` over primes in an interval -/

/-- Partial summation: `∑_{y<q≤z} log q / q ≥ a log (a z / (b y))`. -/
theorem sum_log_div_ge {a b y z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : 0 < y) (hyz : y ≤ z)
    (ht0 : b * y / a ≤ z) (hlow : ∀ t ∈ Set.Icc (b * y / a) z, a * t ≤ θ t)
    (hup : θ y ≤ b * y) :
    a * Real.log (a * z / (b * y)) ≤
      ∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, Real.log q / q := by
  set t0 := b * y / a with ht0def
  have hb : 0 < b := ha.trans_le hab
  have hz : 0 < z := hy.trans_le hyz
  have hyt : y ≤ t0 := by
    rw [ht0def, le_div_iff₀ ha, mul_comm]; exact mul_le_mul_of_nonneg_right hab hy.le
  have ht00 : 0 < t0 := hy.trans_le hyt
  set c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0 with hc
  set f : ℝ → ℝ := fun t => t⁻¹ with hf
  have hcS : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [theta_eq_sum_primesLE, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  have hpos : ∀ t ∈ Set.Icc y z, 0 < t := fun t ht => hy.trans_le ht.1
  have hd : ∀ t ∈ Set.Icc y z, HasDerivAt f (-(t ^ 2)⁻¹) t := fun t ht =>
    hasDerivAt_inv (hpos t ht).ne'
  have hdc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc y z) :=
    (((continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hpos t ht).ne')).neg
  have hfi : IntegrableOn (deriv f) (Set.Icc y z) :=
    hdc.integrableOn_Icc.congr_fun (fun t ht => ((hd t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c hy.le hyz
    (fun t ht => (hd t ht).differentiableAt) hfi
  have hlhs : (∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, Real.log q / q) =
      ∑ k ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, f k * c k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    simp only [hc, hf]
    split_ifs with hk
    · rw [div_eq_inv_mul]
    · simp
  set g : ℝ → ℝ := fun t => θ t * (t ^ 2)⁻¹ with hg
  have hint : (∫ t in Set.Ioc y z, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      -∫ t in y..z, g t := by
    rw [intervalIntegral.integral_of_le hyz, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht' := Set.Ioc_subset_Icc_self ht
    simp only [(hd t ht').deriv, hcS, hg]
    ring
  rw [hlhs, habel, hint, hcS, hcS]
  have inv2 : ∀ p q : ℝ, 0 < p → p ≤ q →
      ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc p q) := by
    intro p q hp hpq
    rw [Set.uIcc_of_le hpq]
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hp.trans_le ht.1).ne'
  have inv1 : ∀ p q : ℝ, 0 < p → p ≤ q →
      ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc p q) := by
    intro p q hp hpq
    rw [Set.uIcc_of_le hpq]
    exact continuousOn_id.inv₀ fun t ht => (hp.trans_le ht.1).ne'
  have gi : ∀ p q : ℝ, 0 < p → p ≤ q → IntervalIntegrable g volume p q := fun p q hp hpq =>
    theta_mono.intervalIntegrable.mul_continuousOn (inv2 p q hp hpq)
  have hsq : ∀ p q : ℝ, 0 < p → p ≤ q → ∫ t in p..q, (t ^ 2)⁻¹ = p⁻¹ - q⁻¹ := by
    intro p q hp hpq
    have hder : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun u : ℝ => -u⁻¹) (t ^ 2)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hpq] at ht
      have := (hasDerivAt_inv (hp.trans_le ht.1).ne').neg
      rwa [neg_neg] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (inv2 p q hp hpq).intervalIntegrable]
    ring
  have split := intervalIntegral.integral_add_adjacent_intervals (gi y t0 hy hyt)
    (gi t0 z ht00 ht0)
  -- first part
  have J1 : θ y * (y⁻¹ - t0⁻¹) ≤ ∫ t in y..t0, g t := by
    rw [← hsq y t0 hy hyt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hyt
      ((inv2 y t0 hy hyt).intervalIntegrable.const_mul _) (gi y t0 hy hyt) fun t ht => ?_
    exact mul_le_mul_of_nonneg_right (theta_mono ht.1) (by positivity)
  -- second part
  have J2 : a * Real.log (z / t0) + (θ y - b * y) * (t0⁻¹ - z⁻¹) ≤ ∫ t in t0..z, g t := by
    have i1 : IntervalIntegrable (fun t : ℝ => a * t⁻¹) volume t0 z :=
      (inv1 t0 z ht00 ht0).intervalIntegrable.const_mul _
    have i2 : IntervalIntegrable (fun t : ℝ => (θ y - b * y) * (t ^ 2)⁻¹) volume t0 z :=
      (inv2 t0 z ht00 ht0).intervalIntegrable.const_mul _
    have e : ∫ t in t0..z, (a * t⁻¹ + (θ y - b * y) * (t ^ 2)⁻¹) =
        a * Real.log (z / t0) + (θ y - b * y) * (t0⁻¹ - z⁻¹) := by
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hsq t0 z ht00 ht0, integral_inv_of_pos ht00 hz]
    rw [← e]
    refine intervalIntegral.integral_mono_on ht0 (i1.add i2) (gi t0 z ht00 ht0) fun t ht => ?_
    have htp : 0 < t := ht00.trans_le ht.1
    have h1 := hlow t ht
    have h2 : a * t⁻¹ + (θ y - b * y) * (t ^ 2)⁻¹ = (a * t + (θ y - b * y)) * (t ^ 2)⁻¹ := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hz1 := hlow z ⟨ht0, le_rfl⟩
  have eL : z / t0 = a * z / (b * y) := by rw [ht0def]; field_simp
  have et : b * y * t0⁻¹ = a := by rw [ht0def]; field_simp
  have ez : z⁻¹ * (a * z) = a := by field_simp
  have hz2 := mul_le_mul_of_nonneg_left hz1 (inv_nonneg.2 hz.le)
  rw [eL] at J2
  simp only [hf]
  rw [sub_neg_eq_add, ← split]
  have hz3 := mul_le_mul_of_nonneg_left hup (inv_nonneg.2 hz.le)
  linarith

/-- **(3), general form.** -/
theorem sum_inv_ge_of_theta {a b y z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : 1 < y) (hyz : y ≤ z)
    (hlow : ∀ t ∈ Set.Icc (b * y / a) z, a * t ≤ θ t) (hup : θ y ≤ b * y) :
    a * Real.log (a * z / (b * y)) / Real.log z ≤
      ∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, (1 : ℝ) / q := by
  have hy0 : 0 < y := by linarith
  have hz : 0 < z := hy0.trans_le hyz
  have hb : 0 < b := ha.trans_le hab
  have hlz : 0 < Real.log z := Real.log_pos (hy.trans_le hyz)
  rcases le_total (b * y / a) z with ht0 | ht0
  swap
  · have : Real.log (a * z / (b * y)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ((div_le_one (by positivity)).2 ?_)
      rw [le_div_iff₀ ha] at ht0
      linarith
    refine le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le this) hlz.le) (sum_nonneg fun _ _ => by positivity)
  rw [div_le_iff₀ hlz, sum_mul]
  refine (sum_log_div_ge ha hab hy0 hyz ht0 hlow hup).trans (sum_le_sum fun q hq => ?_)
  rw [mem_filter, mem_Ioc] at hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.2.pos
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hq0 ((Nat.le_floor_iff hz.le).1 hq.1.2)) hq0.le

/-- **(3), windows** `(n/v, n/u]`. -/
theorem sum_inv_primes_window {n : ℕ} {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    (hn : 16100 ≤ (n : ℝ) / v) :
    0.9 * Real.log (0.9 * v / (1.12 * u)) / Real.log n ≤
      ∑ q ∈ Ioc ⌊(n : ℝ) / v⌋₊ ⌊(n : ℝ) / u⌋₊ with q.Prime, (1 : ℝ) / q := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hyz : (n : ℝ) / v ≤ n / u := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hu0 huv
  have hzn : (n : ℝ) / u ≤ n := div_le_self (Nat.cast_nonneg n) hu
  have hy1 : 1 < (n : ℝ) / v := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h := sum_inv_ge_of_theta (a := 0.9) (b := 1.12) (y := n / v) (z := n / u) (by norm_num)
    (by norm_num) hy1 hyz
    (fun t ht => theta_ge (by
      have h1 := ht.1
      rw [div_le_iff₀ (by norm_num)] at h1
      linarith))
    (theta_le (by linarith))
  have e : 0.9 * ((n : ℝ) / u) / (1.12 * (n / v)) = 0.9 * v / (1.12 * u) := by
    field_simp
  rw [e] at h
  rcases le_total (Real.log (0.9 * v / (1.12 * u))) 0 with hneg | hpos
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) (Real.log_natCast_nonneg n))
      (sum_nonneg fun _ _ => by positivity)
  refine le_trans ?_ h
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hpos)
    (Real.log_pos (hy1.trans_le hyz)) (Real.log_le_log (by positivity) hzn)

/-- **(3), the half interval**: `c₂ = 0.42`. -/
theorem sum_inv_primes_half {n : ℕ} (hn : 32200 ≤ n) :
    0.42 / Real.log n ≤ ∑ q ∈ Ioc (n / 2) n with q.Prime, (1 : ℝ) / q := by
  have hn' : (32200 : ℝ) ≤ n := by exact_mod_cast hn
  have h := sum_inv_primes_window (n := n) (u := 1) (v := 2) le_rfl (by norm_num) (by linarith)
  rw [div_one, Nat.floor_natCast, Nat.floor_div_ofNat, Nat.floor_natCast] at h
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg n)) h
  have h1 : Real.log (8 / 5) ≤ Real.log (0.9 * 2 / (1.12 * 1)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log (8 / 5) = 3 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

end ThetaBounds

/-- the prime-sum window (text of the premise `hw` of `t4b_claim_range`) -/
theorem sum_inv_primes_window : ∀ (n : ℕ) (u v : ℝ), 1 ≤ u → u ≤ v → 16100 ≤ (n : ℝ) / v →
    0.9 * Real.log (0.9 * v / (1.12 * u)) / Real.log n ≤
      ∑ q ∈ Finset.Ioc ⌊(n : ℝ) / v⌋₊ ⌊(n : ℝ) / u⌋₊ with q.Prime, (1 : ℝ) / q :=
  fun _ _ _ hu huv hn => ThetaBounds.sum_inv_primes_window hu huv hn
