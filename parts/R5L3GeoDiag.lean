import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import TauCeti.NumberTheory.Mertens
import parts.R5Mertens
import parts.R5Buchstab

/-!
# R5L3GeoDiag (task t97, package P9)   module `parts.r5p9.R5L3GeoDiag`
namespace DiagP: `WayTwoRho.hrho_lo/hi` (gamma bounds), `DiagP.LibBridge.hrho_lo/hi`, L3DiagNew, L3GeoDiagNew, `geo_diag_holds : GeoDiag`
(parts/l3geo/L3GeoDiag.lean; L3Final l.4349-6398 without the copies of LocalAF, MertensS, MertensPowers, WayTwoMertensBridge, `LibBridge.e2/mertens`
which are the root namespaces of R5Mertens).
-/

namespace DiagP

/-!
# L3Diag (task t54): diagonal cells (i,i), rows i >= 41 (t >= 20)

Standalone: text of parts/libbridge/RhoProved.lean (library Mertens lower bound `LibBridge.hrho_lo`, `LocalAF.window_bound`), then the new section `L3DiagNew` at the end.
PROVED (exit=0, no gap, dependencies propext/Classical.choice/Quot.sound):
* `l3diag_arith (i) (41 <= i) : sum_{p in (N_{i-1}, N_i], prime} 1/p <= log 4 * s42rho (l3N i)`  -- the `hS`,`hSb` hypotheses of `l3w_diag` (L3Wire.lean) at row i, with S = log 4 * rho_{N_i}
  (`l3diag_arith_S` gives the existential form).  Then `l3w_diag i hi S hS hSb M y ...` yields `Dg M (exp y) <= 0` for the diagonal cell, exactly as for rows 7..40.
* `diag_block (t h) (20 <= t) (0 <= h <= 2/3) : sum_{e^t < p <= e^(t+h)} 1/p <= log 4 * s42rho floor(e^(t+h))`  (any real level; `l3diag_nodes a b`: 20 <= a <= b, b-a <= 2/3).
  Constants: block sum <= (h + 97/1400 + 26/21900)/t <= .74/t  (library E2Bound window, `diag_block_gen`), against log 4 rho_{t+h} >= .77616/(t+h) (hrho_lo); margin: needs (.74)(t+h) <= .77616 t,
  true for t >= 12.6 at h = 2/3, so t >= 20 has slack.
* `diag_block_kappa`: any h >= 0: S <= kappa * log 4 * rho, kappa = (h + 97/1400 + 26/21900)(t+h)/(.77616 t).
EXACT DEFICIT for geometric grids t_i = 20 q^(i-40): the gap h = (q-1) t_{i-1} grows, and kappa <= 1 forces h <= ~.7 for every t (main term (h+.0693)(1+h/t) <= .776); so with q=1.02 the diagonal
bound `Dg <= 0` is proved only while t_{i-1} <= 33 (h <= 2/3).  Beyond it the diagonal cell is NOT <= 0 by this method (and is genuinely false in the cell: block (x/4, x] primes sum ~ log 4/t > b rho ~ .78/t),
so a geometric grid needs a positive diagonal bound U(i,i) = kappa - 1 from `diag_block_kappa`, or a node sequence with gap <= 2/3 (arithmetic grid: gap 1/2, fine for ALL i >= 41).
-/

/-!
# RhoProved (t3): `hrho_lo`, `hrho_hi` of parts/WayTwoRho.lean (= WayTwoWindowPrime premises) with no hypotheses

Text of that file with (1) the stand-in copies of the library definitions removed (zetaEntireCompletion etc.;
`vonMangoldtLogConst` is now the library's), (2) the local namespace PaperLib.ArithmeticFunction renamed LocalAF (no clash
with the imported library), (3) E2Bound / MertensLimit supplied by `LibBridge.e2`, `LibBridge.mertens` (text of
parts/LibFacts.lean).  Result: `LibBridge.hrho_lo`, `LibBridge.hrho_hi`, dependencies only propext, Classical.choice, Quot.sound.
-/

/-! ## Part 5 of the file (new): a numeric lower bound for γ, `hrho_lo`, `hrho_hi` -/

section Rho

open Filter Topology

namespace WayTwoRho

/-- Trapezoid bound `log (1 + 1/N) ≤ (1/N + 1/(N+1))/2`: compare the series of
`Real.hasSum_log_one_add_inv` with the geometric series `2 x / (1 - x²)`, `x = 1/(2N+1)`. -/
lemma log_le_trap (a : ℝ) (ha : 0 < a) :
    Real.log (1 + a⁻¹) ≤ (1 / a + 1 / (a + 1)) / 2 := by
  have hser := Real.hasSum_log_one_add_inv ha
  set x : ℝ := 1 / (2 * a + 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one (by positivity)]; linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hgeo : HasSum (fun k : ℕ => (2 : ℝ) * x * (x ^ 2) ^ k) (2 * x * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hx2).mul_left (2 * x)
  have hle : ∀ k : ℕ, (2 : ℝ) * (1 / (2 * k + 1)) * x ^ (2 * k + 1) ≤ 2 * x * (x ^ 2) ^ k := by
    intro k
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    have h2 : 0 < x ^ (2 * k + 1) := by positivity
    have e : x ^ (2 * k + 1) = x * (x ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
    rw [e]
    have h3 : 0 < x * (x ^ 2) ^ k := by rw [← e]; exact h2
    nlinarith
  have := hasSum_le hle hser hgeo
  refine this.trans (le_of_eq ?_)
  have h1x : 1 - x ^ 2 ≠ 0 := by linarith
  have hna : 2 * a + 1 ≠ 0 := by positivity
  have e1 : 1 - x ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    rw [hx]; field_simp; ring
  rw [e1, hx]
  have hn1 : a + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `γ ≥ H_n - log n - 1/(2n)` for `n ≥ 1`. -/
lemma gamma_ge_harmonic (n : ℕ) (hn : 1 ≤ n) :
    ((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) ≤ Real.eulerMascheroniConstant := by
  have key : ∀ N : ℕ, n ≤ N → ((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) +
      1 / (2 * (N : ℝ)) ≤ ((harmonic N : ℚ) : ℝ) - Real.log N := by
    intro N hnN
    induction N, hnN using Nat.le_induction with
    | base => linarith
    | succ N hnN ih =>
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
      have hNp : (0 : ℝ) < N := by linarith
      have hge := log_le_trap (N : ℝ) hNp
      have hlogN : Real.log ((N : ℝ) + 1) = Real.log N + Real.log (1 + (N : ℝ)⁻¹) := by
        rw [← Real.log_mul hNp.ne' (by positivity)]
        congr 1
        field_simp
      have hharm : (((harmonic (N + 1) : ℚ)) : ℝ) = ((harmonic N : ℚ) : ℝ) + 1 / ((N : ℝ) + 1) := by
        rw [harmonic_succ]; push_cast; ring
      have hnum : (1 / (N : ℝ) + 1 / ((N : ℝ) + 1)) / 2 - 1 / ((N : ℝ) + 1)
          = 1 / (2 * (N : ℝ)) - 1 / (2 * ((N : ℝ) + 1)) := by
        field_simp
        ring
      rw [hharm]
      push_cast
      linarith
  have hlim := Real.tendsto_harmonic_sub_log
  have hK : Tendsto (fun N : ℕ => (((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * (n : ℝ)))
      + 1 / 2 * (1 / (N : ℝ))) atTop
      (𝓝 ((((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * (n : ℝ))) + 1 / 2 * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2)).const_add _
  rw [mul_zero, add_zero] at hK
  refine le_of_tendsto_of_tendsto hK hlim ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  have := key N hN
  have e : 1 / (2 * (N : ℝ)) = 1 / 2 * (1 / (N : ℝ)) := by field_simp
  rw [e] at this
  exact this

/-- Numeric lower bound for `γ` (true value `0.5772157`; the bound gives `.577134`). -/
theorem gamma_ge : (5771 / 10000 : ℝ) ≤ Real.eulerMascheroniConstant := by
  have h := gamma_ge_harmonic 32 (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have h32 : Real.log ((32 : ℕ) : ℝ) = 5 * Real.log 2 := by
    rw [show (((32 : ℕ)) : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hHq : (40584 / 10000 : ℚ) ≤ harmonic 32 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH : (40584 / 10000 : ℝ) ≤ ((harmonic 32 : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hHq
    push_cast at this
    exact this
  rw [h32] at h
  norm_num at h
  linarith

/-- `hrho_lo`: the text of `hbr` of `parts/WayTwoClose.lean` (`t0 = 20`, `c = .77616`),
equally the premise `hrho_lo` of `wp_window_upper*` of `parts/WayTwoWindowPrime.lean`. -/
theorem hrho_lo (h2 : LocalAF.E2Bound) (hl : MertensPowers.MertensLimit) :
    ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t :=
  WayTwoMertensBridge.hbr_of_mertens h2 hl

lemma exp_ge_num : (17774 / 10000 : ℝ) ≤ Real.exp (57519 / 100000) := by
  have h := Real.sum_le_exp_of_nonneg (x := (57519 / 100000 : ℝ)) (by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `hrho_hi`: `b ρ_t ≤ c'/t` for `t ≥ 20`, `c' = .78` (the premise `hrho_hi` of `wp_window_lower*`). -/
theorem hrho_hi (h2 : LocalAF.E2Bound) (hl : MertensPowers.MertensLimit) :
    ∀ t : ℝ, (20 : ℝ) ≤ t → Real.log 4 * w2rho t ≤ (78 / 100 : ℝ) / t := by
  intro t ht
  have ht0 : 0 < t := by linarith
  have hy20 : Real.exp 20 ≤ Real.exp t := Real.exp_le_exp.2 ht
  have hy8 : (480000000 : ℝ) ≤ Real.exp t := WayTwoMertensBridge.exp_twenty_ge.trans hy20
  have hy : (100000 : ℝ) ≤ Real.exp t := by linarith
  have hs : (21900 : ℝ) ≤ Real.sqrt (Real.exp t) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hsp : (0 : ℝ) < Real.sqrt (Real.exp t) := by linarith
  have hmp := WayTwoMertensBridge.mertens_product h2 hl hy
  rw [Real.log_exp] at hmp
  set y := Real.exp t with hydef
  have hV : 0 < MertensPowers.V y := by
    unfold MertensPowers.V
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hy0 : 0 < y := by linarith
  have e1 : (97 / 2800 + 13 / Real.sqrt y) / t ≤ (97 / 2800 + 13 / 21900) / 20 := by
    have : 13 / Real.sqrt y ≤ (13 : ℝ) / 21900 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    calc (97 / 2800 + 13 / Real.sqrt y) / t ≤ (97 / 2800 + 13 / 21900) / t := by
          gcongr
      _ ≤ (97 / 2800 + 13 / 21900) / 20 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) ht
  have hM : 3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3) ≤ 44 / 100000 := by
    have h1 : (22 / 100 : ℝ) / Real.sqrt y ≤ 22 / 100 / 21900 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    have h3 : 1 / (8 * y ^ 3) ≤ 1 / (8 * 10 ^ 3) := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (10 : ℝ) ≤ y := by linarith
      have := pow_le_pow_left₀ (by norm_num) this 3
      linarith
    norm_num at h1 h3 ⊢
    linarith
  have e2 : 2 * (3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3)) / t ^ 2
      ≤ 2 * (44 / 100000) / 400 := by
    have ht2 : (400 : ℝ) ≤ t ^ 2 := by nlinarith
    calc 2 * (3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3)) / t ^ 2
        ≤ 2 * (44 / 100000) / t ^ 2 := by gcongr
      _ ≤ 2 * (44 / 100000) / 400 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht2
  have e3 : 3 / Real.sqrt y ≤ (3 : ℝ) / 21900 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have hB : |Real.log (MertensPowers.V y * t * Real.exp Real.eulerMascheroniConstant)|
      ≤ 191 / 100000 := by
    refine hmp.trans ?_
    norm_num at e1 e2 e3 ⊢
    linarith
  have hlog : Real.log (MertensPowers.V y * t * Real.exp Real.eulerMascheroniConstant)
      = Real.log (MertensPowers.V y * t) + Real.eulerMascheroniConstant := by
    rw [Real.log_mul (mul_pos hV ht0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hg := gamma_ge
  have hup : Real.log (MertensPowers.V y * t) ≤ -(57519 / 100000 : ℝ) := by
    have := (abs_le.1 hB).2
    rw [hlog] at this
    linarith
  have hVt : MertensPowers.V y * t ≤ Real.exp (-(57519 / 100000 : ℝ)) := by
    have := Real.exp_le_exp.2 hup
    rwa [Real.exp_log (mul_pos hV ht0)] at this
  have hexp : Real.exp (-(57519 / 100000 : ℝ)) ≤ 10000 / 17774 := by
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (57519 / 100000 : ℝ)
    rw [← one_div, div_le_div_iff₀ hpos (by norm_num)]
    have := exp_ge_num
    linarith
  have hlog4 : Real.log 4 ≤ (13862944 / 10000000 : ℝ) := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at this ⊢
    linarith
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ ht0, WayTwoMertensBridge.w2rho_eq_V]
  have h1 : MertensPowers.V y * t ≤ 10000 / 17774 := hVt.trans hexp
  have h2' : Real.log 4 * (MertensPowers.V y * t) ≤ (13862944 / 10000000 : ℝ) * (10000 / 17774) :=
    mul_le_mul hlog4 h1 (by positivity) (by norm_num)
  have : (13862944 / 10000000 : ℝ) * (10000 / 17774) ≤ (78 / 100 : ℝ) := by norm_num
  nlinarith

end WayTwoRho

end Rho
section Proved
namespace LibBridge

/-- `hrho_lo`, no hypotheses. -/
theorem hrho_lo : ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t :=
  WayTwoRho.hrho_lo _root_.LibBridge.e2 _root_.LibBridge.mertens

/-- `hrho_hi`, no hypotheses. -/
theorem hrho_hi : ∀ t : ℝ, (20 : ℝ) ≤ t → Real.log 4 * w2rho t ≤ (78 / 100 : ℝ) / t :=
  WayTwoRho.hrho_hi _root_.LibBridge.e2 _root_.LibBridge.mertens

end LibBridge
end Proved


/-! ## NEW in t54: the diagonal cells (i,i), rows i ≥ 41 -/

section L3DiagNew
open Finset

/-- text of `s42rho` of L3Wire.lean / L3RowsTail.lean. -/
noncomputable def s42rho (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- text of `l3N` of L3Wire.lean / L3RowsTail.lean. -/
noncomputable def l3N (i : ℕ) : ℕ := ⌊Real.exp ((i : ℝ) / 2)⌋₊

theorem w2rho_eq_s42rho (t : ℝ) : w2rho t = s42rho ⌊Real.exp t⌋₊ := rfl

/-- `∑_{x<p≤y} 1/p ≤ (∑_{x<n≤y} Λ n / n) / log x`, `1 < x` (text of L3RowsTail.lean). -/
theorem prime_sum_le_window {x y : ℝ} (hx : 1 < x) :
    ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, (1 : ℝ) / p ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_Ioc.1 hn
  have hxn : x < n := by
    have := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
    linarith
  split_ifs with hp
  · have hn0 : (0 : ℝ) < n := by linarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlog : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) hxn.le
    rw [div_div, div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  · exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)) hlx.le

/-- block bound at ANY real level `t ≥ 20` and ANY width `h ≥ 0` (library `E2Bound` via `window_bound`):
`∑_{e^t < p ≤ e^{t+h}} 1/p ≤ (h + 97/1400 + 26/√(e^t)) / t`. -/
theorem diag_block_gen (t h : ℝ) (ht : 20 ≤ t) (h0 : 0 ≤ h) :
    ∑ p ∈ Ioc ⌊Real.exp t⌋₊ ⌊Real.exp (t + h)⌋₊ with p.Prime, (1 : ℝ) / p ≤
      (h + 97 / 1400 + 26 / Real.sqrt (Real.exp t)) / t := by
  have hxe : (100000 : ℝ) ≤ Real.exp t :=
    (WayTwoMertensBridge.exp_twenty_ge.trans (Real.exp_le_exp.2 ht)).trans' (by norm_num)
  have hxy : Real.exp t ≤ Real.exp (t + h) := Real.exp_le_exp.2 (by linarith)
  have hw := LocalAF.window_bound LibBridge.e2 hxe hxy
  have hlogr : Real.log (Real.exp (t + h) / Real.exp t) = h := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]; ring
  rw [hlogr] at hw
  have hwin : ∑ n ∈ Ioc ⌊Real.exp t⌋₊ ⌊Real.exp (t + h)⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ h + 97 / 1400 + 26 / Real.sqrt (Real.exp t) := by
    have := (abs_le.1 hw).2
    linarith
  have hx1 : 1 < Real.exp t := by linarith
  have hmain := prime_sum_le_window (y := Real.exp (t + h)) hx1
  have hlx : Real.log (Real.exp t) = t := Real.log_exp t
  rw [hlx] at hmain
  exact hmain.trans (div_le_div_of_nonneg_right hwin (by linarith))

/-- **DIAGONAL BLOCK BOUND, any real level.**  For `t ≥ 20` and `0 ≤ h ≤ 2/3`:
`∑_{e^t < p ≤ e^{t+h}} 1/p ≤ log 4 · ρ_{⌊e^{t+h}⌋}`  (`ρ_n = s42rho n`). -/
theorem diag_block (t h : ℝ) (ht : 20 ≤ t) (h0 : 0 ≤ h) (h1 : h ≤ 2 / 3) :
    ∑ p ∈ Ioc ⌊Real.exp t⌋₊ ⌊Real.exp (t + h)⌋₊ with p.Prime, (1 : ℝ) / p ≤
      Real.log 4 * s42rho ⌊Real.exp (t + h)⌋₊ := by
  have hg := diag_block_gen t h ht h0
  have hrho := LibBridge.hrho_lo (t + h) (by linarith)
  rw [w2rho_eq_s42rho] at hrho
  have hy8 : (480000000 : ℝ) ≤ Real.exp t :=
    WayTwoMertensBridge.exp_twenty_ge.trans (Real.exp_le_exp.2 ht)
  have hs : (21900 : ℝ) ≤ Real.sqrt (Real.exp t) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have h26 : 26 / Real.sqrt (Real.exp t) ≤ (26 : ℝ) / 21900 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have ht0 : 0 < t := by linarith
  have hth : 0 < t + h := by linarith
  have hnum : h + 97 / 1400 + 26 / Real.sqrt (Real.exp t) ≤ 74 / 100 := by
    norm_num at h26 ⊢; linarith
  refine hg.trans ?_
  refine le_trans ?_ hrho
  rw [div_le_div_iff₀ ht0 hth]
  nlinarith

/-- **ARITHMETIC GRID** (`t_i = i/2`, `N_i = l3N i`): the block sum of row `i ≥ 41` is `≤ log 4 · ρ_{N_i}`.
This is the `hS`/`hSb` input of `l3w_diag` of L3Wire.lean (with `S = log 4 * s42rho (l3N i)` itself). -/
theorem l3diag_arith (i : ℕ) (hi : 41 ≤ i) :
    ∑ p ∈ (Finset.Ioc (l3N (i - 1)) (l3N i)).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log 4 * s42rho (l3N i) := by
  have hi' : (41 : ℝ) ≤ i := by exact_mod_cast hi
  have hc : (((i - 1 : ℕ) : ℝ)) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h := diag_block (((i - 1 : ℕ) : ℝ) / 2) (1 / 2) (by rw [hc]; linarith) (by norm_num) (by norm_num)
  have e : ((i - 1 : ℕ) : ℝ) / 2 + 1 / 2 = (i : ℝ) / 2 := by rw [hc]; ring
  rw [e] at h
  exact h

/-- the same, in the exact shape of the hypotheses of `l3w_diag` (`S`, `hS`, `hSb`) with `S = log 4 * ρ_{N_i}`. -/
theorem l3diag_arith_S (i : ℕ) (hi : 41 ≤ i) :
    ∃ S : ℝ, ∑ p ∈ (Finset.Ioc (l3N (i - 1)) (l3N i)).filter Nat.Prime, (1 : ℝ) / p ≤ S ∧
      S ≤ Real.log 4 * s42rho (l3N i) :=
  ⟨_, l3diag_arith i hi, le_rfl⟩

/-- **GEOMETRIC GRID** `t_i = t_0 q^i` (or any increasing real node sequence, `N_i = ⌊e^{t_i}⌋`):
if `t_{i-1} ≥ 20` and `t_i - t_{i-1} ≤ 2/3`, the block sum is `≤ log 4 · ρ_{N_i}`. -/
theorem l3diag_nodes (a b : ℝ) (ha : 20 ≤ a) (hab : a ≤ b) (hb : b - a ≤ 2 / 3) :
    ∑ p ∈ Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊ with p.Prime, (1 : ℝ) / p ≤
      Real.log 4 * s42rho ⌊Real.exp b⌋₊ := by
  have h := diag_block a (b - a) ha (by linarith) hb
  rwa [add_sub_cancel] at h

/-- **EXACT DEFICIT for wide blocks** (e.g. geometric grid at large `t`, where `h = (q-1) t` grows):
`S ≤ κ · log 4 · ρ_{⌊e^{t+h}⌋}` with `κ = (h + 97/1400 + 26/22000)(t + h)/(.77616 t)`; `κ ≤ 1` iff roughly `h ≤ .66` at `t = 20`,
and `κ > 1` for all `t` once `h > .7` (the main term `(h + .0693)/t` against `.776/(t+h)`: `(h+.0693)(1+h/t) ≤ .776`
forces `h < .7` for every `t`).  So the diagonal bound `D ≤ 0` holds iff the node gap is `≤ 2/3` (our proof), and fails
for the geometric grid `q = 1.02` once `t_{i-1} > 33` (`(q-1) t = .67`). -/
theorem diag_block_kappa (t h : ℝ) (ht : 20 ≤ t) (h0 : 0 ≤ h) :
    ∑ p ∈ Ioc ⌊Real.exp t⌋₊ ⌊Real.exp (t + h)⌋₊ with p.Prime, (1 : ℝ) / p ≤
      ((h + 97 / 1400 + 26 / 21900) * (t + h) / ((77616 / 100000) * t)) *
        (Real.log 4 * s42rho ⌊Real.exp (t + h)⌋₊) := by
  have hg := diag_block_gen t h ht h0
  have hrho := LibBridge.hrho_lo (t + h) (by linarith)
  rw [w2rho_eq_s42rho] at hrho
  have hy8 : (480000000 : ℝ) ≤ Real.exp t :=
    WayTwoMertensBridge.exp_twenty_ge.trans (Real.exp_le_exp.2 ht)
  have hs : (21900 : ℝ) ≤ Real.sqrt (Real.exp t) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have h26 : 26 / Real.sqrt (Real.exp t) ≤ (26 : ℝ) / 21900 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have ht0 : 0 < t := by linarith
  have hth : 0 < t + h := by linarith
  have hA : 0 ≤ h + 97 / 1400 + 26 / 21900 := by positivity
  have h1 : (h + 97 / 1400 + 26 / Real.sqrt (Real.exp t)) / t ≤ (h + 97 / 1400 + 26 / 21900) / t :=
    div_le_div_of_nonneg_right (by linarith) ht0.le
  refine h1.trans ?_ |> fun h2 => (hg.trans h2)
  have hr0 : 0 ≤ Real.log 4 * s42rho ⌊Real.exp (t + h)⌋₊ :=
    mul_nonneg (Real.log_pos (by norm_num)).le (by unfold s42rho; exact (Finset.prod_pos (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith)).le)
  have : (h + 97 / 1400 + 26 / 21900) / t ≤
      ((h + 97 / 1400 + 26 / 21900) * (t + h) / ((77616 / 100000) * t)) * ((77616 / 100000) / (t + h)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ ht0 (by positivity)]
    nlinarith [mul_pos ht0 hth]
  refine this.trans ?_
  exact mul_le_mul_of_nonneg_left hrho (by positivity)

end L3DiagNew



/-!
# L3GeoDiag (task t55): discharges the named premise `GeoDiag` of parts/l3geo/L3Geo.lean
The text above is parts/l3diag/L3Diag.lean (t54, verbatim).  The last section `L3GeoDiagNew` copies the definitions `rough`, `H`, `Dg`, `gq`, `gτ`, `gN` and the lemmas `s42rho_pos`,
`s42rho_anti`, `l3_H_zero` of L3Geo.lean (verbatim) and proves `geo_diag_holds : GeoDiag` (statement verbatim from L3Geo.lean): on a diagonal cell `y ≤ t_i`, `M ∈ [N_{i-1}, N_i]`, `i ≥ 41`:
`Dg M (e^y) ≤ 3/2`.  Proof: a rough `m ≤ e^y` with `e^y < 4m` is a prime `p > e^{t_{i-1}} ≥ e^20` (a composite one is `≥ (N_{i-1}+1)^2 > e^{t_i}`, `q ≤ 2`) with `p > e^{y - log 4}`, so
`H ≤ ∑_{e^{t0} < p ≤ e^y} 1/p`, `t0 = max 20 (y - log 4)`, block width `h = y - t0 ≤ log 4`; `diag_block_kappa` gives `≤ κ log 4 ρ_{⌊e^y⌋}`, `κ = (h + 97/1400 + 26/21900) y/(.77616 t0) ≤ 2.01 ≤ 5/2`, and `ρ_{⌊e^y⌋} ≤ ρ_{⌊M⌋}`.
-/

section L3GeoDiagNew
open Finset
noncomputable section
open Classical


def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

def H (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

theorem s42rho_succ (n : ℕ) :
    s42rho (n + 1) = if (n + 1).Prime then s42rho n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) else s42rho n := by
  unfold s42rho
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  by_cases h : (n + 1).Prime
  · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]
    ring
  · rw [if_neg h, if_neg h]


theorem s42rho_pos (n : ℕ) : 0 < s42rho n := by
  unfold s42rho
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [sub_pos, div_lt_one hp0]
  linarith

/-- `D` at a real level `T` (cutoff `⌊T⌋`) and real height `x`: `D_T(x) = H_T(x)/(b ρ_T) - 1`, `b = log 4`.
For `T = e^t`, `x = e^z` this is `w2D z t` (see `s42_Dg_eq_w2D`). -/
def Dg (T x : ℝ) : ℝ := H T x / (Real.log 4 * s42rho ⌊T⌋₊) - 1


theorem s42rho_anti (k N : ℕ) (h : k ≤ N) : s42rho N ≤ s42rho k := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih =>
    rw [s42rho_succ]
    split_ifs with hp
    · have h0 := s42rho_pos N
      have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h1 : 0 < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    · exact ih

/-- `H_T(x) = 0` (so `D_T(x) = -1`) when `x < ⌊T⌋ + 1`: a rough `m ≥ 2` has a prime factor `> T`. -/
theorem l3_H_zero (T x : ℝ) (hT : 0 ≤ T) (hx : x < (⌊T⌋₊ : ℝ) + 1) : H T x = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro m hm
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm2, hmx⟩, _, hr⟩ := hm
  have hq : (m.minFac).Prime := Nat.minFac_prime (by omega)
  have h1 := hr _ hq (Nat.minFac_dvd m)
  have h2 : ⌊T⌋₊ < m.minFac := (Nat.floor_lt hT).2 h1
  have h3 : m.minFac ≤ m := Nat.minFac_le (by omega)
  have hx1 : 1 ≤ x := (Nat.floor_pos).1 (by omega)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h4 : (m.minFac : ℝ) ≤ x := by
    have : (m.minFac : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h3.trans hmx
    linarith
  have h5 : (m.minFac : ℝ) < (⌊T⌋₊ : ℝ) + 1 := lt_of_le_of_lt h4 hx
  have h6 : m.minFac < ⌊T⌋₊ + 1 := by exact_mod_cast h5
  omega


/-- the ratio of the geometric grid: `q = 51/50`. -/
def gq : ℝ := 51 / 50

/-- the level nodes `t_i = 20 q^(i-40)` (`t_40 = 20`; for `i ≤ 40` the value is `20`, only `i ≥ 40` is used). -/
def gτ (i : ℕ) : ℝ := 20 * gq ^ (i - 40)

/-- the integer levels `N_i = ⌊e^{t_i}⌋`. -/
def gN (i : ℕ) : ℕ := ⌊Real.exp (gτ i)⌋₊

lemma gq_gt_one : 1 < gq := by unfold gq; norm_num
lemma gq_pos : 0 < gq := by unfold gq; norm_num

lemma gτ_pos (i : ℕ) : 0 < gτ i := by unfold gτ; have := gq_pos; positivity

lemma gτ_ge (i : ℕ) : 20 ≤ gτ i := by
  unfold gτ
  have := one_le_pow₀ (n := i - 40) gq_gt_one.le
  linarith

lemma gτ_succ (i : ℕ) (hi : 40 ≤ i) : gτ (i + 1) = gq * gτ i := by
  unfold gτ
  rw [show i + 1 - 40 = (i - 40) + 1 by omega, pow_succ]; ring

lemma gτ_pred (i : ℕ) (hi : 41 ≤ i) : gτ i = gq * gτ (i - 1) := by
  have := gτ_succ (i - 1) (by omega)
  rwa [show i - 1 + 1 = i by omega] at this

lemma gτ_mono {a b : ℕ} (h : a ≤ b) : gτ a ≤ gτ b := by
  unfold gτ
  have := pow_le_pow_right₀ gq_gt_one.le (show a - 40 ≤ b - 40 by omega)
  linarith

lemma gN_mono {a b : ℕ} (h : a ≤ b) : gN a ≤ gN b := by
  unfold gN
  exact Nat.floor_mono (Real.exp_le_exp.2 (gτ_mono h))

/-- the cell invariant of row `i`, cell `n`: for every level `M ∈ [N_{i-1}, N_i]` and height `y` with
`y / t_i ∈ (q^(n-1), q^n]`, `Lt i n ≤ D_M(e^y) ≤ Ut i n`.  Cell `0` is the diagonal `(t_{i-1}, t_i]`. -/

lemma g_log4' : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; have := Real.log_two_lt_d9; linarith

/-- NAMED PREMISE of L3Geo.lean (statement verbatim), here PROVED as `geo_diag_holds`. -/
def GeoDiag : Prop := ∀ i : ℕ, 41 ≤ i → ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) →
  gτ i / gq < y → y ≤ gτ i → Dg M (Real.exp y) ≤ 3 / 2

lemma kappa_le (t0 h : ℝ) (ht : 20 ≤ t0) (h0 : 0 ≤ h) (h1 : h ≤ 1.3863) :
    (h + 97 / 1400 + 26 / 21900) * (t0 + h) / ((77616 / 100000) * t0) ≤ 5 / 2 := by
  have ht0 : 0 < t0 := by linarith
  rw [div_le_iff₀ (by positivity)]
  norm_num at h1 ⊢
  nlinarith

theorem geo_diag_holds : GeoDiag := by
  intro i hi M y hM1 hM2 _ hy2
  have hgq := gq_pos
  have hτ1 : 20 ≤ gτ (i - 1) := gτ_ge _
  have hτi : gτ i = gq * gτ (i - 1) := gτ_pred i hi
  have hgq2 : gq ≤ 2 := by unfold gq; norm_num
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM1
  have hlog4 := g_log4'
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  by_cases hz : Real.exp y < (⌊M⌋₊ : ℝ) + 1
  · unfold Dg
    rw [l3_H_zero M _ hM0 hz]
    norm_num
  push Not at hz
  have hfl : ⌊M⌋₊ ≤ ⌊Real.exp y⌋₊ := Nat.le_floor (by linarith [Nat.floor_le hM0])
  set t0 : ℝ := max 20 (y - Real.log 4) with ht0def
  have ht0 : 20 ≤ t0 := le_max_left _ _
  have ht0y : y - Real.log 4 ≤ t0 := le_max_right _ _
  have hh0 : 0 ≤ y - t0 := by
    have : 20 ≤ y := by
      have h20 := gτ_ge i
      have : (⌊M⌋₊ : ℝ) + 1 ≤ Real.exp y := hz
      by_contra hlt
      push Not at hlt
      have e1 : Real.exp y < Real.exp 20 := Real.exp_lt_exp.2 hlt
      -- M ≥ N_{i-1} ≥ ⌊e^20⌋ ... use `⌊M⌋ + 1 > e^20`
      have hN : Real.exp (gτ (i - 1)) < (gN (i - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hNM : (gN (i - 1) : ℝ) ≤ (⌊M⌋₊ : ℝ) := by
        exact_mod_cast Nat.le_floor hM1
      have : Real.exp 20 ≤ Real.exp (gτ (i - 1)) := Real.exp_le_exp.2 hτ1
      linarith
    rcases le_total 20 (y - Real.log 4) with h | h
    · rw [ht0def, max_eq_right h]; linarith
    · rw [ht0def, max_eq_left h]; linarith
  have hh1 : y - t0 ≤ 1.3863 := by linarith
  -- the prime block
  have hsub : H M (Real.exp y) ≤
      ∑ p ∈ Ioc ⌊Real.exp t0⌋₊ ⌊Real.exp y⌋₊ with p.Prime, (1 : ℝ) / p := by
    unfold H
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm2, hmx⟩, hx4, hr⟩ := hm
      have hmy : (m : ℝ) ≤ Real.exp y :=
        calc (m : ℝ) ≤ (⌊Real.exp y⌋₊ : ℝ) := by exact_mod_cast hmx
          _ ≤ Real.exp y := Nat.floor_le (Real.exp_pos _).le
      have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hqM : M < (m.minFac : ℝ) := hr _ hq (Nat.minFac_dvd m)
      have hqN : gN (i - 1) < m.minFac := by
        have : (gN (i - 1) : ℝ) < m.minFac := lt_of_le_of_lt hM1 hqM
        exact_mod_cast this
      have hqe : Real.exp (gτ (i - 1)) < (m.minFac : ℝ) := by
        have h1 : Real.exp (gτ (i - 1)) < (gN (i - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (gN (i - 1) : ℝ) + 1 ≤ m.minFac := by exact_mod_cast hqN
        linarith
      have hmq : m.minFac ≤ m := Nat.minFac_le (by omega)
      have hmp : m.minFac = m := by
        by_contra hne
        have hnp : ¬ m.Prime := fun hp => hne (by
          have := Nat.Prime.minFac_eq hp
          exact this)
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
        have h3 : ((m.minFac : ℝ)) ^ 2 ≤ m := by exact_mod_cast hsq
        have h5 : Real.exp (gτ i) ≤ Real.exp (gτ (i - 1)) ^ 2 := by
          rw [sq, ← Real.exp_add]
          apply Real.exp_le_exp.2
          rw [hτi]; nlinarith
        have h6 : Real.exp (gτ (i - 1)) ^ 2 < (m.minFac : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hqe (Real.exp_pos _).le (by norm_num)
        have h7 : Real.exp y ≤ Real.exp (gτ i) := Real.exp_le_exp.2 hy2
        linarith
      rw [hmp] at hqe hq
      have hm20 : Real.exp 20 < (m : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.2 hτ1) hqe
      have hm4 : Real.exp (y - Real.log 4) < (m : ℝ) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num), div_lt_iff₀ (by norm_num)]
        linarith
      have hmt : Real.exp t0 < (m : ℝ) := by
        rcases le_total 20 (y - Real.log 4) with h | h
        · rw [ht0def, max_eq_right h]; exact hm4
        · rw [ht0def, max_eq_left h]; exact hm20
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨(Nat.floor_lt (Real.exp_pos _).le).2 hmt, hmx⟩, hq⟩
    · intro m _ _; positivity
  have hk := diag_block_kappa t0 (y - t0) ht0 hh0
  rw [add_sub_cancel] at hk
  have hκ := kappa_le t0 (y - t0) ht0 hh0 hh1
  rw [add_sub_cancel] at hκ
  have hρ : s42rho ⌊Real.exp y⌋₊ ≤ s42rho ⌊M⌋₊ := s42rho_anti _ _ hfl
  have hpos := s42rho_pos ⌊M⌋₊
  have hpos2 := s42rho_pos ⌊Real.exp y⌋₊
  have hA : 0 ≤ Real.log 4 * s42rho ⌊Real.exp y⌋₊ := by positivity
  have hH : H M (Real.exp y) ≤ 5 / 2 * (Real.log 4 * s42rho ⌊M⌋₊) := by
    have h1 := hsub.trans hk
    have h2 := mul_le_mul_of_nonneg_right hκ hA
    have h3 : (5 / 2 : ℝ) * (Real.log 4 * s42rho ⌊Real.exp y⌋₊) ≤ 5 / 2 * (Real.log 4 * s42rho ⌊M⌋₊) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ hb.le) (by norm_num)
    exact le_trans (le_trans h1 h2) h3
  unfold Dg
  have : H M (Real.exp y) / (Real.log 4 * s42rho ⌊M⌋₊) ≤ 5 / 2 :=
    (div_le_iff₀ (by positivity)).2 hH
  linarith

end
end L3GeoDiagNew


end DiagP

