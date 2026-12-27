import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import TauCeti.NumberTheory.Mertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
import Mathlib.Analysis.Real.Pi.Bounds
import parts.R5Mertens

/-!
# R5WinFrame (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinFrame`)
Source: parts/abel3all/W20Abel3AllG.lean, restricted to the declarations that at least two of the old window files W20MidHD, W20AbelHD, W20Abel3AllG, W20Abel4HD, W20LowHD2, W20Low3HD2 define with the same text (rough, H, w2D, thetaL_lib, wj/wp/wb/wh window lemmas, ThetaSharp, R1W frame, ...).  Imports (R5): parts.r5p8.R5Mertens.  Exports: none (frame: defs and generic lemmas).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 51.87 s, 5503924 KB peak RSS, exit 0
-/



section PP
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MertensPowers

open MertensS (S)

/-! ## Items 2 and 3: the Mertens limit as a named hypothesis, and S_limit

SOURCE of `MertensLimit`: the module TauCeti.NumberTheory.Mertens named in the task was not
found in /xive/disks/agent (grep for tendsto_prod_primesLE_one_sub_inv_mul_log: no hit).  The
statement is copied instead from
  /xive/disks/agent/google-paperlib/PaperLib/NumberTheory/EulerProduct/MertensProduct.lean
  line 681, `PaperLib.tendsto_prod_prime_one_sub_one_div_mul_log` (real x, floor, Icc 1 filter Prime)
  (there `theorem ... : Tendsto (fun x : ℝ ↦ (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
   Real.log x) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))`).
Its proof there is in the same file via mertensGenProd_* (lines 170-680) and imports
PaperLib.NumberTheory.EulerProduct.MeisselMertens (and TauCeti...NegLogOneSub), a chain that is
NOT small: MertensProduct.lean 727 lines + MeisselMertens.lean 763 lines, which import
TauCeti.NumberTheory.LFunctions.Mertens, TauCeti.Analysis...LogIntegral, ...NegLogOneSub,
...SumPrimePow, ...NumberField (TauCeti sources are not on the reading disk).
-/

end MertensPowers

end PP

/-! ## Part 2 of the file: `mertens_product` and the bound `hbr` -/

/-! ## Part 3 of the file: a numeric upper bound for γ, and `hbr` -/

/-! ## Part 4 of the file: `hbr` of `parts/WayTwoClose.lean` -/

/-! ## The two premises as theorems of the library (from parts/LibFacts.lean, t2) -/

namespace ThetaSharp

/-- statement of `Complex.psi_div_x_sub_one_le` (PsiMasterBound.lean:610), as a Prop (helper for the theta step). -/
def PsiMaster : Prop :=
  ∀ x η T1 : ℝ, Real.exp 10 ≤ x → 0 < η → η ≤ 1 / 50 → 671 < T1 →
    let L := Real.log x
    Chebyshev.psi x / x - 1 ≤
      (3 / 2) * η + (3 / 2) * η ^ 2 +
      (7 / 2) * (1 + 2 * η) * Real.exp (-L / 2) +
      ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) +
        ((1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log T1 + 92) / T1 ^ 4)) * ((2 + 2 * η) / η) ^ 3 +
      12 * Real.exp (-L) + 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L)

theorem psiMaster : PsiMaster := fun x η T1 h1 h2 h3 h4 =>
  Complex.psi_div_x_sub_one_le h1 h2 h3 h4

theorem psi_gen (h : PsiMaster) {x η T1 L0 e1 eA τ lg : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) (hT : 671 < T1) (hL0 : 10 ≤ L0)
    (hx : Real.exp L0 ≤ x)
    (hE : Real.exp (-L0 / 2) ≤ e1)
    (hA : Real.exp (-L0 / ((97 / 10) * Real.log T1)) ≤ eA)
    (hτ : (1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log T1 + 92) / T1 ^ 4 ≤ τ)
    (hlg : Real.log (2 / η) ≤ lg) :
    Chebyshev.psi x / x - 1 ≤
      (3 / 2) * η + (3 / 2) * η ^ 2 + (7 / 2) * (1 + 2 * η) * e1 +
      ((235 / 10 ^ 11) * eA + τ) * ((2 + 2 * η) / η) ^ 3 +
      12 * e1 ^ 2 + 30 * (lg + 2) ^ 2 * e1 ^ 4 := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : L0 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have h10 : Real.exp 10 ≤ x := le_trans (Real.exp_le_exp.mpr hL0) hx
  have key := h x η T1 h10 hη0 hη1 hT
  dsimp only at key
  set L := Real.log x with hLdef
  have u0 : 0 ≤ Real.exp (-L / 2) := (Real.exp_pos _).le
  have e1' : Real.exp (-L / 2) ≤ e1 :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hE
  have e2 : Real.exp (-L) = Real.exp (-L / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-2 * L) = Real.exp (-L / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hT0 : 0 < Real.log T1 := Real.log_pos (by linarith)
  have eA' : Real.exp (-L / ((97 / 10) * Real.log T1)) ≤ eA := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hA
    have : L0 / ((97 / 10) * Real.log T1) ≤ L / ((97 / 10) * Real.log T1) :=
      div_le_div_of_nonneg_right hL (by positivity)
    rw [neg_div, neg_div]; linarith
  have hlg0 : 0 ≤ Real.log (2 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have K0 : (0 : ℝ) ≤ ((2 + 2 * η) / η) ^ 3 := by positivity
  have t3 : ((235 / 10 ^ 11) * Real.exp (-L / ((97 / 10) * Real.log T1)) +
        ((1 / (3 * Real.pi * T1 ^ 3)) *
          (Real.log (T1 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log T1 + 92) / T1 ^ 4)) * ((2 + 2 * η) / η) ^ 3 ≤
      ((235 / 10 ^ 11) * eA + τ) * ((2 + 2 * η) / η) ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ K0
    have := mul_le_mul_of_nonneg_left eA' (show (0:ℝ) ≤ 235 / 10 ^ 11 by norm_num)
    linarith
  have t4 : 30 * (Real.log (2 / η) + 2) ^ 2 * Real.exp (-2 * L) ≤ 30 * (lg + 2) ^ 2 * e1 ^ 4 := by
    rw [e3]
    have a1 : (Real.log (2 / η) + 2) ^ 2 ≤ (lg + 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a2 : Real.exp (-L / 2) ^ 4 ≤ e1 ^ 4 := pow_le_pow_left₀ u0 e1' 4
    have : 0 ≤ (lg + 2) ^ 2 := by positivity
    exact mul_le_mul (by linarith) a2 (by positivity) (by positivity)
  have t5 : 7 / 2 * (1 + 2 * η) * Real.exp (-L / 2) ≤ 7 / 2 * (1 + 2 * η) * e1 :=
    mul_le_mul_of_nonneg_left e1' (by positivity)
  have t6 : 12 * Real.exp (-L) ≤ 12 * e1 ^ 2 := by
    rw [e2]; have := pow_le_pow_left₀ u0 e1' 2; linarith
  linarith

theorem e_ge : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith

theorem exp_small_ge {y : ℝ} (hy : 0 ≤ y) : 1 + y + y^2/2 + y^3/6 + y^4/24 ≤ Real.exp y := by
  have := Real.sum_le_exp_of_nonneg hy 5
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- lower bound for exp (n + y), n natural, y >= 0 -/
theorem exp_lb (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (27182818283 / 10000000000 : ℝ) ^ n * (1 + y + y^2/2 + y^3/6 + y^4/24) ≤ Real.exp (n + y) := by
  have h1 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Real.exp_add, h1]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) e_ge n) (exp_small_ge hy) (by positivity)
    (by positivity)

theorem expneg_le {r b : ℝ} (hb : 0 < b) (h : b ≤ Real.exp r) : Real.exp (-r) ≤ 1 / b := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hb h

theorem log_exp_k_le {k : ℝ} (hk : 7 ≤ k) :
    Real.log (Real.exp k / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ k - 2 / 3 := by
  have hpi := Real.pi_gt_three
  have h1 : Real.log (Real.exp k / (2 * Real.pi * Real.exp 1)) =
      k - Real.log (2 * Real.pi) - 1 := by
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  have h2 : 1 ≤ Real.log (2 * Real.pi) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  linarith

theorem step_gen (h : PsiMaster) {x η k L0 b1 br Tl lg bl : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 50) (hk : 7 ≤ k) (hL0 : 10 ≤ L0)
    (hx : Real.exp L0 ≤ x)
    (hb1 : 0 < b1) (hb1' : b1 ≤ Real.exp (L0 / 2))
    (hbr : 0 < br) (hbr' : br ≤ Real.exp (L0 / ((97 / 10) * k)))
    (hTl : 0 < Tl) (hTl' : Tl ≤ Real.exp k)
    (hbl : 2 / η ≤ bl) (hbl' : bl ≤ Real.exp lg) :
    Chebyshev.psi x / x - 1 ≤
      (3 / 2) * η + (3 / 2) * η ^ 2 + (7 / 2) * (1 + 2 * η) * (1 / b1) +
      ((235 / 10 ^ 11) * (1 / br) +
        ((k - 2 / 3) / (3 * 3.14 * Tl ^ 3) + (20 * k + 92) / Tl ^ 4)) *
        ((2 + 2 * η) / η) ^ 3 +
      12 * (1 / b1) ^ 2 + 30 * (lg + 2) ^ 2 * (1 / b1) ^ 4 := by
  have hT : (671 : ℝ) < Real.exp k := by
    have := Real.exp_one_gt_d9
    have h7 : Real.exp 7 ≤ Real.exp k := Real.exp_le_exp.mpr hk
    have h8 : (27182818283 / 10000000000 : ℝ) ^ 7 ≤ Real.exp 7 := by
      have := exp_lb 7 (y := 0) le_rfl
      norm_num at this ⊢; linarith
    norm_num at h8; linarith
  have hlogT : Real.log (Real.exp k) = k := Real.log_exp k
  refine le_trans (psi_gen h (T1 := Real.exp k) (L0 := L0) (e1 := 1 / b1) (eA := 1 / br)
    (τ := (k - 2 / 3) / (3 * 3.14 * Tl ^ 3) + (20 * k + 92) / Tl ^ 4) (lg := lg)
    hη0 hη1 hT hL0 hx ?_ ?_ ?_ ?_) le_rfl
  · have := expneg_le hb1 hb1'
    rw [neg_div]; exact this
  · rw [hlogT]
    have := expneg_le hbr hbr'
    rw [neg_div]; exact this
  · rw [hlogT]
    have hpi := Real.pi_gt_d2
    have hk0 : 0 < k := by linarith
    have hTl3 : Tl ^ 3 ≤ Real.exp k ^ 3 := pow_le_pow_left₀ hTl.le hTl' 3
    have hTl4 : Tl ^ 4 ≤ Real.exp k ^ 4 := pow_le_pow_left₀ hTl.le hTl' 4
    have a1 : 1 / (3 * Real.pi * Real.exp k ^ 3) ≤ 1 / (3 * 3.14 * Tl ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : 3 * 3.14 * Tl ^ 3 ≤ 3 * Real.pi * Real.exp k ^ 3 := by
        apply mul_le_mul (by linarith) hTl3 (by positivity) (by positivity)
      exact this
    have a2 := log_exp_k_le hk
    have a3 : (20 * k + 92) / Real.exp k ^ 4 ≤ (20 * k + 92) / Tl ^ 4 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hTl4
    have a4 : 0 ≤ 1 / (3 * Real.pi * Real.exp k ^ 3) := by positivity
    have a5 := mul_le_mul a1 a2 (by
      have : 0 ≤ Real.log (Real.exp k / (2 * Real.pi * Real.exp 1)) + 4 / 3 := by
        have h1 : Real.log (Real.exp k / (2 * Real.pi * Real.exp 1)) =
          k - Real.log (2 * Real.pi) - 1 := by
          rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_exp]
          ring
        have h2 : Real.log (2 * Real.pi) ≤ 2 := by
          rw [Real.log_le_iff_le_exp (by positivity)]
          have := Real.exp_one_gt_d9
          have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          have h3 : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith
        linarith
      exact this) (by positivity)
    have a6 : (k - 2 / 3) / (3 * 3.14 * Tl ^ 3) = 1 / (3 * 3.14 * Tl ^ 3) * (k - 2 / 3) := by ring
    linarith
  · rw [Real.log_le_iff_le_exp (by positivity)]
    linarith

theorem exp_ge_of {r b : ℝ} (n : ℕ) (y : ℝ) (hr : r = n + y) (hy : 0 ≤ y)
    (hb : b ≤ (27182818283 / 10000000000 : ℝ) ^ n * (1 + y + y^2/2 + y^3/6 + y^4/24)) :
    b ≤ Real.exp r := by
  rw [hr]; exact le_trans hb (exp_lb n hy)

theorem psi_step_c (h : PsiMaster) {x : ℝ} (hx : Real.exp (93/5) ≤ x) :
    Chebyshev.psi x / x - 1 ≤ (17/625) := by
  have := step_gen h (η := (33/2500)) (k := 8) (L0 := (93/5)) (b1 := 10937)
    (br := (3177/2500)) (Tl := (29809/10)) (lg := (503/100)) (bl := (3788/25))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 9 (3/10) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (93/388) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 5 (3/100) (by norm_num) (by norm_num) (by norm_num))
  norm_num at this ⊢
  linarith

theorem theta_le_psi_bound {x c : ℝ} (hx : 0 < x) (h : Chebyshev.psi x / x - 1 ≤ c) :
    Chebyshev.theta x ≤ x * (1 + c) := by
  have h1 : Chebyshev.psi x ≤ x * (1 + c) := by
    have := (div_le_iff₀ hx).mp (show Chebyshev.psi x / x ≤ 1 + c by linarith)
    linarith
  exact (Chebyshev.theta_le_psi x).trans h1

theorem exp_ge_mono {r b : ℝ} (n : ℕ) (hn : (n : ℝ) ≤ r)
    (hb : b ≤ (27182818283 / 10000000000 : ℝ) ^ n) : b ≤ Real.exp r := by
  have h1 : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have : (27182818283 / 10000000000 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    rw [h1]; exact pow_le_pow_left₀ (by norm_num) e_ge n
  exact le_trans hb (le_trans this (Real.exp_le_exp.mpr hn))

theorem thetaU_18_6 : ∀ x : ℝ, Real.exp (93/5) ≤ x → Chebyshev.theta x ≤ (1 + (2721/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (1317/100000)) (k := 8) (L0 := (93/5)) (b1 := 10937)
    (br := (1270849/1000000)) (Tl := 2980) (lg := 6) (bl := (200000/1317))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 9 (3/10) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (93/388) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (2721/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_20 : ∀ x : ℝ, Real.exp 20 ≤ x → Chebyshev.theta x ≤ (1 + (673/25000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (1311/100000)) (k := 8) (L0 := 20) (b1 := 22026)
    (br := (646991/500000)) (Tl := 2980) (lg := 6) (bl := (200000/1311))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 10 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (25/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (673/25000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_25 : ∀ x : ℝ, Real.exp 25 ≤ x → Chebyshev.theta x ≤ (1 + (1317/50000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (129/10000)) (k := 8) (L0 := 25) (b1 := 268291)
    (br := (1380081/1000000)) (Tl := 2980) (lg := 6) (bl := (20000/129))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 12 (1/2) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (125/388) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (1317/50000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_30 : ∀ x : ℝ, Real.exp 30 ≤ x → Chebyshev.theta x ≤ (1 + (2591/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (127/10000)) (k := 8) (L0 := 30) (b1 := 3269017)
    (br := (1471887/1000000)) (Tl := 2980) (lg := 6) (bl := (20000/127))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 15 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (75/194) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (2591/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_40 : ∀ x : ℝ, Real.exp 40 ≤ x → Chebyshev.theta x ≤ (1 + (2509/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (1231/100000)) (k := 8) (L0 := 40) (b1 := 485165194)
    (br := (1674083/1000000)) (Tl := 2980) (lg := 6) (bl := (200000/1231))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 20 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (50/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (2509/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_60 : ∀ x : ℝ, Real.exp 60 ≤ x → Chebyshev.theta x ≤ (1 + (471/20000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (231/20000)) (k := 8) (L0 := 60) (b1 := 10686474562766)
    (br := (2164043/1000000)) (Tl := 2980) (lg := 6) (bl := (40000/231))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 30 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 0 (75/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (471/20000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_100 : ∀ x : ℝ, Real.exp 100 ≤ x → Chebyshev.theta x ≤ (1 + (83/4000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (51/5000)) (k := 8) (L0 := 100) (b1 := 5184705513419353259024)
    (br := (3627873/1000000)) (Tl := 2980) (lg := 6) (bl := (10000/51))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_of 50 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 1 (28/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (83/4000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_200 : ∀ x : ℝ, Real.exp 200 ≤ x → Chebyshev.theta x ≤ (1 + (1543/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (759/100000)) (k := 8) (L0 := 200) (b1 := 10000000000000000000000000000000000000000)
    (br := (13157449/1000000)) (Tl := 2980) (lg := 6) (bl := (200000/759))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 2 (56/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (1543/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_300 : ∀ x : ℝ, Real.exp 300 ≤ x → Chebyshev.theta x ≤ (1 + (599/50000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (593/100000)) (k := 9) (L0 := 300) (b1 := 10000000000000000000000000000000000000000)
    (br := (31072843/1000000)) (Tl := 8103) (lg := 6) (bl := (200000/593))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 3 (127/291) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 9 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (599/50000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_365 : ∀ x : ℝ, Real.exp 365 ≤ x → Chebyshev.theta x ≤ (1 + (999/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (99/20000)) (k := 9) (L0 := 365) (b1 := 10000000000000000000000000000000000000000)
    (br := (32715093/500000)) (Tl := 8103) (lg := 7) (bl := (40000/99))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 4 (158/873) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 9 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 7 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (999/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_450 : ∀ x : ℝ, Real.exp 450 ≤ x → Chebyshev.theta x ≤ (1 + (797/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (197/50000)) (k := 9) (L0 := 450) (b1 := 10000000000000000000000000000000000000000)
    (br := (21654147/125000)) (Tl := 8103) (lg := 7) (bl := (100000/197))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 5 (15/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 9 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 7 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (797/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_600 : ∀ x : ℝ, Real.exp 600 ≤ x → Chebyshev.theta x ≤ (1 + (23/4000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (283/100000)) (k := 9) (L0 := 600) (b1 := 10000000000000000000000000000000000000000)
    (br := (481856667/500000)) (Tl := 8103) (lg := 7) (bl := (200000/283))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 (254/291) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 9 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 7 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (23/4000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_673 : ∀ x : ℝ, Real.exp 673 ≤ x → Chebyshev.theta x ≤ (1 + (1/200)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (31/12500)) (k := 10) (L0 := 673) (b1 := 10000000000000000000000000000000000000000)
    (br := (1027972573/1000000)) (Tl := 22026) (lg := 7) (bl := (25000/31))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 6 (91/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 10 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 7 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (1/200)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_1000 : ∀ x : ℝ, Real.exp 1000 ≤ x → Chebyshev.theta x ≤ (1 + (259/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (127/100000)) (k := 10) (L0 := 1000) (b1 := 10000000000000000000000000000000000000000)
    (br := (15004612427/500000)) (Tl := 22026) (lg := 8) (bl := (200000/127))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 10 (30/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 10 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 8 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (259/100000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_1500 : ∀ x : ℝ, Real.exp 1500 ≤ x → Chebyshev.theta x ≤ (1 + (57/50000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (7/12500)) (k := 12) (L0 := 1500) (b1 := 10000000000000000000000000000000000000000)
    (br := (394114575083/1000000)) (Tl := 162754) (lg := 9) (bl := (25000/7))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 12 (86/97) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 12 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 9 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (57/50000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_2500 : ∀ x : ℝ, Real.exp 2500 ≤ x → Chebyshev.theta x ≤ (1 + (7/25000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (13/100000)) (k := 13) (L0 := 2500) (b1 := 10000000000000000000000000000000000000000)
    (br := (406834343307187/1000000)) (Tl := 442413) (lg := 10) (bl := (200000/13))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 19 (1041/1261) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 13 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 10 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (7/25000)) (by norm_num at key ⊢; linarith)
  linarith

theorem thetaU_5000 : ∀ x : ℝ, Real.exp 5000 ≤ x → Chebyshev.theta x ≤ (1 + (7/100000)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have key := step_gen psiMaster (η := (3/100000)) (k := 15) (L0 := 5000) (b1 := 10000000000000000000000000000000000000000)
    (br := (41991544332274223769/50000)) (Tl := 3269017) (lg := 12) (bl := (200000/3))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    (exp_ge_mono 93 (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 34 (106/291) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 15 0 (by norm_num) (by norm_num) (by norm_num))
    (by norm_num)
    (exp_ge_of 12 0 (by norm_num) (by norm_num) (by norm_num))
  have := theta_le_psi_bound hx0 (c := (7/100000)) (by norm_num at key ⊢; linarith)
  linarith

/-- Step function (decreasing in `L`), valid for `L ≥ 93/5`: the eps of the largest proved level `L_i ≤ L`. -/
noncomputable def epsStep (L : ℝ) : ℝ :=
  if 5000 ≤ L then (7/100000)
  else if 2500 ≤ L then (7/25000)
  else if 1500 ≤ L then (57/50000)
  else if 1000 ≤ L then (259/100000)
  else if 673 ≤ L then (1/200)
  else if 600 ≤ L then (23/4000)
  else if 450 ≤ L then (797/100000)
  else if 365 ≤ L then (999/100000)
  else if 300 ≤ L then (599/50000)
  else if 200 ≤ L then (1543/100000)
  else if 100 ≤ L then (83/4000)
  else if 60 ≤ L then (471/20000)
  else if 40 ≤ L then (2509/100000)
  else if 30 ≤ L then (2591/100000)
  else if 25 ≤ L then (1317/50000)
  else if 20 ≤ L then (673/25000)
  else (2721/100000)

theorem of_log {x L0 E : ℝ} (hx0 : 0 < x) (h : L0 ≤ Real.log x)
    (th : ∀ x : ℝ, Real.exp L0 ≤ x → Chebyshev.theta x ≤ (1 + E) * x) :
    Chebyshev.theta x ≤ (1 + E) * x :=
  th x ((Real.le_log_iff_exp_le hx0).mp h)

/-- Decaying form: with the same `theta` as `LibFacts.thetaU`; `epsStep (log x)` is 0.0272 at `x = e^18.6`
and decreases to 7e-5 for `x ≥ e^5000`. -/
theorem thetaU_decay : ∀ x : ℝ, Real.exp (93 / 5) ≤ x → Chebyshev.theta x ≤ (1 + epsStep (Real.log x)) * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have h0 : (93 / 5 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  unfold epsStep
  by_cases c0 : 5000 ≤ Real.log x
  · rw [if_pos c0]; exact of_log hx0 c0 thetaU_5000
  rw [if_neg c0]
  by_cases c1 : 2500 ≤ Real.log x
  · rw [if_pos c1]; exact of_log hx0 c1 thetaU_2500
  rw [if_neg c1]
  by_cases c2 : 1500 ≤ Real.log x
  · rw [if_pos c2]; exact of_log hx0 c2 thetaU_1500
  rw [if_neg c2]
  by_cases c3 : 1000 ≤ Real.log x
  · rw [if_pos c3]; exact of_log hx0 c3 thetaU_1000
  rw [if_neg c3]
  by_cases c4 : 673 ≤ Real.log x
  · rw [if_pos c4]; exact of_log hx0 c4 thetaU_673
  rw [if_neg c4]
  by_cases c5 : 600 ≤ Real.log x
  · rw [if_pos c5]; exact of_log hx0 c5 thetaU_600
  rw [if_neg c5]
  by_cases c6 : 450 ≤ Real.log x
  · rw [if_pos c6]; exact of_log hx0 c6 thetaU_450
  rw [if_neg c6]
  by_cases c7 : 365 ≤ Real.log x
  · rw [if_pos c7]; exact of_log hx0 c7 thetaU_365
  rw [if_neg c7]
  by_cases c8 : 300 ≤ Real.log x
  · rw [if_pos c8]; exact of_log hx0 c8 thetaU_300
  rw [if_neg c8]
  by_cases c9 : 200 ≤ Real.log x
  · rw [if_pos c9]; exact of_log hx0 c9 thetaU_200
  rw [if_neg c9]
  by_cases c10 : 100 ≤ Real.log x
  · rw [if_pos c10]; exact of_log hx0 c10 thetaU_100
  rw [if_neg c10]
  by_cases c11 : 60 ≤ Real.log x
  · rw [if_pos c11]; exact of_log hx0 c11 thetaU_60
  rw [if_neg c11]
  by_cases c12 : 40 ≤ Real.log x
  · rw [if_pos c12]; exact of_log hx0 c12 thetaU_40
  rw [if_neg c12]
  by_cases c13 : 30 ≤ Real.log x
  · rw [if_pos c13]; exact of_log hx0 c13 thetaU_30
  rw [if_neg c13]
  by_cases c14 : 25 ≤ Real.log x
  · rw [if_pos c14]; exact of_log hx0 c14 thetaU_25
  rw [if_neg c14]
  by_cases c15 : 20 ≤ Real.log x
  · rw [if_pos c15]; exact of_log hx0 c15 thetaU_20
  rw [if_neg c15]
  exact of_log hx0 h0 thetaU_18_6

end ThetaSharp

open Finset Chebyshev
open Finset Chebyshev

namespace WayTwoPrimeWindow

/-- the primes `x < p ≤ y` -/
noncomputable def pw (x y : ℝ) : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

theorem mem_pw {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p ∈ pw x y) :
    x < p ∧ (p : ℝ) ≤ y ∧ p.Prime := by
  unfold pw at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  refine ⟨(Nat.floor_lt hx).1 h1, ?_, h3⟩
  have hy : 0 ≤ y := by
    by_contra h
    rw [Nat.floor_of_nonpos (not_le.1 h).le] at h2
    omega
  exact (Nat.le_floor_iff hy).1 h2

end WayTwoPrimeWindow

namespace R1Log

open WayTwoPrimeWindow

/-- the weight `w u = (log u + 1)/(u log u)^2 = -(d/du) (u log u)⁻¹`. -/
noncomputable def wgt (u : ℝ) : ℝ := (Real.log u + 1) / (u * Real.log u) ^ 2

theorem hasDeriv_g {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => (t * Real.log t)⁻¹) (-wgt t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log (by linarith))
  have hne : t * Real.log t ≠ 0 := (mul_pos (by linarith) (Real.log_pos ht)).ne'
  have h2 := h1.inv hne
  have e : 1 * Real.log t + t * t⁻¹ = Real.log t + 1 := by
    rw [mul_inv_cancel₀ (by linarith : t ≠ 0)]; ring
  rw [e] at h2
  simp only [wgt, neg_div] at h2 ⊢
  exact h2

theorem wgt_contOn {x y : ℝ} (hx : 1 < x) :
    ContinuousOn wgt (Set.Icc x y) := by
  unfold wgt
  apply ContinuousOn.div
  · exact (Real.continuousOn_log.mono (fun t ht => by
      have : 0 < t := by linarith [ht.1]
      exact this.ne')).add continuousOn_const
  · exact (continuousOn_id.mul (Real.continuousOn_log.mono (fun t ht => by
      have : 0 < t := by linarith [ht.1]
      exact this.ne'))).pow 2
  · intro t ht
    have h1 : 1 < t := by linarith [ht.1]
    exact pow_ne_zero 2 (mul_pos (by linarith) (Real.log_pos h1)).ne'

theorem wgt_pos {u : ℝ} (hu : 1 < u) : 0 < wgt u := by
  unfold wgt
  have := Real.log_pos hu
  positivity

/-- Abel summation with the weight `1/(u log u)`. -/
theorem lg_sum_eq {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    ∑ p ∈ pw x y, (1 : ℝ) / p =
      θ y / (y * Real.log y) - θ x / (x * Real.log x) + ∫ u in x..y, θ u * wgt u := by
  have hx0 : 0 < x := by linarith
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hθ : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  let f : ℝ → ℝ := fun t => (t * Real.log t)⁻¹
  have hdiff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t := fun t ht =>
    (hasDeriv_g (by linarith [ht.1])).differentiableAt
  have hderiv : ∀ t ∈ Set.Icc x y, deriv f t = -wgt t := fun t ht =>
    (hasDeriv_g (by linarith [ht.1])).deriv
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc x y) := by
    have hc : ContinuousOn (fun t : ℝ => -wgt t) (Set.Icc x y) := (wgt_contOn hx).neg
    exact (hc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c hx0.le hxy hdiff hint
  have hsum : ∑ p ∈ pw x y, (1 : ℝ) / p = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, f k * c k := by
    unfold pw
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hkp : k.Prime
    · have hk1 : (1 : ℝ) < k := by
        have := Finset.mem_Ioc.1 hk
        have h2 : x < k := (Nat.floor_lt hx0.le).1 this.1
        linarith
      have hk0 : (0 : ℝ) < k := by linarith
      have hl : 0 < Real.log k := Real.log_pos hk1
      simp only [c, f, hkp, ite_true]
      field_simp
    · simp [c, hkp]
  rw [hsum, h]
  simp only [hθ, f]
  have hI : ∫ t in Set.Ioc x y, deriv f t * θ t = -∫ u in x..y, θ u * wgt u := by
    rw [intervalIntegral.integral_of_le hxy, ← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have := hderiv t ⟨ht.1.le, ht.2⟩
    simp only [this]
    ring
  rw [hI]
  simp only [div_eq_mul_inv]
  ring

/-- `Φ u = log log u - 1/log u`, with `Φ' u = u * wgt u`. -/
noncomputable def Phi (u : ℝ) : ℝ := Real.log (Real.log u) - (Real.log u)⁻¹

theorem hasDeriv_Phi {u : ℝ} (hu : 1 < u) : HasDerivAt Phi (u * wgt u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hl : 0 < Real.log u := Real.log_pos hu
  have h1 : HasDerivAt (fun u : ℝ => Real.log u) u⁻¹ u := Real.hasDerivAt_log hu0
  have h2 : HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (u⁻¹ / Real.log u) u :=
    h1.log hl.ne'
  have h3 : HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-u⁻¹ / Real.log u ^ 2) u :=
    h1.inv hl.ne'
  have h4 := h2.sub h3
  unfold Phi wgt
  convert h4 using 1
  field_simp
  ring

theorem Phi_integral {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    ∫ u in x..y, u * wgt u = Phi y - Phi x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hxy] at hu
    exact hasDeriv_Phi (by linarith [hu.1])
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_id.mul (wgt_contOn hx)

theorem lg_integrable {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun u => θ u * wgt u) MeasureTheory.volume x y := by
  have h1 : IntervalIntegrable θ MeasureTheory.volume x y := theta_mono.intervalIntegrable
  have h2 : ContinuousOn wgt (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]; exact wgt_contOn hx
  exact h1.mul_continuousOn h2

theorem lg_integral_bounds {x y A1 A2 : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    A1 * (Phi y - Phi x) ≤ ∫ u in x..y, θ u * wgt u ∧
      ∫ u in x..y, θ u * wgt u ≤ A2 * (Phi y - Phi x) := by
  have hc : ∀ A : ℝ, IntervalIntegrable (fun u => A * (u * wgt u)) MeasureTheory.volume x y := by
    intro A
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_const.mul (continuousOn_id.mul (wgt_contOn hx))
  have e : ∀ A : ℝ, ∫ u in x..y, A * (u * wgt u) = A * (Phi y - Phi x) := by
    intro A
    rw [intervalIntegral.integral_const_mul, Phi_integral hx hxy]
  constructor
  · rw [← e A1]
    apply intervalIntegral.integral_mono_on hxy (hc A1) (lg_integrable hx hxy)
    intro u hu
    have := wgt_pos (by linarith [hu.1] : 1 < u)
    have h := (hθ u hu.1 hu.2).1
    nlinarith
  · rw [← e A2]
    apply intervalIntegral.integral_mono_on hxy (lg_integrable hx hxy) (hc A2)
    intro u hu
    have := wgt_pos (by linarith [hu.1] : 1 < u)
    have h := (hθ u hu.1 hu.2).2
    nlinarith

theorem lg_loglog {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Real.log (Real.log y) - Real.log (Real.log x) = Real.log (Real.log y / Real.log x) := by
  have h1 : 0 < Real.log x := Real.log_pos hx
  have h2 : 0 < Real.log y := Real.log_pos (by linarith)
  rw [Real.log_div h2.ne' h1.ne']

theorem lg_inv_upper {x y A1 A2 : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw x y, (1 : ℝ) / p ≤
      A2 * (Real.log (Real.log y) - Real.log (Real.log x)) + (A2 - A1) / Real.log x := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hly : 0 < Real.log y := Real.log_pos hy
  rw [lg_sum_eq hx hxy]
  have hb := (lg_integral_bounds hx hxy hθ).2
  have h1 := (hθ y hxy le_rfl).2
  have h2 := (hθ x le_rfl hxy).1
  have q1 : θ y / (y * Real.log y) ≤ A2 / Real.log y := by
    rw [div_le_div_iff₀ (by positivity) hly]; nlinarith
  have q2 : A1 / Real.log x ≤ θ x / (x * Real.log x) := by
    rw [div_le_div_iff₀ hlx (by positivity)]; nlinarith
  have e : Phi y - Phi x = Real.log (Real.log y) - Real.log (Real.log x) -
      (Real.log y)⁻¹ + (Real.log x)⁻¹ := by unfold Phi; ring
  rw [e] at hb
  have e2 : A2 / Real.log y = A2 * (Real.log y)⁻¹ := div_eq_mul_inv _ _
  have e3 : A1 / Real.log x = A1 * (Real.log x)⁻¹ := div_eq_mul_inv _ _
  have e4 : (A2 - A1) / Real.log x = A2 * (Real.log x)⁻¹ - A1 * (Real.log x)⁻¹ := by
    rw [sub_div, div_eq_mul_inv, div_eq_mul_inv]
  nlinarith

end R1Log

-- ===== copied from parts/WayTwoWindowPrime.lean (t58) =====
section W2Partition
open Finset

noncomputable section
open Classical

def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

def H (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

end

end W2Partition

/-- `D(z,t) = H_t(z)/(b rho_t) - 1`, `b = log 4`; `H_t(z) = H (exp t) (exp z)`
(`m ≥ 2`, `e^(z-b) < m ≤ e^z`, all primes of `m` `> e^t`). -/
noncomputable def w2D (z t : ℝ) : ℝ :=
  H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) - 1

/-- (1) `H` counts only primes when `x ≤ T^2`. -/
theorem wp_H_prime_only {T x : ℝ} (hT : 1 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 2) :
    H T x = ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ x < 4 * (p : ℝ) ∧ T < (p : ℝ)), (1 : ℝ) / p := by
  classical
  unfold H
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, h4, hr⟩
    have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 hm.2
    have hm1 : m ≠ 1 := by omega
    have hTm : T < (m.minFac : ℝ) := hr _ (Nat.minFac_prime hm1) (Nat.minFac_dvd m)
    have hpr : m.Prime := by
      by_contra hnp
      have h2 := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
      have h3 : ((m.minFac : ℝ)) ^ 2 ≤ m := by exact_mod_cast h2
      nlinarith
    exact ⟨hm, hpr, h4, hr m hpr dvd_rfl⟩
  · rintro ⟨hm, hp, h4, hT'⟩
    refine ⟨hm, h4, ?_⟩
    intro q hq hqm
    have : q = m := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqm
    subst this
    exact hT'

theorem H_nonneg (T x : ℝ) : 0 ≤ H T x := by
  unfold H
  exact Finset.sum_nonneg (fun m _ => by positivity)

theorem w2rho_pos (t : ℝ) : 0 < w2rho t := by
  unfold w2rho
  apply Finset.prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  linarith

theorem wp_exp_sq {t z : ℝ} (hz : z ≤ 2 * t) : Real.exp z ≤ Real.exp t ^ 2 := by
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; linarith)

namespace R1Log
open WayTwoPrimeWindow

theorem r1_Hprimes_upper {t z A1 A2 : ℝ} (hs0 : 0 < max t (z - Real.log 4))
    (hsz : max t (z - Real.log 4) ≤ z)
    (hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ θ u ∧ θ u ≤ A2 * u)
    (S : Finset ℕ)
    (hS : ∀ m ∈ S, m.Prime ∧ Real.exp z < 4 * (m : ℝ) ∧ (m : ℝ) ≤ Real.exp z ∧ Real.exp t < m) :
    ∑ m ∈ S, (1 : ℝ) / m ≤
      A2 * (Real.log z - Real.log (max t (z - Real.log 4))) +
        (A2 - A1) / max t (z - Real.log 4) := by
  have hx : 1 < Real.exp (max t (z - Real.log 4)) := Real.one_lt_exp_iff.2 hs0
  have h := lg_inv_upper hx (Real.exp_le_exp.2 hsz) hθ
  simp only [Real.log_exp] at h
  refine le_trans ?_ h
  have hz : 0 ≤ Real.exp (max t (z - Real.log 4)) := (Real.exp_pos _).le
  have hz4 : 0 ≤ Real.exp z := (Real.exp_pos _).le
  have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hsub : S ⊆ pw (Real.exp (max t (z - Real.log 4))) (Real.exp z) := by
    intro m hm
    obtain ⟨hp, h4, hle, ht⟩ := hS m hm
    unfold pw
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, (Nat.le_floor_iff hz4).2 hle⟩, hp⟩
    rw [Nat.floor_lt hz, Real.exp_monotone.map_max]
    exact max_lt ht (by rw [e4]; linarith)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro i _ _
  positivity

end R1Log

-- ===== NEW (task t17): the window bound with the variable lower pair, t0 = 20 =====
namespace R1W

open WayTwoPrimeWindow R1Log

theorem log4_bounds : (13862943606 : ℝ) / 10 ^ 10 < Real.log 4 ∧ Real.log 4 < 13862943616 / 10 ^ 10 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  rw [h4]
  constructor <;> norm_num at a b ⊢ <;> linarith

theorem exp20_ge : (485000000 : ℝ) ≤ Real.exp 20 := by
  have h : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (485000000 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 20 := by norm_num
    _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h 20

/-- the premise `thetaL` (= `LibFacts.thetaL`, Rosser-Schoenfeld). -/
def ThetaL : Prop := ∀ x : ℝ, 750000 ≤ x → x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x

theorem hL_of (hthL : ThetaL) {s y : ℝ} (hs : 20 ≤ s) (hy : Real.exp s ≤ y) :
    (1 - 1 / (2 * s)) * y ≤ Chebyshev.theta y := by
  have hy0 : Real.exp 20 ≤ y := (Real.exp_le_exp.2 hs).trans hy
  have h750 : (750000 : ℝ) ≤ y := by linarith [exp20_ge]
  have hy1 : 0 < y := by linarith
  have hlog : s ≤ Real.log y := by
    rw [← Real.log_exp s]; exact Real.log_le_log (Real.exp_pos s) hy
  have h := hthL y h750
  have h2 : 1 / (2 * Real.log y) ≤ 1 / (2 * s) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  nlinarith

theorem w20_H_upper {t z A2 : ℝ} (ht : 0 < t) (htz : t ≤ z) (hz2 : z ≤ 2 * t)
    (hL : ∀ y : ℝ, Real.exp (max t (z - Real.log 4)) ≤ y →
        (1 - 1 / (2 * max t (z - Real.log 4))) * y ≤ Chebyshev.theta y)
    (hU : ∀ y : ℝ, Real.exp (max t (z - Real.log 4)) ≤ y → Chebyshev.theta y ≤ A2 * y) :
    H (Real.exp t) (Real.exp z) ≤
      A2 * (Real.log z - Real.log (max t (z - Real.log 4))) +
        (A2 - (1 - 1 / (2 * max t (z - Real.log 4)))) / max t (z - Real.log 4) := by
  have hs0 : 0 < max t (z - Real.log 4) := lt_of_lt_of_le ht (le_max_left _ _)
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsz : max t (z - Real.log 4) ≤ z := max_le htz (by linarith)
  have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      (1 - 1 / (2 * max t (z - Real.log 4))) * u ≤ Chebyshev.theta u ∧
        Chebyshev.theta u ≤ A2 * u := fun u hu _ => ⟨hL u hu, hU u hu⟩
  rw [wp_H_prime_only (T := Real.exp t) (Real.one_le_exp ht.le) (Real.exp_pos z).le
    (wp_exp_sq hz2)]
  refine r1_Hprimes_upper hs0 hsz hθ _ ?_
  intro m hm
  simp only [Finset.mem_filter] at hm
  obtain ⟨hmI, hp, h4, hT⟩ := hm
  exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 (Finset.mem_Icc.1 hmI).2, hT⟩

/-- the window bound, variable lower pair `A1 = 1 - 1/(2 s)`, `s = max t (r t - log 4)`. -/
theorem w20_master {t r A2 c : ℝ} (ht : Real.log 4 < t) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c)
    (hL : ∀ y : ℝ, Real.exp (max t (r * t - Real.log 4)) ≤ y →
        (1 - 1 / (2 * max t (r * t - Real.log 4))) * y ≤ Chebyshev.theta y)
    (hU : ∀ y : ℝ, Real.exp (max t (r * t - Real.log 4)) ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ t / c * (A2 * (Real.log (r * t) - Real.log (max t (r * t - Real.log 4))) +
        (A2 - (1 - 1 / (2 * max t (r * t - Real.log 4)))) / max t (r * t - Real.log 4)) - 1 := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hrt : t ≤ r * t := by nlinarith
  have hH := w20_H_upper (A2 := A2) ht0 hrt (by nlinarith) hL hU
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp (r * t)) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp (r * t)) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho_lo
  have h3 : H (Real.exp t) (Real.exp (r * t)) / (c / t) =
      t / c * H (Real.exp t) (Real.exp (r * t)) := by field_simp
  have h4 : t / c * H (Real.exp t) (Real.exp (r * t)) ≤ t / c * (A2 * (Real.log (r * t) -
      Real.log (max t (r * t - Real.log 4))) + (A2 - (1 - 1 / (2 * max t (r * t - Real.log 4)))) /
        max t (r * t - Real.log 4)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  unfold w2D
  linarith

/-- master with the library facts: `θ y ≤ A2 y` for `y ≥ exp T1`, `20 ≤ T1 ≤ t`. -/
theorem w20_master' (hthL : ThetaL) {t r A2 c T1 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ t / c * (A2 * (Real.log (r * t) - Real.log (max t (r * t - Real.log 4))) +
        (A2 - (1 - 1 / (2 * max t (r * t - Real.log 4)))) / max t (r * t - Real.log 4)) - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ht : Real.log 4 < t := by linarith
  refine w20_master ht hr1 hr2 hc ?_ ?_ hrho_lo
  · intro y hy
    exact hL_of hthL (by linarith [le_max_left t (r * t - Real.log 4)]) hy
  · intro y hy
    exact hU y ((Real.exp_le_exp.2 (hT1t.trans (le_max_left _ _))).trans hy)

end R1W

namespace R1W

open WayTwoPrimeWindow R1Log

theorem log_one_add_le4 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / (1 - y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y)
    (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1) 3
  rw [abs_neg, abs_of_nonneg hy0] at h
  have h2 := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have e : (1 : ℝ) - -y = 1 + y := by ring
  rw [e] at h2
  norm_num at h2
  nlinarith [h2]

/-- `-log (1 - y) ≤ y + y²/2 + y³/3 + y⁴/4 + y⁵/(1-y)`. -/
theorem neg_log_le5 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    -Real.log (1 - y) ≤ y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / (1 - y) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y)
    (by rw [abs_of_nonneg hy0]; exact hy1) 4
  rw [abs_of_nonneg hy0] at h
  have h2 := (abs_le.1 h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  nlinarith [h2]

theorem tlog_le {t tl T b : ℝ} (hb : 0 < b) (hbt : b < tl) (h1 : tl ≤ t) (h2 : t ≤ T) :
    t * Real.log (1 + b / t) ≤
      b - b ^ 2 / (2 * T) + b ^ 3 / (3 * tl ^ 2) + b ^ 4 / (tl ^ 2 * (tl - b)) := by
  have ht : 0 < t := by linarith
  have htl0 : 0 < tl := by linarith
  have hT0 : 0 < T := by linarith
  have hy0 : 0 ≤ b / t := by positivity
  have hy1 : b / t < 1 := by rw [div_lt_one ht]; linarith
  have h := log_one_add_le4 hy0 hy1
  have hmul := mul_le_mul_of_nonneg_left h ht.le
  have e : t * (b / t - (b / t) ^ 2 / 2 + (b / t) ^ 3 / 3 + (b / t) ^ 4 / (1 - b / t)) =
      b - b ^ 2 / (2 * t) + b ^ 3 / (3 * t ^ 2) + b ^ 4 / (t ^ 2 * (t - b)) := by
    have : t - b ≠ 0 := by linarith
    field_simp
  rw [e] at hmul
  refine hmul.trans ?_
  have a1 : b ^ 2 / (2 * T) ≤ b ^ 2 / (2 * t) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have a2 : b ^ 3 / (3 * t ^ 2) ≤ b ^ 3 / (3 * tl ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have a3 : b ^ 4 / (t ^ 2 * (t - b)) ≤ b ^ 4 / (tl ^ 2 * (tl - b)) := by
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) (by linarith))
    apply mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
  linarith

/-- the key bound for `r ∈ [1,2]`, `t ≥ T1 ≥ 20`, pair `(1 - 1/(2s), A2)` valid from `exp T1`. -/
theorem w20_key (hthL : ThetaL) {t r A2 c T1 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c) (hA2 : 1 ≤ A2)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 1) + 1 / (2 * t)) / c - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht : Real.log 4 < t := by linarith
  have ht0 : 0 < t := by linarith
  have h := w20_master' hthL hT1 hT1t hr1 hr2 hc hU hrho_lo
  set s := max t (r * t - Real.log 4) with hs
  have hst : t ≤ s := le_max_left _ _
  have hs0 : 0 < s := by linarith
  have hsb : r * t - Real.log 4 ≤ s := le_max_right _ _
  have hlog : Real.log (r * t) - Real.log s ≤ Real.log (1 + Real.log 4 / t) := by
    rw [← Real.log_div (by positivity) hs0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hs0]
    have h1 : Real.log 4 / t * s ≥ Real.log 4 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ ht0]
      nlinarith
    have : (1 + Real.log 4 / t) * s = s + Real.log 4 / t * s := by ring
    linarith
  have hA2' : 0 ≤ A2 := by linarith
  have e1 : (A2 - (1 - 1 / (2 * s))) / s = (A2 - 1) / s + 1 / (2 * s ^ 2) := by
    field_simp; ring
  have d1 : (A2 - 1) / s ≤ (A2 - 1) / t :=
    div_le_div_of_nonneg_left (by linarith) ht0 hst
  have d2 : 1 / (2 * s ^ 2) ≤ 1 / (2 * t ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : A2 * (Real.log (r * t) - Real.log s) + (A2 - (1 - 1 / (2 * s))) / s ≤
      A2 * Real.log (1 + Real.log 4 / t) + ((A2 - 1) / t + 1 / (2 * t ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hlog hA2'
    rw [e1]; linarith
  have h3 : t / c * (A2 * (Real.log (r * t) - Real.log s) + (A2 - (1 - 1 / (2 * s))) / s) ≤
      t / c * (A2 * Real.log (1 + Real.log 4 / t) + ((A2 - 1) / t + 1 / (2 * t ^ 2))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : t / c * (A2 * Real.log (1 + Real.log 4 / t) + ((A2 - 1) / t + 1 / (2 * t ^ 2))) =
      (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 1) + 1 / (2 * t)) / c := by
    generalize Real.log (1 + Real.log 4 / t) = L
    field_simp
    ring
  linarith

/-- regime `T1 ≤ t ≤ T2`. -/
theorem w20_reg (hthL : ThetaL) {t r A2 c T1 T2 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t) (htT2 : t ≤ T2)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c) (hA2 : 1 ≤ A2)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ (A2 * ((13862943616 / 10 ^ 10 : ℝ) - (13862943606 / 10 ^ 10) ^ 2 / (2 * T2) +
        (13862943616 / 10 ^ 10) ^ 3 / (3 * T1 ^ 2) +
        (13862943616 / 10 ^ 10) ^ 4 / (T1 ^ 2 * (T1 - 13862943616 / 10 ^ 10))) + (A2 - 1) +
        1 / (2 * T1)) / c - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h := w20_key hthL hT1 hT1t hr1 hr2 hc hA2 hU hrho_lo
  have hX := tlog_le (t := t) (tl := T1) (T := T2) hb (by linarith) hT1t htT2
  have hT0 : 0 < T1 := by linarith
  have hA2' : 0 ≤ A2 := by linarith
  have b1 : Real.log 4 ^ 2 / (2 * T2) ≥ (13862943606 / 10 ^ 10 : ℝ) ^ 2 / (2 * T2) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact pow_le_pow_left₀ (by norm_num) hbl.le 2
  have b2 : Real.log 4 ^ 3 / (3 * T1 ^ 2) ≤ (13862943616 / 10 ^ 10 : ℝ) ^ 3 / (3 * T1 ^ 2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ hb.le hbh.le 3
  have b3 : Real.log 4 ^ 4 / (T1 ^ 2 * (T1 - Real.log 4)) ≤
      (13862943616 / 10 ^ 10 : ℝ) ^ 4 / (T1 ^ 2 * (T1 - 13862943616 / 10 ^ 10)) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hb.le hbh.le 4) (mul_pos (by positivity) (by linarith))
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hX2 : t * Real.log (1 + Real.log 4 / t) ≤ (13862943616 / 10 ^ 10 : ℝ) -
      (13862943606 / 10 ^ 10) ^ 2 / (2 * T2) + (13862943616 / 10 ^ 10) ^ 3 / (3 * T1 ^ 2) +
        (13862943616 / 10 ^ 10) ^ 4 / (T1 ^ 2 * (T1 - 13862943616 / 10 ^ 10)) := by linarith
  have hd : 1 / (2 * t) ≤ 1 / (2 * T1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left hX2 hA2'
  have h5 : (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 1) + 1 / (2 * t)) / c ≤
      (A2 * ((13862943616 / 10 ^ 10 : ℝ) - (13862943606 / 10 ^ 10) ^ 2 / (2 * T2) +
        (13862943616 / 10 ^ 10) ^ 3 / (3 * T1 ^ 2) +
        (13862943616 / 10 ^ 10) ^ 4 / (T1 ^ 2 * (T1 - 13862943616 / 10 ^ 10))) + (A2 - 1) +
        1 / (2 * T1)) / c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  linarith

/-- last regime `t ≥ T1`: `t log (1 + b/t) ≤ b`. -/
theorem w20_tail (hthL : ThetaL) {t r A2 c T1 : ℝ} (hT1 : 20 ≤ T1) (hT1t : T1 ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc : 0 < c) (hA2 : 1 ≤ A2)
    (hU : ∀ y : ℝ, Real.exp T1 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ (A2 * (13862943616 / 10 ^ 10 : ℝ) + (A2 - 1) + 1 / (2 * T1)) / c - 1 := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have h := w20_key hthL hT1 hT1t hr1 hr2 hc hA2 hU hrho_lo
  have hX : t * Real.log (1 + Real.log 4 / t) ≤ Real.log 4 := by
    have h1 : Real.log (1 + Real.log 4 / t) ≤ Real.log 4 / t := by
      have := Real.log_le_sub_one_of_pos (x := 1 + Real.log 4 / t) (by positivity)
      linarith
    calc t * Real.log (1 + Real.log 4 / t) ≤ t * (Real.log 4 / t) :=
          mul_le_mul_of_nonneg_left h1 ht0.le
      _ = Real.log 4 := by field_simp
  have hA2' : 0 ≤ A2 := by linarith
  have hd : 1 / (2 * t) ≤ 1 / (2 * T1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left hX hA2'
  have h5 : (A2 * (t * Real.log (1 + Real.log 4 / t)) + (A2 - 1) + 1 / (2 * t)) / c ≤
      (A2 * (13862943616 / 10 ^ 10 : ℝ) + (A2 - 1) + 1 / (2 * T1)) / c :=
    div_le_div_of_nonneg_right (by nlinarith) hc.le
  linarith

end R1W

namespace R1W

open WayTwoPrimeWindow R1Log

/-- far window `r ≥ ra ≥ 1.07`, `t ≥ 20`: `s = r t - b`; abstract `bu ≥ log 4`, `bu ≤ 1.4`. -/
theorem w20_far_aux (hthL : ThetaL) {t r ra A2 c bu : ℝ} (hra : 107 / 100 ≤ ra) (hr : ra ≤ r)
    (hr2 : r ≤ 2) (ht : 20 ≤ t) (hc : 0 < c) (hA2 : 1 ≤ A2) (hbu : Real.log 4 ≤ bu)
    (hbu2 : bu ≤ 14 / 10)
    (hU : ∀ y : ℝ, Real.exp 20 ≤ y → Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ (A2 * (bu / ra) *
        (1 + (bu / (20 * ra)) / 2 + (bu / (20 * ra)) ^ 2 / 3 + (bu / (20 * ra)) ^ 3 / 4 +
          (bu / (20 * ra)) ^ 4 / (1 - bu / (20 * ra))) +
      (A2 - 1) / (ra - bu / 20) + 1 / (40 * (ra - bu / 20) ^ 2)) / c - 1 := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hb14 : Real.log 4 ≤ 14 / 10 := by linarith
  have hstt : t ≤ r * t - Real.log 4 := by nlinarith
  have h := w20_master' hthL (T1 := 20) (le_refl _) ht hr1 hr2 hc hU hrho_lo
  rw [max_eq_right hstt] at h
  set b := Real.log 4 with hbdef
  have hrt0 : 0 < r * t := by positivity
  have hs0 : 0 < r * t - b := by linarith
  have hra0 : 0 < ra := by linarith
  have hbu0 : 0 ≤ bu := by linarith
  have hy0 : 0 ≤ b / (r * t) := by positivity
  have h20 : 20 * ra ≤ r * t := by nlinarith
  have hyy : b / (r * t) ≤ bu / (20 * ra) :=
    div_le_div₀ hbu0 hbu (by positivity) h20
  have hy0lt : bu / (20 * ra) < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hylt : b / (r * t) < 1 := lt_of_le_of_lt hyy hy0lt
  set y := b / (r * t) with hy
  set y0 := bu / (20 * ra) with hy0def
  have hlogeq : Real.log (r * t) - Real.log (r * t - b) = -Real.log (1 - y) := by
    have e1 : 1 - y = (r * t - b) / (r * t) := by
      rw [hy]; field_simp
    rw [e1, Real.log_div hs0.ne' hrt0.ne']; ring
  have hser := neg_log_le5 hy0 hylt
  have hty : t * y = b / r := by rw [hy]; field_simp
  -- t * S(y) = (b/r) * G(y)
  have hSG : y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / (1 - y) =
      y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by ring
  have hG : 1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y) ≤
      1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0) := by
    have a1 : y / 2 ≤ y0 / 2 := by linarith
    have a2 : y ^ 2 / 3 ≤ y0 ^ 2 / 3 := by
      have := pow_le_pow_left₀ hy0 hyy 2; linarith
    have a3 : y ^ 3 / 4 ≤ y0 ^ 3 / 4 := by
      have := pow_le_pow_left₀ hy0 hyy 3; linarith
    have a4 : y ^ 4 / (1 - y) ≤ y0 ^ 4 / (1 - y0) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hy0 hyy 4) (by linarith) (by linarith)
    linarith
  have hGpos : 0 ≤ 1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y) := by
    have : 0 < 1 - y := by linarith
    positivity
  have hbr' : b / r ≤ bu / ra := div_le_div₀ hbu0 hbu hra0 hr
  have hbr0 : 0 ≤ b / r := by positivity
  have hA2' : 0 ≤ A2 := by linarith
  have hterm1 : t * (A2 * (Real.log (r * t) - Real.log (r * t - b))) ≤
      A2 * (bu / ra) * (1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0)) := by
    rw [hlogeq]
    have h1 : t * (A2 * -Real.log (1 - y)) ≤ t * (A2 * (y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 +
        y ^ 4 / (1 - y)))) := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      apply mul_le_mul_of_nonneg_left _ hA2'
      rw [← hSG]; linarith
    have h2 : t * (A2 * (y * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)))) =
        A2 * (b / r) * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by
      rw [← hty]; ring
    rw [h2] at h1
    refine h1.trans ?_
    apply mul_le_mul _ hG hGpos (by positivity)
    exact mul_le_mul_of_nonneg_left hbr' hA2'
  -- P = r - b/t
  have hP : r * t - b = t * (r - b / t) := by field_simp
  have hbt : b / t ≤ bu / 20 := div_le_div₀ hbu0 hbu (by norm_num) ht
  have hQ : ra - bu / 20 ≤ r - b / t := by linarith
  have hQ0 : 0 < ra - bu / 20 := by linarith
  have hP0 : 0 < r - b / t := by linarith
  have hterm2 : (A2 - 1) / (r - b / t) ≤ (A2 - 1) / (ra - bu / 20) :=
    div_le_div_of_nonneg_left (by linarith) hQ0 hQ
  have hterm3 : 1 / (2 * t * (r - b / t) ^ 2) ≤ 1 / (40 * (ra - bu / 20) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (ra - bu / 20) ^ 2 ≤ (r - b / t) ^ 2 := pow_le_pow_left₀ hQ0.le hQ 2
    nlinarith
  have hexp : ∀ X : ℝ, t / c * (A2 * X +
      (A2 - (1 - 1 / (2 * (r * t - b)))) / (r * t - b)) =
      (t * (A2 * X) + (A2 - 1) / (r - b / t) + 1 / (2 * t * (r - b / t) ^ 2)) / c := by
    intro X
    have hPt : r - b / t = (r * t - b) / t := by field_simp
    rw [hPt]
    have h1 : r * t - b ≠ 0 := hs0.ne'
    have h2 : t ≠ 0 := ht0.ne'
    generalize r * t - b = s at h1 ⊢
    field_simp
    ring
  rw [hexp (Real.log (r * t) - Real.log (r * t - b))] at h
  have h5 : (t * (A2 * (Real.log (r * t) - Real.log (r * t - b))) + (A2 - 1) / (r - b / t) +
        1 / (2 * t * (r - b / t) ^ 2)) / c ≤
      (A2 * (bu / ra) * (1 + y0 / 2 + y0 ^ 2 / 3 + y0 ^ 3 / 4 + y0 ^ 4 / (1 - y0)) +
        (A2 - 1) / (ra - bu / 20) + 1 / (40 * (ra - bu / 20) ^ 2)) / c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  linarith

end R1W

-- ===== the step function of parts/WayTwoCompare.lean (text copied verbatim) =====
/-- `nodes = [(b₀,v₀), …]`: `f x = v_i` on `[b_{i-1}, b_i)` (`b_{-1} = a`), then `C exp(-al (x - b_last))`. -/
noncomputable def w2StepAux : List (ℚ × ℚ) → ℚ → ℚ → ℚ → ℝ → ℝ
  | [], a, C, al, x => (C : ℝ) * Real.exp (-(al : ℝ) * (x - (a : ℝ)))
  | (b, v) :: rest, _, C, al, x => if x < (b : ℝ) then (v : ℝ) else w2StepAux rest b C al x

/-- The step function with exponential tail, starting at `1`. -/
noncomputable def w2Step (nodes : List (ℚ × ℚ)) (C al : ℚ) : ℝ → ℝ := w2StepAux nodes 1 C al

-- ===== NEW part 4: the rational checks and the assembly =====
namespace R1W

open WayTwoPrimeWindow R1Log

/-- the theta levels used: `θ x ≤ (1 + e) x` for `exp T ≤ x` (the `ThetaSharp.thetaU_T`). -/
def levels : List (ℚ × ℚ) := [(20, (673 / 25000)), (25, (1317 / 50000)), (30, (2591 / 100000)), (40, (2509 / 100000)), (60, (471 / 20000)), (100, (83 / 4000)), (200, (1543 / 100000)), (5000, (7 / 100000))]

/-- premise: the levels hold. -/
def LevelsOK : Prop :=
  ∀ p ∈ levels, ∀ x : ℝ, Real.exp (p.1 : ℝ) ≤ x → Chebyshev.theta x ≤ (1 + (p.2 : ℝ)) * x

/-- premise `hbr` of `w2_close` with `t0 = 20`, `c = .77616` (= `LibBridge.hbr`). -/
def Hbr : Prop := ∀ t : ℝ, 20 ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t

def buQ : ℚ := 13862943616 / 10 ^ 10
def blQ : ℚ := 13862943606 / 10 ^ 10
def cQ : ℚ := 77616 / 100000
def e20 : ℚ := 673 / 25000

def regVal (T1 T2 e : ℚ) : ℚ :=
  ((1 + e) * (buQ - blQ ^ 2 / (2 * T2) + buQ ^ 3 / (3 * T1 ^ 2) + buQ ^ 4 / (T1 ^ 2 * (T1 - buQ))) +
    e + 1 / (2 * T1)) / cQ - 1

def tailVal (T1 e : ℚ) : ℚ := ((1 + e) * buQ + e + 1 / (2 * T1)) / cQ - 1

def farVal (ra : ℚ) : ℚ :=
  ((1 + e20) * (buQ / ra) * (1 + (buQ / (20 * ra)) / 2 + (buQ / (20 * ra)) ^ 2 / 3 +
      (buQ / (20 * ra)) ^ 3 / 4 + (buQ / (20 * ra)) ^ 4 / (1 - buQ / (20 * ra))) +
    e20 / (ra - buQ / 20) + 1 / (40 * (ra - buQ / 20) ^ 2)) / cQ - 1

def lvOK (T1 e : ℚ) : Bool :=
  decide (0 ≤ e) && levels.any (fun p => decide (p.2 = e ∧ p.1 ≤ T1))

theorem hU_of (hlev : LevelsOK) {T1 e : ℚ} (h : lvOK T1 e = true) :
    0 ≤ (e : ℝ) ∧ ∀ y : ℝ, Real.exp (T1 : ℝ) ≤ y → Chebyshev.theta y ≤ (1 + (e : ℝ)) * y := by
  simp only [lvOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨he, p, hp, hp2, hp1⟩ := h
  refine ⟨by exact_mod_cast he, ?_⟩
  intro y hy
  have h1 := hlev p hp y ((Real.exp_le_exp.2 (by exact_mod_cast hp1)).trans hy)
  rw [hp2] at h1
  exact h1

theorem reg_bound (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) {T1 T2 e : ℚ} (h20 : 20 ≤ T1)
    (hlv : lvOK T1 e = true) {t r : ℝ} (hT1t : (T1 : ℝ) ≤ t) (htT2 : t ≤ (T2 : ℝ))
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : w2D (r * t) t ≤ (regVal T1 T2 e : ℝ) := by
  obtain ⟨he, hU⟩ := hU_of hlev hlv
  have h20' : (20 : ℝ) ≤ T1 := by exact_mod_cast h20
  refine le_of_le_of_eq (w20_reg hthL h20' hT1t htT2 hr1 hr2 (by norm_num) (by linarith) hU
    (hbr t (by linarith))) ?_
  simp only [regVal, buQ, blQ, cQ]
  push_cast
  ring

theorem tail_bound (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) {T1 e : ℚ} (h20 : 20 ≤ T1)
    (hlv : lvOK T1 e = true) {t r : ℝ} (hT1t : (T1 : ℝ) ≤ t)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : w2D (r * t) t ≤ (tailVal T1 e : ℝ) := by
  obtain ⟨he, hU⟩ := hU_of hlev hlv
  have h20' : (20 : ℝ) ≤ T1 := by exact_mod_cast h20
  refine le_of_le_of_eq (w20_tail hthL h20' hT1t hr1 hr2 (by norm_num) (by linarith) hU
    (hbr t (by linarith))) ?_
  simp only [tailVal, buQ, cQ]
  push_cast
  ring

def regChk : List (ℚ × ℚ) → ℚ → ℚ → ℚ → Bool
  | [], T1, eT, M => lvOK T1 eT && decide (tailVal T1 eT ≤ M)
  | (T2, e) :: rest, T1, eT, M =>
      decide (T1 < T2 ∧ regVal T1 T2 e ≤ M) && lvOK T1 e && regChk rest T2 eT M

theorem regChk_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) :
    ∀ (regs : List (ℚ × ℚ)) (T1 eT M : ℚ), regChk regs T1 eT M = true → 20 ≤ T1 →
      ∀ t r : ℝ, (T1 : ℝ) ≤ t → 1 ≤ r → r ≤ 2 → w2D (r * t) t ≤ (M : ℝ)
  | [], T1, eT, M, h, h20, t, r, hT1t, hr1, hr2 => by
      simp only [regChk, Bool.and_eq_true, decide_eq_true_eq] at h
      have := tail_bound hthL hbr hlev h20 h.1 hT1t hr1 hr2
      exact this.trans (by exact_mod_cast h.2)
  | (T2, e) :: rest, T1, eT, M, h, h20, t, r, hT1t, hr1, hr2 => by
      simp only [regChk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlt, hv⟩, hlv⟩, hrest⟩ := h
      by_cases htT : t ≤ (T2 : ℝ)
      · have := reg_bound hthL hbr hlev h20 hlv hT1t htT hr1 hr2
        exact this.trans (by exact_mod_cast hv)
      · exact regChk_ok hthL hbr hlev rest T2 eT M hrest (by linarith) t r (by linarith) hr1 hr2

theorem far_bound (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) {a : ℚ} (ha : 107 / 100 ≤ a)
    {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r) (hr2 : r ≤ 2) :
    w2D (r * t) t ≤ (farVal a : ℝ) := by
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hlv : lvOK 20 e20 = true := by decide +kernel
  obtain ⟨he, hU⟩ := hU_of hlev hlv
  have ha' : (107 / 100 : ℝ) ≤ a := by
    have := (Rat.cast_le (K := ℝ)).2 ha
    push_cast at this
    exact this
  refine le_of_le_of_eq (w20_far_aux (bu := (13862943616 / 10 ^ 10 : ℝ)) (A2 := 1 + (e20 : ℝ)) hthL ha' har hr2 ht
    (by norm_num) (by linarith) hbh.le (by norm_num)
    (by simpa using hU) (hbr t ht)) ?_
  simp only [farVal, buQ, cQ, e20]
  push_cast
  ring

def farChk : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, v) :: rest, a => decide (a < b ∧ farVal a ≤ v) && farChk rest b

def lastB : List (ℚ × ℚ) → ℚ → ℚ
  | [], a => a
  | (b, _) :: rest, _ => lastB rest b

theorem lastB_ge : ∀ (rest : List (ℚ × ℚ)) (b : ℚ), farChk rest b = true → b ≤ lastB rest b
  | [], b, _ => by simp [lastB]
  | (b2, v) :: rest, b, h => by
      simp only [farChk, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [lastB]
      exact le_trans h.1.1.le (lastB_ge rest b2 h.2)

theorem farChk_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) :
    ∀ (nodes : List (ℚ × ℚ)) (a : ℚ), farChk nodes a = true → 107 / 100 ≤ a → lastB nodes a ≤ 2 →
      ∀ (C al : ℚ) (t r : ℝ), 20 ≤ t → (a : ℝ) ≤ r → r < (lastB nodes a : ℝ) →
        w2D (r * t) t ≤ w2StepAux nodes a C al r
  | [], a, _, _, _, C, al, t, r, ht, har, hrl => by
      simp only [lastB] at hrl
      linarith
  | (b, v) :: rest, a, h, ha, hl, C, al, t, r, ht, har, hrl => by
      simp only [farChk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hv⟩, hrest⟩ := h
      simp only [lastB] at hl hrl
      by_cases hrb : r < (b : ℝ)
      · simp only [w2StepAux, if_pos hrb]
        have hr2 : r ≤ 2 := by
          have : (b : ℝ) ≤ (lastB rest b : ℝ) := by exact_mod_cast lastB_ge rest b hrest
          have h2 : (lastB rest b : ℝ) ≤ 2 := by exact_mod_cast hl
          linarith
        exact (far_bound hthL hbr hlev ha ht har hr2).trans (by exact_mod_cast hv)
      · simp only [w2StepAux, if_neg hrb]
        have hb : (107 / 100 : ℚ) ≤ b := by linarith
        exact farChk_ok hthL hbr hlev rest b hrest hb hl C al t r ht (not_lt.1 hrb) hrl

end R1W

-- ===== NEW (t21): hD0 =====
namespace R1W

/-- rational upper bound of `exp (-(20 (a-1)))` (`a ≥ 1`): `1 / Σ_{k ≤ 12} (20 (a-1))^k / k!`. -/
def Eb (a : ℚ) : ℚ := 1 / ∑ k ∈ Finset.range 13, (20 * (a - 1)) ^ k / (k.factorial : ℚ)

theorem exp_le_Eb {a : ℚ} (ha : 1 ≤ a) {r : ℝ} (hr : (a : ℝ) ≤ r) :
    Real.exp (-(20 * (r - 1))) ≤ (Eb a : ℝ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hy : (0 : ℝ) ≤ 20 * ((a : ℝ) - 1) := by linarith
  have hS := Real.sum_le_exp_of_nonneg hy 13
  have hpos : (0 : ℝ) < ∑ i ∈ Finset.range 13, (20 * ((a : ℝ) - 1)) ^ i / (i.factorial : ℝ) := by
    apply Finset.sum_pos'
    · intro i _
      positivity
    · exact ⟨0, by simp, by simp⟩
  have h1 : Real.exp (-(20 * (r - 1))) ≤ Real.exp (-(20 * ((a : ℝ) - 1))) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(20 * ((a : ℝ) - 1))) = (Real.exp (20 * ((a : ℝ) - 1)))⁻¹ := by
    rw [Real.exp_neg]
  have h3 : ((∑ i ∈ Finset.range 13, (20 * ((a : ℝ) - 1)) ^ i / (i.factorial : ℝ)))⁻¹ ≥
      (Real.exp (20 * ((a : ℝ) - 1)))⁻¹ := inv_anti₀ hpos hS
  have h4 : (Eb a : ℝ) = ((∑ i ∈ Finset.range 13, (20 * ((a : ℝ) - 1)) ^ i / (i.factorial : ℝ)))⁻¹ := by
    simp only [Eb]
    push_cast
    simp
  rw [h4]
  linarith

def farChk2 : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, v) :: rest, a => decide (a < b ∧ farVal a + 3 / 100 * Eb a ≤ v) && farChk2 rest b

theorem lastB_ge2 : ∀ (rest : List (ℚ × ℚ)) (b : ℚ), farChk2 rest b = true → b ≤ lastB rest b
  | [], b, _ => by simp [lastB]
  | (b2, v) :: rest, b, h => by
      simp only [farChk2, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [lastB]
      exact le_trans h.1.1.le (lastB_ge2 rest b2 h.2)

theorem farChk2_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) :
    ∀ (nodes : List (ℚ × ℚ)) (a : ℚ), farChk2 nodes a = true → 107 / 100 ≤ a → lastB nodes a ≤ 2 →
      ∀ (C al : ℚ) (r : ℝ), (a : ℝ) ≤ r → r < (lastB nodes a : ℝ) →
        (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ w2StepAux nodes a C al r) ∧
        w2D (r * 20) 20 ≤ w2StepAux nodes a C al r - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, _, _, C, al, r, har, hrl => by
      simp only [lastB] at hrl
      linarith
  | (b, v) :: rest, a, h, ha, hl, C, al, r, har, hrl => by
      simp only [farChk2, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hab, hv⟩, hrest⟩ := h
      simp only [lastB] at hl hrl
      by_cases hrb : r < (b : ℝ)
      · simp only [w2StepAux, if_pos hrb]
        have hr2 : r ≤ 2 := by
          have : (b : ℝ) ≤ (lastB rest b : ℝ) := by exact_mod_cast lastB_ge2 rest b hrest
          have h2 : (lastB rest b : ℝ) ≤ 2 := by exact_mod_cast hl
          linarith
        have ha1 : (1 : ℚ) ≤ a := by linarith
        have hE := exp_le_Eb ha1 har
        have hv'' : (farVal a : ℝ) + 3 / 100 * (Eb a : ℝ) ≤ (v : ℝ) := by
          have := (Rat.cast_le (K := ℝ)).2 hv
          push_cast at this
          exact this
        refine ⟨fun t ht => ?_, ?_⟩
        · have hEa : (0 : ℝ) < (Eb a : ℝ) :=
            lt_of_lt_of_le (Real.exp_pos _) (exp_le_Eb ha1 (le_refl _))
          exact (far_bound hthL hbr hlev ha ht har hr2).trans (by linarith)
        · exact (far_bound hthL hbr hlev ha (le_refl (20 : ℝ)) har hr2).trans (by linarith)
      · simp only [w2StepAux, if_neg hrb]
        have hb : (107 / 100 : ℚ) ≤ b := by linarith
        exact farChk2_ok hthL hbr hlev rest b hrest hb hl C al r (not_lt.1 hrb) hrl

def farRawD : List (ℕ × ℕ) := [(215, 84648), (216, 83676), (217, 82720), (218, 81778), (219, 80850), (220, 79936), (221, 79034), (222, 78145), (223, 77268), (224, 76401), (225, 75546), (226, 74701), (227, 73866), (228, 73041), (229, 72226), (230, 71419), (231, 70621), (232, 69832), (233, 69052), (234, 68279), (235, 67515), (236, 66758), (237, 66009), (238, 65267), (239, 64532), (240, 63805), (241, 63084), (242, 62370), (243, 61663), (244, 60962), (245, 60268), (246, 59579), (247, 58898), (248, 58222), (249, 57552), (250, 56888), (251, 56229), (252, 55577), (253, 54930), (254, 54288), (255, 53652), (256, 53021), (257, 52396), (258, 51775), (259, 51160), (260, 50550), (261, 49945), (262, 49345), (263, 48749), (264, 48159), (265, 47573), (266, 46991), (267, 46415), (268, 45843), (269, 45275), (270, 44712), (271, 44153), (272, 43599), (273, 43048), (274, 42502), (275, 41961), (276, 41423), (277, 40889), (278, 40360), (279, 39834), (280, 39312), (281, 38795), (282, 38281), (283, 37771), (284, 37264), (285, 36762), (286, 36263), (287, 35767), (288, 35275), (289, 34787), (290, 34303), (291, 33821), (292, 33344), (293, 32869), (294, 32398), (295, 31931), (296, 31466), (297, 31005), (298, 30547), (299, 30093), (300, 29641), (301, 29193), (302, 28747), (303, 28305), (304, 27866), (305, 27430), (306, 26997), (307, 26566), (308, 26139), (309, 25714), (310, 25293), (311, 24874), (312, 24458), (313, 24045), (314, 23634), (315, 23226), (316, 22821), (317, 22419), (318, 22019), (319, 21621), (320, 21227), (321, 20835), (322, 20445), (323, 20058), (324, 19673), (325, 19291), (326, 18912), (327, 18534), (328, 18159), (329, 17787), (330, 17417), (331, 17049), (332, 16683), (333, 16320), (334, 15959), (335, 15600), (336, 15243), (337, 14889), (338, 14537), (339, 14187), (340, 13839), (341, 13493), (342, 13149), (343, 12808), (344, 12468), (345, 12130), (346, 11795), (347, 11461), (348, 11130), (349, 10800), (350, 10473), (351, 10147), (352, 9823), (353, 9501), (354, 9181), (355, 8863), (356, 8547), (357, 8232), (358, 7920), (359, 7609), (360, 7300), (361, 6993)]

def farNodesD : List (ℚ × ℚ) := farRawD.map (fun p => ((p.1 : ℚ) / 200, (p.2 : ℚ) / 100000))

/-- the nodes of `f` on `[1, 1.805)`. -/
def nodes20d : List (ℚ × ℚ) := (41 / 40, 872 / 1000) :: (107 / 100, 86 / 100) :: farNodesD

theorem far2_ok : farChk2 farNodesD (107 / 100) = true := by decide +kernel
theorem lastB_farD : lastB farNodesD (107 / 100) = 361 / 200 := by decide +kernel
theorem regVal20 : regVal 20 20 (673 / 25000) ≤ 8411 / 10000 := by decide +kernel
theorem lvOK20 : lvOK 20 (673 / 25000) = true := by decide +kernel

end R1W

def regs20 : List (ℚ × ℚ) := [(25, (673 / 25000)), (30, (1317 / 50000)), (40, (2591 / 100000)), (60, (2509 / 100000)), (100, (471 / 20000)), (200, (83 / 4000)), (5000, (1543 / 100000))]

namespace R1W

theorem regs_ok : regChk regs20 20 (7 / 100000) (86 / 100) = true := by decide +kernel

/-- both windows, `r < 1.805`: the conjunction of `hD` (`t ≥ 20`) and `hD0` (`t = 20`, `kappa = 3/100`). -/
theorem w20_hD_hD0 (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK) (C al : ℚ) :
    ∀ r : ℝ, 1 ≤ r → r < 361 / 200 →
      (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ w2Step nodes20d C al r) ∧
      w2D (r * 20) 20 ≤ w2Step nodes20d C al r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  intro r hr1 hr2
  unfold w2Step nodes20d
  simp only [w2StepAux]
  have hE0 : Real.exp (-(20 * (r - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  by_cases hr : r < ((41 / 40 : ℚ) : ℝ)
  · rw [if_pos hr]
    push_cast at hr ⊢
    refine ⟨fun t ht => ?_, ?_⟩
    · have := regChk_ok hthL hbr hlev regs20 20 _ (86 / 100) regs_ok (by norm_num) t r
        (by exact_mod_cast ht) hr1 (by linarith)
      have h2 : (86 / 100 : ℝ) ≤ 872 / 1000 := by norm_num
      push_cast at this
      linarith
    · obtain ⟨he, hU⟩ := hU_of hlev lvOK20
      have := reg_bound hthL hbr hlev (T1 := 20) (T2 := 20) (e := 673 / 25000) (by norm_num) lvOK20
        (t := 20) (r := r) (by norm_num) (by norm_num) hr1 (by linarith)
      have h3 : ((regVal 20 20 (673 / 25000) : ℚ) : ℝ) ≤ 8411 / 10000 := by have := (Rat.cast_le (K := ℝ)).2 regVal20; push_cast at this; exact this
      linarith
  · rw [if_neg hr]
    by_cases hr' : r < ((107 / 100 : ℚ) : ℝ)
    · rw [if_pos hr']
      push_cast at hr hr' ⊢
      refine ⟨fun t ht => ?_, ?_⟩
      · have := regChk_ok hthL hbr hlev regs20 20 _ (86 / 100) regs_ok (by norm_num) t r
          (by exact_mod_cast ht) hr1 (by linarith)
        push_cast at this
        exact this
      · have := reg_bound hthL hbr hlev (T1 := 20) (T2 := 20) (e := 673 / 25000) (by norm_num) lvOK20
          (t := 20) (r := r) (by norm_num) (by norm_num) hr1 (by linarith)
        have h3 : ((regVal 20 20 (673 / 25000) : ℚ) : ℝ) ≤ 8411 / 10000 := by have := (Rat.cast_le (K := ℝ)).2 regVal20; push_cast at this; exact this
        -- exp (-(20 (r-1))) ≤ exp (-1/2) ≤ 6076/10000
        have hS := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 4
        have hS' : (1 : ℝ) + 1 / 2 + 1 / 8 + 1 / 48 ≤ Real.exp (1 / 2) := by
          norm_num [Finset.sum_range_succ, Nat.factorial] at hS
          linarith
        have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
        have h4 : Real.exp (-(20 * (r - 1))) ≤ Real.exp (-(1 / 2)) :=
          Real.exp_le_exp.2 (by linarith)
        have h5 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
          rw [← Real.exp_add]; simp
        have h6 : Real.exp (-(1 / 2)) ≤ 6076 / 10000 := by
          have hn : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
          nlinarith
        linarith
    · rw [if_neg hr']
      have hl := lastB_farD
      have ha : (107 / 100 : ℝ) ≤ r := by push_cast at hr'; linarith
      have := farChk2_ok hthL hbr hlev farNodesD (107 / 100) far2_ok (by norm_num)
        (by rw [hl]; norm_num) C al r (by push_cast at hr' ⊢; linarith)
        (by rw [hl]; push_cast; linarith)
      exact this

end R1W

/-! ## The premises from the library -/

theorem thetaL_lib : R1W.ThetaL := fun _ hx => ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hx

theorem levelsOK_lib : R1W.LevelsOK := by
  intro p hp x hx
  simp only [R1W.levels, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := ThetaSharp.thetaU_20 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_25 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_30 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_40 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_60 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_100 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_200 x (by simpa using hx)
    simpa using this
  · have := ThetaSharp.thetaU_5000 x (by simpa using hx)
    simpa using this

/-- `hD` for `f = w2Step R1W.nodes20d C al`, `t ≥ 20`, `1 ≤ r ≤ 1.8`; NO premises. -/
theorem w20_hD_final (C al : ℚ) :
    ∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ 18 / 10 → w2D (r * t) t ≤ w2Step R1W.nodes20d C al r :=
  fun t ht r h1 h2 =>
    (R1W.w20_hD_hD0 thetaL_lib LibBridge.hbr levelsOK_lib C al r h1 (by linarith)).1 t ht

/-- `hD0` of `w2_close` (`t0 = 20`, `kappa = 3/100`) for the same `f`, `1 ≤ r ≤ 1.8`; NO premises. -/
theorem w20_hD0_final (C al : ℚ) :
    ∀ r : ℝ, 1 ≤ r → r ≤ 18 / 10 →
      w2D (r * 20) 20 ≤ w2Step R1W.nodes20d C al r - 3 / 100 * Real.exp (-(20 * (r - 1))) :=
  fun r h1 h2 => (R1W.w20_hD_hD0 thetaL_lib LibBridge.hbr levelsOK_lib C al r h1 (by linarith)).2

theorem w20_hD_d0 (C al : ℚ) :
    (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ 18 / 10 → w2D (r * t) t ≤ w2Step R1W.nodes20d C al r) ∧
    (∀ r : ℝ, 1 ≤ r → r ≤ 18 / 10 →
      w2D (r * 20) 20 ≤ w2Step R1W.nodes20d C al r - 3 / 100 * Real.exp (-(20 * (r - 1)))) :=
  ⟨w20_hD_final C al, w20_hD0_final C al⟩

-- ===== copied from parts/t97/WayTwoWindowThree.lean (t6), then new =====
namespace WayTwoPrimeWindow
open Chebyshev
theorem wp_sum_log_div_eq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∑ p ∈ pw x y, Real.log p / p =
      θ y / y - θ x / x + ∫ u in x..y, θ u / u ^ 2 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hθ : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  let f : ℝ → ℝ := fun t => t⁻¹
  have hdiff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t := by
    intro t ht
    have : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    exact differentiableAt_inv this
  have hderiv : ∀ t ∈ Set.Icc x y, deriv f t = -(t ^ 2)⁻¹ := by
    intro t ht
    have : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    exact deriv_inv
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc x y) := by
    have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc x y) := by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
      intro t ht
      have : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
      exact pow_ne_zero 2 this
    exact (hc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c hx.le hxy hdiff hint
  have hsum : ∑ p ∈ pw x y, Real.log p / p = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, f k * c k := by
    unfold pw
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp [c, f, hk, div_eq_inv_mul]
    · simp [c, hk]
  rw [hsum, h]
  simp only [hθ, f]
  have hI : ∫ t in Set.Ioc x y, deriv f t * θ t = -∫ u in x..y, θ u / u ^ 2 := by
    rw [intervalIntegral.integral_of_le hxy, ← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have := hderiv t ⟨ht.1.le, ht.2⟩
    simp only [this]
    ring
  rw [hI]
  ring

/-- `θ(u)/u^2` is interval integrable on `[x,y]` (θ monotone). -/
theorem wp_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun u => θ u / u ^ 2) MeasureTheory.volume x y := by
  have h1 : IntervalIntegrable θ MeasureTheory.volume x y := theta_mono.intervalIntegrable
  have h2 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc x y) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    have : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    exact pow_ne_zero 2 this
  have := h1.mul_continuousOn h2
  refine this.congr ?_
  intro u _
  simp [div_eq_mul_inv]

theorem wp_integral_bounds {x y A1 A2 : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    A1 * Real.log (y / x) ≤ ∫ u in x..y, θ u / u ^ 2 ∧
      ∫ u in x..y, θ u / u ^ 2 ≤ A2 * Real.log (y / x) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : ∫ u in x..y, A1 * u⁻¹ = A1 * Real.log (y / x) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx hy]
  have hlog2 : ∫ u in x..y, A2 * u⁻¹ = A2 * Real.log (y / x) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx hy]
  have hcont : ∀ A : ℝ, IntervalIntegrable (fun u : ℝ => A * u⁻¹) MeasureTheory.volume x y := by
    intro A
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    exact (lt_of_lt_of_le hx ht.1).ne'
  have hI := wp_integrable hx hxy
  constructor
  · rw [← hlog]
    apply intervalIntegral.integral_mono_on hxy (hcont A1) hI
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    have := (hθ u hu.1 hu.2).1
    rw [le_div_iff₀ (by positivity)]
    calc A1 * u⁻¹ * u ^ 2 = A1 * u := by field_simp
      _ ≤ θ u := this
  · rw [← hlog2]
    apply intervalIntegral.integral_mono_on hxy hI (hcont A2)
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    have := (hθ u hu.1 hu.2).2
    rw [div_le_iff₀ (by positivity)]
    calc θ u ≤ A2 * u := this
      _ = A2 * u⁻¹ * u ^ 2 := by field_simp

/-- (a), window `(x, y]`. -/
theorem wp_log_bounds {x y A1 A2 : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    A1 * Real.log (y / x) - (A2 - A1) ≤ ∑ p ∈ pw x y, Real.log p / p ∧
      ∑ p ∈ pw x y, Real.log p / p ≤ A2 * Real.log (y / x) + (A2 - A1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have e := wp_sum_log_div_eq hx hxy
  have hb := wp_integral_bounds hx hxy hθ
  have h1 := hθ y hxy le_rfl
  have h2 := hθ x le_rfl hxy
  have q1 : A1 ≤ θ y / y := by rw [le_div_iff₀ hy]; linarith [h1.1]
  have q2 : θ y / y ≤ A2 := by rw [div_le_iff₀ hy]; linarith [h1.2]
  have q3 : A1 ≤ θ x / x := by rw [le_div_iff₀ hx]; linarith [h2.1]
  have q4 : θ x / x ≤ A2 := by rw [div_le_iff₀ hx]; linarith [h2.2]
  rw [e]
  constructor <;> linarith [hb.1, hb.2]

theorem wp_log_upper {x y A1 A2 : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw x y, Real.log p / p ≤ A2 * Real.log (y / x) + (A2 - A1) :=
  (wp_log_bounds hx hxy hθ).2

theorem wp_log_lower {x y A1 A2 : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    A1 * Real.log (y / x) - (A2 - A1) ≤ ∑ p ∈ pw x y, Real.log p / p :=
  (wp_log_bounds hx hxy hθ).1

/-- sum of 1/p vs sum of log p / p. -/
theorem wp_inv_le_log {x y : ℝ} (hx : 1 < x) :
    ∑ p ∈ pw x y, (1 : ℝ) / p ≤ (∑ p ∈ pw x y, Real.log p / p) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨h1, _, _⟩ := mem_pw (by linarith : (0:ℝ) ≤ x) hp
  have hp0 : (0 : ℝ) < p := by linarith
  have : Real.log x ≤ Real.log p := Real.log_le_log (by linarith) h1.le
  rw [div_div, le_div_iff₀ (by positivity)]
  field_simp
  exact this

theorem wp_log_le_inv {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (∑ p ∈ pw x y, Real.log p / p) / Real.log y ≤ ∑ p ∈ pw x y, (1 : ℝ) / p := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hly : 0 < Real.log y := Real.log_pos hy
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨h1, h2, _⟩ := mem_pw (by linarith : (0:ℝ) ≤ x) hp
  have hp0 : (0 : ℝ) < p := by linarith
  have : Real.log p ≤ Real.log y := Real.log_le_log hp0 h2
  rw [div_div, div_le_div_iff₀ (by positivity) hp0]
  nlinarith [mul_le_mul_of_nonneg_right this hp0.le]

/-- (b), window `(x, y]`. -/
theorem wp_inv_upper {x y A1 A2 : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw x y, (1 : ℝ) / p ≤ (A2 * Real.log (y / x) + (A2 - A1)) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  refine (wp_inv_le_log hx).trans ?_
  exact div_le_div_of_nonneg_right (wp_log_upper (by linarith) hxy hθ) hlx.le

theorem wp_inv_lower {x y A1 A2 : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    (A1 * Real.log (y / x) - (A2 - A1)) / Real.log y ≤ ∑ p ∈ pw x y, (1 : ℝ) / p := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hly : 0 < Real.log y := Real.log_pos hy
  refine le_trans ?_ (wp_log_le_inv hx hxy)
  exact div_le_div_of_nonneg_right (wp_log_lower (by linarith) hxy hθ) hly.le

/-- primes `exp t < p ≤ exp z`. -/
theorem wp_tail_upper {t z A1 A2 : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hθ : ∀ u : ℝ, Real.exp t ≤ u → u ≤ Real.exp z → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw (Real.exp t) (Real.exp z), (1 : ℝ) / p ≤ (A2 * (z - t) + (A2 - A1)) / t := by
  have hx : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have h := wp_inv_upper hx (Real.exp_le_exp.2 htz) hθ
  rwa [← Real.exp_sub, Real.log_exp, Real.log_exp] at h

theorem wp_tail_lower {t z A1 A2 : ℝ} (ht : 0 < t) (htz : t ≤ z)
    (hθ : ∀ u : ℝ, Real.exp t ≤ u → u ≤ Real.exp z → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    (A1 * (z - t) - (A2 - A1)) / z ≤ ∑ p ∈ pw (Real.exp t) (Real.exp z), (1 : ℝ) / p := by
  have hx : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have h := wp_inv_lower hx (Real.exp_le_exp.2 htz) hθ
  rwa [← Real.exp_sub, Real.log_exp, Real.log_exp] at h

/-- Prime part of the window of `H (exp t) (exp z)` (`m` with `exp z < 4 m`, `m ≤ exp z`, all prime factors
`> exp t`; a prime `m` has `exp t < m`).  `s = max t (z - log 4)`; theta bounds on `[exp s, exp z]`.
Any set `S` of such primes obeys the upper bound; a set containing all of them obeys the lower bound. -/
theorem wp_Hprimes_sub {t z A1 A2 : ℝ} (hs0 : 0 < max t (z - Real.log 4))
    (hsz : max t (z - Real.log 4) ≤ z)
    (hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ θ u ∧ θ u ≤ A2 * u)
    (S : Finset ℕ)
    (hS : ∀ m ∈ S, m.Prime ∧ Real.exp z < 4 * (m : ℝ) ∧ (m : ℝ) ≤ Real.exp z ∧ Real.exp t < m) :
    ∑ m ∈ S, (1 : ℝ) / m ≤
      (A2 * (z - max t (z - Real.log 4)) + (A2 - A1)) / max t (z - Real.log 4) := by
  refine le_trans ?_ (wp_tail_upper hs0 hsz hθ)
  have hz : 0 ≤ Real.exp (max t (z - Real.log 4)) := (Real.exp_pos _).le
  have hz4 : 0 ≤ Real.exp z := (Real.exp_pos _).le
  have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hsub : S ⊆ pw (Real.exp (max t (z - Real.log 4))) (Real.exp z) := by
    intro m hm
    obtain ⟨hp, h4, hle, ht⟩ := hS m hm
    unfold pw
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, (Nat.le_floor_iff hz4).2 hle⟩, hp⟩
    rw [Nat.floor_lt hz, Real.exp_monotone.map_max]
    exact max_lt ht (by rw [e4]; linarith)
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro i _ _
  positivity

theorem wp_Hprimes_sup {t z A1 A2 : ℝ} (hs0 : 0 < max t (z - Real.log 4))
    (hsz : max t (z - Real.log 4) ≤ z)
    (hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ θ u ∧ θ u ≤ A2 * u)
    (S : Finset ℕ)
    (hS : ∀ p : ℕ, p.Prime → Real.exp z < 4 * (p : ℝ) → (p : ℝ) ≤ Real.exp z → Real.exp t < p → p ∈ S) :
    (A1 * (z - max t (z - Real.log 4)) - (A2 - A1)) / z ≤ ∑ m ∈ S, (1 : ℝ) / m := by
  refine le_trans (wp_tail_lower hs0 hsz hθ) ?_
  have hz4 : 0 ≤ Real.exp z := (Real.exp_pos _).le
  have hz : 0 ≤ Real.exp (max t (z - Real.log 4)) := (Real.exp_pos _).le
  have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have hsub : pw (Real.exp (max t (z - Real.log 4))) (Real.exp z) ⊆ S := by
    intro m hm
    obtain ⟨h1, h2, hp⟩ := mem_pw hz hm
    rw [Real.exp_monotone.map_max, max_lt_iff, e4] at h1
    exact hS m hp (by linarith [h1.2]) h2 h1.1
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro i _ _
  positivity

end WayTwoPrimeWindow

section WayTwoBuchstab
open Finset

noncomputable section
open Classical

lemma wb_half (p q : ℕ) : ((p : ℝ) - 1 / 2 < q) ↔ p ≤ q := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · intro h
    have : (p : ℝ) ≤ q := by exact_mod_cast h
    linarith

/-- `rough (p - 1/2)` means all prime factors are `≥ p`. -/
lemma wb_rough_iff (p : ℕ) (m : ℕ) :
    rough ((p : ℝ) - 1 / 2) m ↔ ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q := by
  constructor
  · intro h q hq hqm
    have := h q hq hqm
    by_contra hlt
    push Not at hlt
    have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · intro h q hq hqm
    have := h q hq hqm
    have : (p : ℝ) ≤ q := by exact_mod_cast this
    linarith

lemma wb_minFac (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) :
    (p * m).minFac = p := by
  have hpm : p * m ≠ 1 := by
    intro h1
    exact hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
  have hq : (p * m).minFac.Prime := Nat.minFac_prime hpm
  have hle : (p * m).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  rcases (Nat.Prime.dvd_mul hq).1 (Nat.minFac_dvd (p * m)) with h1 | h1
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).1 h1
  · exact le_antisymm hle (h _ hq h1)

theorem wb_decomp (T x : ℝ) (hT : 0 ≤ T) (hx : 0 ≤ x) :
    H T x = (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (x / p) := by
  unfold H
  set F := (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m) with hF
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun m : ℕ => m.Prime) (fun m => (1 : ℝ) / m)
  rw [← hsplit]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h2, hm⟩, h4, hr⟩, hp⟩
      exact ⟨⟨h2, hm⟩, hp, hr m hp dvd_rfl, h4⟩
    · rintro ⟨⟨h2, hm⟩, hp, hTm, h4⟩
      exact ⟨⟨⟨h2, hm⟩, h4, fun q hq hqm => by
        have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hqm
        rw [this]; exact hTm⟩, hp⟩
  · -- composite part
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_ ?_
    · rintro ⟨p, m'⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz
      obtain ⟨⟨⟨hp2, hpx⟩, hpp, hTp, hpp2⟩, ⟨hm2, hm'x⟩, h4, hr⟩ := hz
      have hr' := (wb_rough_iff p m').1 hr
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hmx : (m' : ℝ) ≤ x / p := le_trans (by exact_mod_cast hm'x) (Nat.floor_le (div_nonneg hx hp0.le))
      have h4' : x < 4 * (m' : ℝ) * p := by
        rw [div_lt_iff₀ hp0] at h4; exact h4
      have hpm : ((p * m' : ℕ) : ℝ) = p * m' := Nat.cast_mul _ _
      simp only [Finset.mem_filter, Finset.mem_Icc, hF]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · nlinarith
      · apply Nat.le_floor
        rw [hpm]
        have := (le_div_iff₀ hp0).1 hmx
        linarith
      · rw [hpm]; linarith
      · intro q hq hqm
        rcases (Nat.Prime.dvd_mul hq).1 hqm with h1 | h1
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 h1]; exact hTp
        · have := hr' q hq h1
          have : (p : ℝ) ≤ q := by exact_mod_cast this
          linarith
      · intro hpr
        have := (Nat.not_prime_mul (by omega : p ≠ 1) (by omega : m' ≠ 1))
        exact this hpr
    · rintro ⟨p, m'⟩ hz ⟨p', m''⟩ hz' heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz hz'
      obtain ⟨⟨⟨hp2, hpx⟩, hpp, hTp, hpp2⟩, ⟨hm2, hm'x⟩, h4, hr⟩ := hz
      obtain ⟨⟨⟨hq2, hqx⟩, hqp, hTq, hqq2⟩, ⟨hn2, hn'x⟩, h4', hr2⟩ := hz'
      simp only at heq
      have e1 := wb_minFac p m' hpp (by omega) ((wb_rough_iff p m').1 hr)
      have e2 := wb_minFac p' m'' hqp (by omega) ((wb_rough_iff p' m'').1 hr2)
      have hpp' : p = p' := by rw [← e1, ← e2, heq]
      subst hpp'
      have : m' = m'' := Nat.eq_of_mul_eq_mul_left hpp.pos heq
      subst this; rfl
    · intro m hm
      simp only [hF, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨⟨hm2, hmx⟩, h4, hr⟩, hnp⟩ := hm
      have hm0 : 0 < m := by omega
      have hm1 : m ≠ 1 := by omega
      set p := m.minFac with hpdef
      have hpp : p.Prime := Nat.minFac_prime hm1
      have hpd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨m', hm'⟩ := hpd
      have hsq : p * p ≤ m := by
        have := Nat.minFac_sq_le_self hm0 hnp
        rw [hpdef, ← pow_two]; exact this
      have hp2 := hpp.two_le
      have hm'0 : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h] at hm'; omega
        · exact h
      have hpm' : p ≤ m' := by
        by_contra hlt
        push Not at hlt
        have : p * m' < p * p := Nat.mul_lt_mul_of_pos_left hlt hpp.pos
        omega
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hmR : (m : ℝ) = p * m' := by rw [hm']; push_cast; ring
      have hmxR : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hmx) (Nat.floor_le hx)
      have hTp : T < p := hr p hpp (Nat.minFac_dvd m)
      refine ⟨⟨p, m'⟩, ?_, hm'.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hp2, ?_⟩, hpp, hTp, ?_⟩, ⟨by omega, ?_⟩, ?_, ?_⟩
      · exact le_trans hsq hmx |> fun h => le_trans (Nat.le_mul_self p) h
      · have : ((p * p : ℕ) : ℝ) ≤ m := by exact_mod_cast hsq
        push_cast at this; linarith
      · apply Nat.le_floor
        rw [le_div_iff₀ hp0]
        nlinarith
      · rw [div_lt_iff₀ hp0]
        have := h4
        rw [hmR] at this
        linarith
      · rw [wb_rough_iff]
        intro q hq hqm
        have : q ∣ m := by rw [hm']; exact Dvd.dvd.mul_left hqm p
        exact Nat.minFac_le_of_dvd hq.two_le this
    · rintro ⟨p, m'⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hz
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hz.1.2.1.pos
      have hm0 : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
      simp only [Nat.cast_mul]
      field_simp

theorem wb_prime_only (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T ^ 2) :
    H T x = ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p := by
  rw [wb_decomp T x (by linarith) hx]
  have : (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    rintro p _ ⟨_, hTp, hpp⟩
    nlinarith
  rw [this]; simp

theorem wb_two_layer (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T ^ 3) :
    H T x = (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ x / p < 4 * (q : ℝ)), (1 : ℝ) / q := by
  rw [wb_decomp T x (by linarith) hx]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨hp2, _⟩, hpp, hTp, _⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hxp : 0 ≤ x / p := div_nonneg hx hp0.le
  congr 1
  have hlt : x / p < (p : ℝ) * p := by
    rw [div_lt_iff₀ hp0]
    have h1 : T ^ 3 < (p : ℝ) ^ 3 := by
      apply pow_lt_pow_left₀ hTp (by linarith) (by norm_num)
    nlinarith
  rw [wb_decomp _ _ (by have : (2:ℝ) ≤ p := by exact_mod_cast hp2
                        linarith) hxp]
  have : (Finset.Icc 2 ⌊x / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ ((p : ℝ) - 1 / 2) < (q : ℝ) ∧ (q : ℝ) * q ≤ x / p) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    rintro q _ ⟨_, hq, hqq⟩
    have : p ≤ q := by
      by_contra hlt'
      push Not at hlt'
      have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt'
      linarith
    have : (p : ℝ) ≤ q := by exact_mod_cast this
    nlinarith
  rw [this, Finset.sum_empty, add_zero]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  simp only [wb_half]

end
end WayTwoBuchstab

theorem wp_delta_nonneg {A1 A2 y0 : ℝ}
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    0 ≤ A2 - A1 := by
  have h := hth (max y0 1) (le_max_left _ _)
  have hp : 0 < max y0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : A1 * max y0 1 ≤ A2 * max y0 1 := h.1.trans h.2
  nlinarith

namespace WayTwoPrimeWindow
open Chebyshev

-- copied from parts/WayTwoPrimeWindow.lean (t42)
/-- (b), `y = k x`. -/
theorem wp_inv_upper_k {x k A1 A2 : ℝ} (hx : 1 < x) (hk : 1 < k)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ k * x → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw x (k * x), (1 : ℝ) / p ≤ (A2 * Real.log k + (A2 - A1)) / Real.log x := by
  have := wp_inv_upper (A1 := A1) (A2 := A2) hx (by nlinarith : x ≤ k * x) hθ
  rwa [show k * x / x = k by field_simp] at this

theorem wp_inv_lower_k {x k A1 A2 : ℝ} (hx : 1 < x) (hk : 1 < k)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ k * x → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    (A1 * Real.log k - (A2 - A1)) / Real.log (k * x) ≤ ∑ p ∈ pw x (k * x), (1 : ℝ) / p := by
  have := wp_inv_lower (A1 := A1) (A2 := A2) hx (by nlinarith : x ≤ k * x) hθ
  rwa [show k * x / x = k by field_simp] at this

end WayTwoPrimeWindow

namespace WayTwoPrimeWindow
open Chebyshev

/-- Abel summation with a smooth weight `F`: `∑_{x<p≤y} log p * F p = F y θ y - F x θ x - ∫ F' θ`. -/
theorem wh_abel {x y : ℝ} (F F' : ℝ → ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hF : ∀ u ∈ Set.Icc x y, HasDerivAt F (F' u) u)
    (hF'c : ContinuousOn F' (Set.Icc x y)) :
    ∑ p ∈ pw x y, Real.log p * F p =
      F y * θ y - F x * θ x - ∫ u in x..y, F' u * θ u := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hθ : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, c k = θ t := by
    intro t
    rw [theta_eq_sum_Icc, Finset.sum_filter]
  have hdiff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ F t := fun t ht => (hF t ht).differentiableAt
  have hint : MeasureTheory.IntegrableOn (deriv F) (Set.Icc x y) :=
    (hF'c.integrableOn_Icc).congr_fun (fun t ht => ((hF t ht).deriv).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c hx.le hxy hdiff hint
  have hsum : ∑ p ∈ pw x y, Real.log p * F p = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F k * c k := by
    unfold pw
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp [c, hk, mul_comm]
    · simp [c, hk]
  rw [hsum, h]
  simp only [hθ]
  have hI : ∫ t in Set.Ioc x y, deriv F t * θ t = ∫ u in x..y, F' u * θ u := by
    rw [intervalIntegral.integral_of_le hxy]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [(hF t ⟨ht.1.le, ht.2⟩).deriv]
  rw [hI]

end WayTwoPrimeWindow

namespace WayTwoPrimeWindow
open Chebyshev

theorem wh_sum_bounds {x y A1 A2 : ℝ} (F F' G : ℝ → ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hF : ∀ u ∈ Set.Icc x y, HasDerivAt F (F' u) u)
    (hF'c : ContinuousOn F' (Set.Icc x y))
    (hG : ∀ u ∈ Set.Icc x y, HasDerivAt G (F u) u)
    (hF0 : ∀ u ∈ Set.Icc x y, 0 ≤ F u) (hF'0 : ∀ u ∈ Set.Icc x y, F' u ≤ 0)
    (hθ : ∀ u : ℝ, x ≤ u → u ≤ y → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw x y, Real.log p * F p ≤ (A2 - A1) * (x * F x) + A2 * (G y - G x) ∧
    A1 * (G y - G x) - (A2 - A1) * (x * F x) ≤ ∑ p ∈ pw x y, Real.log p * F p := by
  rw [wh_abel F F' hx hxy hF hF'c]
  have huI : Set.uIcc x y = Set.Icc x y := Set.uIcc_of_le hxy
  have hF'c' : ContinuousOn F' (Set.uIcc x y) := by rw [huI]; exact hF'c
  have hθI : IntervalIntegrable θ MeasureTheory.volume x y := theta_mono.intervalIntegrable
  have h1 : IntervalIntegrable (fun u => θ u * F' u) MeasureTheory.volume x y :=
    hθI.mul_continuousOn hF'c'
  have h1' : IntervalIntegrable (fun u => F' u * θ u) MeasureTheory.volume x y := by
    refine h1.congr ?_
    exact fun u _ => mul_comm _ _
  have hcu : ContinuousOn (fun u : ℝ => F' u * u) (Set.uIcc x y) :=
    hF'c'.mul continuousOn_id
  have h2 : IntervalIntegrable (fun u => F' u * u) MeasureTheory.volume x y :=
    hcu.intervalIntegrable
  have h2' : IntervalIntegrable (fun u => A2 * (F' u * u)) MeasureTheory.volume x y := h2.const_mul A2
  have h2'' : IntervalIntegrable (fun u => A1 * (F' u * u)) MeasureTheory.volume x y := h2.const_mul A1
  -- ∫ F' u * u
  have hQ : ∫ u in x..y, F' u * u = (y * F y - x * F x) - (G y - G x) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => u * F u - G u) (f' := fun u => F' u * u) (a := x) (b := y)
      (fun u hu => by
        rw [huI] at hu
        refine (((hasDerivAt_id' u).mul (hF u hu)).sub (hG u hu)).congr_deriv ?_
        ring) h2
    rw [this]; ring
  have hy : y ∈ Set.Icc x y := ⟨hxy, le_rfl⟩
  have hx' : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
  have hθy := hθ y hxy le_rfl
  have hθx := hθ x le_rfl hxy
  have hFy := hF0 y hy
  have hFx := hF0 x hx'
  constructor
  · have hm : ∫ u in x..y, A2 * (F' u * u) ≤ ∫ u in x..y, F' u * θ u := by
      apply intervalIntegral.integral_mono_on hxy h2' h1'
      intro u hu
      have := (hθ u hu.1 hu.2).2
      have h0 := hF'0 u hu
      nlinarith
    rw [intervalIntegral.integral_const_mul, hQ] at hm
    nlinarith
  · have hm : ∫ u in x..y, F' u * θ u ≤ ∫ u in x..y, A1 * (F' u * u) := by
      apply intervalIntegral.integral_mono_on hxy h1' h2''
      intro u hu
      have := (hθ u hu.1 hu.2).1
      have h0 := hF'0 u hu
      nlinarith
    rw [intervalIntegral.integral_const_mul, hQ] at hm
    nlinarith

end WayTwoPrimeWindow

namespace WayTwoPrimeWindow
open Chebyshev

/-- the weight `F u = c0 / (u log u (w - log u))` has derivative `F'` and the antiderivative `G`. -/
theorem wh_weight_deriv {c0 w u : ℝ} (hu : 0 < u) (hL : 0 < Real.log u) (hw : 0 < w - Real.log u) :
    HasDerivAt (fun v : ℝ => c0 / (v * Real.log v * (w - Real.log v)))
      (-(c0 * (Real.log u * (w - Real.log u) + w - 2 * Real.log u)) /
        (u * Real.log u * (w - Real.log u)) ^ 2) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hg : HasDerivAt (fun v : ℝ => v * Real.log v * (w - Real.log v))
      ((1 * Real.log u + u * u⁻¹) * (w - Real.log u) + u * Real.log u * (0 - u⁻¹)) u :=
    ((hasDerivAt_id' u).mul hlog).mul ((hasDerivAt_const u w).sub hlog)
  have hne : u * Real.log u * (w - Real.log u) ≠ 0 := by positivity
  refine ((hasDerivAt_const u c0).div hg hne).congr_deriv ?_
  field_simp
  ring

theorem wh_antideriv {c0 w u : ℝ} (hu : 0 < u) (hL : 0 < Real.log u) (hw : 0 < w - Real.log u)
    (hw0 : 0 < w) :
    HasDerivAt (fun v : ℝ => c0 / w * (Real.log (Real.log v) - Real.log (w - Real.log v)))
      (c0 / (u * Real.log u * (w - Real.log u))) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have h1 : HasDerivAt (fun v : ℝ => Real.log (Real.log v)) (u⁻¹ / Real.log u) u :=
    hlog.log hL.ne'
  have h2 : HasDerivAt (fun v : ℝ => Real.log (w - Real.log v)) ((0 - u⁻¹) / (w - Real.log u)) u :=
    ((hasDerivAt_const u w).sub hlog).log hw.ne'
  refine ((h1.sub h2).const_mul (c0 / w)).congr_deriv ?_
  field_simp
  ring

end WayTwoPrimeWindow

namespace WayTwoPrimeWindow
open Chebyshev

/-- The two-layer sum with the weight `1/p * c0/(w - log p)` over the primes `exp a < p ≤ exp m`. -/
theorem wh_layer {a m w c0 A1 A2 : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmw : m < w) (hc0 : 0 ≤ c0)
    (hcond : ∀ s : ℝ, a ≤ s → s ≤ m → 0 ≤ s * (w - s) + w - 2 * s)
    (hθ : ∀ u : ℝ, Real.exp a ≤ u → u ≤ Real.exp m → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    ∑ p ∈ pw (Real.exp a) (Real.exp m), (1 / (p : ℝ)) * (c0 / (w - Real.log p)) ≤
        (A2 - A1) * (c0 / (a * (w - a))) +
          A2 * (c0 / w) * Real.log (m * (w - a) / ((w - m) * a)) ∧
    A1 * (c0 / w) * Real.log (m * (w - a) / ((w - m) * a)) - (A2 - A1) * (c0 / (a * (w - a))) ≤
      ∑ p ∈ pw (Real.exp a) (Real.exp m), (1 / (p : ℝ)) * (c0 / (w - Real.log p)) := by
  have hw0 : 0 < w := by linarith
  have hx : 0 < Real.exp a := Real.exp_pos a
  have hxy : Real.exp a ≤ Real.exp m := Real.exp_le_exp.2 ham
  have hmem : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), 0 < u ∧ a ≤ Real.log u ∧ Real.log u ≤ m := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    refine ⟨hu0, ?_, ?_⟩
    · have := Real.log_le_log hx hu.1
      rwa [Real.log_exp] at this
    · have := Real.log_le_log hu0 hu.2
      rwa [Real.log_exp] at this
  let F : ℝ → ℝ := fun v => c0 / (v * Real.log v * (w - Real.log v))
  let F' : ℝ → ℝ := fun u => -(c0 * (Real.log u * (w - Real.log u) + w - 2 * Real.log u)) /
        (u * Real.log u * (w - Real.log u)) ^ 2
  let G : ℝ → ℝ := fun v => c0 / w * (Real.log (Real.log v) - Real.log (w - Real.log v))
  have hF : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), HasDerivAt F (F' u) u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    exact wh_weight_deriv h0 (by linarith) (by linarith)
  have hG : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), HasDerivAt G (F u) u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    exact wh_antideriv h0 (by linarith) (by linarith) hw0
  have hF'c : ContinuousOn F' (Set.Icc (Real.exp a) (Real.exp m)) := by
    have hlog : ContinuousOn Real.log (Set.Icc (Real.exp a) (Real.exp m)) :=
      Real.continuousOn_log.mono (fun u hu => (ne_of_gt (hmem u hu).1))
    have hid : ContinuousOn (fun u : ℝ => u) (Set.Icc (Real.exp a) (Real.exp m)) := continuousOn_id
    have hwl : ContinuousOn (fun u : ℝ => w - Real.log u) (Set.Icc (Real.exp a) (Real.exp m)) :=
      continuousOn_const.sub hlog
    apply ContinuousOn.div
    · exact ((continuousOn_const.mul (((hlog.mul hwl).add continuousOn_const).sub
        (continuousOn_const.mul hlog)))).neg
    · exact ((hid.mul hlog).mul hwl).pow 2
    · intro u hu
      obtain ⟨h0, h1, h2⟩ := hmem u hu
      have hl : 0 < Real.log u := by linarith
      have hwl : 0 < w - Real.log u := by linarith
      exact pow_ne_zero 2 (mul_pos (mul_pos h0 hl) hwl).ne'
  have hF0 : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), 0 ≤ F u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have : 0 < Real.log u := by linarith
    have : 0 < w - Real.log u := by linarith
    simp only [F]
    positivity
  have hF'0 : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), F' u ≤ 0 := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have hc := hcond _ h1 h2
    have : 0 < Real.log u := by linarith
    have : 0 < w - Real.log u := by linarith
    simp only [F']
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have : 0 ≤ c0 * (Real.log u * (w - Real.log u) + w - 2 * Real.log u) := mul_nonneg hc0 hc
    linarith
  obtain ⟨hup, hlo⟩ := wh_sum_bounds (A1 := A1) (A2 := A2) F F' G hx hxy hF hF'c hG hF0 hF'0 hθ
  have hsum : ∑ p ∈ pw (Real.exp a) (Real.exp m), (1 / (p : ℝ)) * (c0 / (w - Real.log p)) =
      ∑ p ∈ pw (Real.exp a) (Real.exp m), Real.log p * F p := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_pw hx.le hp
    have hp1 : 1 < (p : ℝ) := lt_of_le_of_lt (Real.one_le_exp ha.le) h1
    have hp0 : 0 < (p : ℝ) := by linarith
    have hl : 0 < Real.log p := Real.log_pos hp1
    have hlm : Real.log p ≤ m := by
      have := Real.log_le_log hp0 h2
      rwa [Real.log_exp] at this
    have : 0 < w - Real.log p := by linarith
    simp only [F]
    field_simp
  have hxF : Real.exp a * F (Real.exp a) = c0 / (a * (w - a)) := by
    simp only [F, Real.log_exp]
    have : (Real.exp a) ≠ 0 := hx.ne'
    have : w - a ≠ 0 := by linarith
    field_simp
  have hGG : G (Real.exp m) - G (Real.exp a) = c0 / w * Real.log (m * (w - a) / ((w - m) * a)) := by
    simp only [G, Real.log_exp]
    have h1 : 0 < m := by linarith
    have h2 : 0 < w - m := by linarith
    have h3 : 0 < w - a := by linarith
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' h3.ne',
      Real.log_mul h2.ne' ha.ne']
    ring
  rw [hxF, hGG] at hup hlo
  rw [hsum]
  constructor
  · linarith
  · linarith

end WayTwoPrimeWindow

section WayTwoWindowHigh
open Finset WayTwoPrimeWindow

noncomputable section
open Classical

/-- `c0 = A2 log 4 + (A2 - A1)`: the constant of a window `(y/4, y]` of primes. -/
def whC0 (A1 A2 : ℝ) : ℝ := A2 * Real.log 4 + (A2 - A1)

/-- the upper bound for `H (exp t) (exp z)`, `2 t ≤ z ≤ 3 t` (two layers); `w = z - log 4`,
`m = z / 2`. -/
def whBup (A1 A2 t z : ℝ) : ℝ :=
  whC0 A1 A2 / (z - Real.log 4) +
    ((A2 - A1) * (whC0 A1 A2 / (t * (z - Real.log 4 - t))) +
      A2 * (whC0 A1 A2 / (z - Real.log 4)) *
        Real.log (z / 2 * (z - Real.log 4 - t) / ((z - Real.log 4 - z / 2) * t)))

theorem wh_log4_lt : Real.log 4 < 1.3863 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; linarith
/-- three-pair version of `whBup`. -/
def whBup3 (A1 A2 A1p A2p A1i A2i t z : ℝ) : ℝ :=
  whC0 A1p A2p / (z - Real.log 4) +
    ((A2 - A1) * (whC0 A1i A2i / (t * (z - Real.log 4 - t))) +
      A2 * (whC0 A1i A2i / (z - Real.log 4)) *
        Real.log (z / 2 * (z - Real.log 4 - t) / ((z - Real.log 4 - z / 2) * t)))

theorem wh_H_upper3 {t z A1 A2 A1p A2p A1i A2i : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t ≤ z) (hz3 : z ≤ 3 * t)
    (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hthi : ∀ y : ℝ, Real.exp (z / 2 - Real.log 4) ≤ y →
      A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (htho : ∀ y : ℝ, Real.exp t ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    H (Real.exp t) (Real.exp z) ≤ whBup3 A1 A2 A1p A2p A1i A2i t z := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg (y0 := Real.exp t) htho
  have hδi : 0 ≤ A2i - A1i := wp_delta_nonneg (y0 := Real.exp (z / 2 - Real.log 4)) hthi
  have hA2i : 0 ≤ A2i := by
    have hy := Real.exp_pos (z / 2 - Real.log 4)
    have h1 := (hthi _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp (z / 2 - Real.log 4)) :=
      Chebyshev.theta_nonneg _
    by_contra hneg
    push Not at hneg
    nlinarith
  have hc0 : 0 ≤ whC0 A1i A2i := by unfold whC0; positivity
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hexp3 : Real.exp z ≤ Real.exp t ^ 3 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  rw [wb_two_layer _ _ hT1 (Real.exp_pos z).le hexp3]
  unfold whBup3
  have hmax : max t (z - Real.log 4) = z - Real.log 4 := max_eq_right (by linarith)
  -- first layer
  have hS1 : ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p ≤
      whC0 A1p A2p / (z - Real.log 4) := by
    have hs0 : 0 < max t (z - Real.log 4) := by rw [hmax]; linarith
    have hsz : max t (z - Real.log 4) ≤ z := by rw [hmax]; linarith
    have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
        A1p * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2p * u := by
      intro u hu _
      rw [hmax] at hu
      exact hthp u hu
    have := wp_Hprimes_sub hs0 hsz hθ ((Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ))) (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨_, hm2⟩, hp, hT, h4⟩ := hm
      exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 hm2, hT⟩)
    rw [hmax] at this
    unfold whC0
    rw [show z - (z - Real.log 4) = Real.log 4 by ring] at this
    exact this
  -- second layer
  have hw0 : 0 < z - Real.log 4 := by linarith
  have hexpz : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hzt : Real.exp t ≤ Real.exp (z / 2) := Real.exp_le_exp.2 (by linarith)
  have hS2 : ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
      (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q ≤
      ∑ p ∈ pw (Real.exp t) (Real.exp (z / 2)),
        (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
    have hnn : ∀ p ∈ pw (Real.exp t) (Real.exp (z / 2)),
        0 ≤ (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_pw (Real.exp_pos t).le hp
      have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
      have hlp : Real.log p ≤ z / 2 := by
        have := Real.log_le_log hp0 h2
        rwa [Real.log_exp] at this
      have : 0 < (z - Real.log 4) - Real.log p := by linarith
      positivity
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
          (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨⟨hp2, _⟩, hpp, hTp, hpp2⟩ := hp
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
          have hpE : (p : ℝ) ≤ Real.exp (z / 2) := by
            by_contra hlt
            push Not at hlt
            nlinarith [Real.exp_pos (z / 2)]
          have hlp : Real.log p ≤ z / 2 := by
            have := Real.log_le_log hp0 hpE
            rwa [Real.log_exp] at this
          have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
          set y := Real.exp z / p with hy
          have hy0' : 0 < y := by positivity
          have hyE : Real.exp (z / 2) ≤ y := by
            rw [hy, le_div_iff₀ hp0]
            nlinarith [Real.exp_pos (z / 2)]
          have hy4 : Real.exp (z / 2 - Real.log 4) ≤ y / 4 := by
            have e : Real.exp (z / 2 - Real.log 4) = Real.exp (z / 2) / 4 := by
              rw [Real.exp_sub, Real.exp_log (by norm_num)]
            rw [e]; linarith
          have hx1 : 1 < y / 4 := by
            have h4 : (4 : ℝ) < Real.exp t := by
              have := Real.exp_lt_exp.2 (show Real.log 4 < t by linarith)
              rwa [Real.exp_log (by norm_num)] at this
            have : Real.exp t / 4 ≤ y / 4 := by linarith
            linarith
          have hlogy : Real.log (y / 4) = (z - Real.log 4) - Real.log p := by
            rw [Real.log_div hy0'.ne' (by norm_num), hy, Real.log_div (Real.exp_pos z).ne' hp0.ne',
              Real.log_exp]
            ring
          have hinner : ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
              (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q ≤
              whC0 A1i A2i / ((z - Real.log 4) - Real.log p) := by
            have h := wp_inv_upper_k (A1 := A1i) (A2 := A2i) hx1 (by norm_num : (1 : ℝ) < 4)
              (fun u hu _ => hthi u (hy4.trans hu))
            rw [show 4 * (y / 4) = y by ring, hlogy] at h
            refine le_trans ?_ h
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_Icc] at hq
              obtain ⟨⟨hq2, hqy⟩, hqp, _, hq4⟩ := hq
              unfold pw
              rw [Finset.mem_filter, Finset.mem_Ioc]
              refine ⟨⟨?_, ?_⟩, hqp⟩
              · rw [Nat.floor_lt (by positivity)]
                have : y < 4 * (q : ℝ) := hq4
                linarith
              · exact hqy
            · intro i _ _; positivity
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => hnn p hp)
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨⟨hp2, _⟩, hpp, hTp, hpp2⟩ := hp
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
          have hpE : (p : ℝ) ≤ Real.exp (z / 2) := by
            by_contra hlt
            push Not at hlt
            nlinarith [Real.exp_pos (z / 2)]
          unfold pw
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨(Nat.floor_lt (Real.exp_pos t).le).2 hTp, (Nat.le_floor_iff (Real.exp_pos _).le).2 hpE⟩, hpp⟩
  have hL := (wh_layer (a := t) (m := z / 2) (w := z - Real.log 4) (c0 := whC0 A1i A2i)
    (A1 := A1) (A2 := A2) (by linarith) (by linarith) (by linarith) hc0 (by
      intro s hs1 hs2
      nlinarith) (fun u hu1 hu2 => htho u hu1)).1
  linarith

end
end WayTwoWindowHigh

/-! ## upper bound for log by the artanh series -/
theorem log_le_artanh {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2))) := by
  have habs : |u| < 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have h := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h4 := (hasSum_nat_add_iff' 4).mpr h
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun n : ℕ => (2 / 9 * u ^ 9) * (u ^ 2) ^ n) ((2 / 9 * u ^ 9) * (1 - u ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hu2).mul_left _
  have hle : ∀ n : ℕ, (2 : ℝ) * (1 / (2 * ((n + 4 : ℕ) : ℝ) + 1)) * u ^ (2 * (n + 4) + 1) ≤
      (2 / 9 * u ^ 9) * (u ^ 2) ^ n := by
    intro n
    have e : u ^ (2 * (n + 4) + 1) = u ^ 9 * (u ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e]
    have hp : 0 ≤ u ^ 9 * (u ^ 2) ^ n := by positivity
    have : (1 : ℝ) / (2 * ((n + 4 : ℕ) : ℝ) + 1) ≤ 1 / 9 := by
      apply one_div_le_one_div_of_le (by norm_num)
      push_cast; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
    nlinarith
  have hcmp := hasSum_le hle h4 hg
  have hsum : ∑ i ∈ Finset.range 4, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * u ^ (2 * i + 1) =
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum] at hcmp
  have hl : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) := by
    rw [Real.log_div (by linarith) (by linarith)]
  rw [hl]
  have : (2 / 9 * u ^ 9) * (1 - u ^ 2)⁻¹ = 2 * (u ^ 9 / (9 * (1 - u ^ 2))) := by
    have : (1 - u ^ 2) ≠ 0 := by linarith
    field_simp
  linarith

/-- `log x ≤ 2 (u + u³/3 + …)`, `u = (x-1)/(x+1)`, `x ≥ 1`. -/
theorem log_le_logUB {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3 +
      ((x - 1) / (x + 1)) ^ 5 / 5 + ((x - 1) / (x + 1)) ^ 7 / 7 +
      ((x - 1) / (x + 1)) ^ 9 / (9 * (1 - ((x - 1) / (x + 1)) ^ 2))) := by
  have hx1 : 0 < x + 1 := by linarith
  have h0 : 0 ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) hx1.le
  have h1 : (x - 1) / (x + 1) < 1 := by rw [div_lt_one hx1]; linarith
  have := log_le_artanh h0 h1
  have e : (1 + (x - 1) / (x + 1)) / (1 - (x - 1) / (x + 1)) = x := by
    field_simp; ring
  rwa [e] at this

/-- monotonicity chain for the ratio inside the logarithm of `whBup3` (`r ≥ 2`, `t ≥ 20`). -/
theorem lam_le {t r a' b bl bu X : ℝ} (ht : 20 ≤ t) (hr : 2 ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 4)
    (hbl : bl ≤ b) (hbu : b ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) :
    (r * t / 2 * (r * t - b - t)) / ((r * t - b - r * t / 2) * t) ≤ X := by
  have hb0 : 0 < b := by linarith
  have hD : 0 < (r * t - b - r * t / 2) * t := by
    apply mul_pos _ (by linarith); nlinarith
  have hD2 : 0 < r * t / 2 - b := by nlinarith
  have h10 : 0 < 10 * r - b := by linarith
  have h10' : 0 < 10 * a' - b := by linarith
  have h10'' : 0 < 10 * a' - bu := by linarith
  -- step 1
  have s1 : (r * t / 2 * (r * t - b - t)) / ((r * t - b - r * t / 2) * t) ≤
      r / 2 * (20 * (r - 1) - b) / (10 * r - b) := by
    rw [div_le_div_iff₀ hD h10]
    have e : r / 2 * (20 * (r - 1) - b) * ((r * t - b - r * t / 2) * t) -
        r * t / 2 * (r * t - b - t) * (10 * r - b) =
        t * (r / 2) * b * (r / 2 - 1) * (t - 20) := by ring
    have : 0 ≤ t * (r / 2) * b * (r / 2 - 1) * (t - 20) := by
      have : 0 ≤ r / 2 - 1 := by linarith
      have : 0 ≤ t - 20 := by linarith
      positivity
    linarith
  -- step 2
  have s2 : r / 2 * (20 * (r - 1) - b) / (10 * r - b) ≤
      a' / 2 * (20 * a' - 20 - b) / (10 * a' - b) := by
    rw [div_le_div_iff₀ h10 h10']
    have e : a' / 2 * (20 * a' - 20 - b) * (10 * r - b) - r / 2 * (20 * (r - 1) - b) * (10 * a' - b) =
        (a' - r) / 2 * (200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2) := by ring
    have hQ : 0 ≤ 200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2 := by nlinarith
    have : 0 ≤ (a' - r) / 2 * (200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2) :=
      mul_nonneg (by linarith) hQ
    linarith
  -- step 3
  have s3 : a' / 2 * (20 * a' - 20 - b) / (10 * a' - b) ≤
      a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) := by
    apply div_le_div₀ (by nlinarith) (by nlinarith) h10'' (by linarith)
  linarith

/-- algebra of the node bound: `t * whBup3 ≤ …`. -/
theorem mid_sum {t r a a' bl bu A1 A2 A1p A2p A1i A2i X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 4)
    (hA2 : 0 ≤ A2) (hA2p : 0 ≤ A2p) (hA2i : 0 ≤ A2i) (hδp : 0 ≤ A2p - A1p) (hδi : 0 ≤ A2i - A1i)
    (hδo : 0 ≤ A2 - A1)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq) :
    t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) ≤
      (A2p * bu + (A2p - A1p)) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20) := by
  set b := Real.log 4 with hbdef
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hzb : 0 < z - b := by nlinarith
  have hc1 : 0 ≤ A2p * b + (A2p - A1p) := by positivity
  have hc2 : 0 ≤ A2i * b + (A2i - A1i) := by positivity
  have hc1' : A2p * b + (A2p - A1p) ≤ A2p * bu + (A2p - A1p) := by nlinarith
  have hc2' : A2i * b + (A2i - A1i) ≤ A2i * bu + (A2i - A1i) := by nlinarith
  have hP0 : 0 < a - bu / 20 := by linarith
  have hQ0 : 0 < 20 * (a - 1) - bu := by linarith
  -- t / (z - b) ≤ 1 / P0
  have htz : t / (z - b) ≤ 1 / (a - bu / 20) := by
    rw [div_le_div_iff₀ hzb hP0]
    have : t * (a - bu / 20) ≤ 1 * (z - b) := by
      rw [hz]; nlinarith
    linarith
  have hQ : 20 * (a - 1) - bu ≤ z - b - t := by
    have i1 : 0 ≤ (r - a) * t := mul_nonneg (by linarith) ht0.le
    have i2 : 0 ≤ (a - 1) * (t - 20) := mul_nonneg (by linarith) (by linarith)
    have e : z - b - t = (r - a) * t + (a - 1) * (t - 20) + 20 * (a - 1) - b := by rw [hz]; ring
    linarith
  have hzbt : 0 < z - b - t := by linarith
  have hlogle : Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t)) ≤ Lq := by
    have h1 : 0 < z / 2 * (z - b - t) := mul_pos (by nlinarith) hzbt
    have h2 : 0 < (z - b - z / 2) * t := mul_pos (by nlinarith) ht0
    have hpos : 0 < z / 2 * (z - b - t) / ((z - b - z / 2) * t) := div_pos h1 h2
    have hle : z / 2 * (z - b - t) / ((z - b - z / 2) * t) ≤ X :=
      lam_le (t := t) (r := r) (a' := a') (b := b) (bl := bl) (bu := bu) (X := X)
        ht hr2 hra ha3 hbl hbu hbl1 hbu1 hX
    exact (Real.log_le_log hpos hle).trans hL
  have e1 : t * (whC0 A1p A2p / (z - b)) = (A2p * b + (A2p - A1p)) * (t / (z - b)) := by
    simp only [whC0, ← hbdef]; ring
  have T1 : t * (whC0 A1p A2p / (z - b)) ≤ (A2p * bu + (A2p - A1p)) / (a - bu / 20) := by
    rw [e1]
    calc _ ≤ (A2p * bu + (A2p - A1p)) * (t / (z - b)) :=
          mul_le_mul_of_nonneg_right hc1' (div_nonneg ht0.le hzb.le)
      _ ≤ (A2p * bu + (A2p - A1p)) * (1 / (a - bu / 20)) :=
          mul_le_mul_of_nonneg_left htz (by linarith)
      _ = _ := by ring
  have T2 : t * ((A2 - A1) * (whC0 A1i A2i / (t * (z - b - t)))) ≤
      (A2 - A1) * (A2i * bu + (A2i - A1i)) / (20 * (a - 1) - bu) := by
    have e2 : t * ((A2 - A1) * (whC0 A1i A2i / (t * (z - b - t)))) =
        (A2 - A1) * (A2i * b + (A2i - A1i)) / (z - b - t) := by
      simp only [whC0, ← hbdef]; field_simp
    rw [e2]
    calc (A2 - A1) * (A2i * b + (A2i - A1i)) / (z - b - t)
        ≤ (A2 - A1) * (A2i * bu + (A2i - A1i)) / (z - b - t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2' hδo) hzbt.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hδo (by linarith)) hQ0 hQ
  have T3 : t * (A2 * (whC0 A1i A2i / (z - b)) *
      Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t))) ≤
      A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20) := by
    have e3 : t * (A2 * (whC0 A1i A2i / (z - b)) *
        Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t))) =
        (A2 * (A2i * b + (A2i - A1i)) * (t / (z - b))) *
          Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t)) := by
      simp only [whC0, ← hbdef]; ring
    rw [e3]
    have hnn : 0 ≤ A2 * (A2i * b + (A2i - A1i)) * (t / (z - b)) :=
      mul_nonneg (mul_nonneg hA2 hc2) (div_nonneg ht0.le hzb.le)
    calc _ ≤ (A2 * (A2i * b + (A2i - A1i)) * (t / (z - b))) * Lq :=
          mul_le_mul_of_nonneg_left hlogle hnn
      _ ≤ (A2 * (A2i * bu + (A2i - A1i)) * (1 / (a - bu / 20))) * Lq := by
          apply mul_le_mul_of_nonneg_right _ hLq
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc2' hA2) htz (div_nonneg ht0.le hzb.le)
            (mul_nonneg hA2 (by linarith))
      _ = _ := by ring
  unfold whBup3; rw [mul_add]; linarith

/-- the three-pair node bound for `2 ≤ a ≤ r ≤ a' ≤ 3`, all `t ≥ 20`. -/
theorem mid_bound {t r a a' c bl bu A1 A2 A1p A2p A1i A2i sp si X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 3) (hc : 0 < c)
    (hrho : c / t ≤ Real.log 4 * w2rho t) (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp sp ≤ y → A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hsp : sp ≤ 20 * a - 7 / 5)
    (hthi : ∀ y : ℝ, Real.exp si ≤ y → A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (hsi : si ≤ 10 * a - 7 / 5)
    (htho : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq) :
    w2D (r * t) t ≤
      ((A2p * bu + (A2p - A1p)) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20)) / c - 1 := by
  set b := Real.log 4 with hbdef
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hz2 : 2 * t ≤ z := by rw [hz]; nlinarith
  have hz3 : z ≤ 3 * t := by rw [hz]; nlinarith
  have hzb : 0 < z - b := by nlinarith
  have hδp : 0 ≤ A2p - A1p := wp_delta_nonneg hthp
  have hδi : 0 ≤ A2i - A1i := wp_delta_nonneg hthi
  have hδo : 0 ≤ A2 - A1 := wp_delta_nonneg htho
  have hA2p : 0 ≤ A2p := by
    have hy := Real.exp_pos sp
    have h1 := (hthp _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp sp) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hA2i : 0 ≤ A2i := by
    have hy := Real.exp_pos si
    have h1 := (hthi _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp si) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hH := wh_H_upper3 (A1 := A1) (A2 := A2) (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i)
    (by linarith) hz2 hz3 hA2
    (fun y hy => hthp y (le_trans (Real.exp_le_exp.2 (by rw [hz]; nlinarith)) hy))
    (fun y hy => hthi y (le_trans (Real.exp_le_exp.2 (by rw [hz]; nlinarith)) hy))
    (fun y hy => htho y (le_trans (Real.exp_le_exp.2 ht) hy))
  -- D ≤ t/c * H - 1
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp z) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho
  have h3 : H (Real.exp t) (Real.exp z) / (c / t) = t / c * H (Real.exp t) (Real.exp z) := by
    field_simp
  have h4 : t / c * H (Real.exp t) (Real.exp z) ≤
      t / c * whBup3 A1 A2 A1p A2p A1i A2i t z :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum := mid_sum (t := t) (r := r) (a := a) (a' := a') (bl := bl) (bu := bu) (A1 := A1) (A2 := A2)
    (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i) (X := X) (Lq := Lq) hbl hbu hbl1 hbu1 ht ha har hra
    (by linarith) hA2 hA2p hA2i hδp hδi hδo hX hL hLq
  rw [← hz] at hsum
  unfold w2D
  have : t / c * whBup3 A1 A2 A1p A2p A1i A2i t z =
      (t * whBup3 A1 A2 A1p A2p A1i A2i t z) / c := by field_simp
  have h5 : (t * whBup3 A1 A2 A1p A2p A1i A2i t z) / c ≤ _ :=
    div_le_div_of_nonneg_right hsum hc.le
  linarith

-- ===== NEW (t22): numerics of the mid window, `2 ≤ r ≤ 3` =====
namespace R1W

/-- theta levels incl. the 18.6 level (`ThetaSharp.thetaU_18_6`). -/
def levels2 : List (ℚ × ℚ) := (93 / 5, 2721 / 100000) :: levels

def LevelsOK2 : Prop :=
  ∀ p ∈ levels2, ∀ x : ℝ, Real.exp (p.1 : ℝ) ≤ x → Chebyshev.theta x ≤ (1 + (p.2 : ℝ)) * x

theorem levelsOK2_of (h : LevelsOK)
    (h18 : ∀ x : ℝ, Real.exp (93 / 5) ≤ x → Chebyshev.theta x ≤ (1 + (2721 / 100000)) * x) :
    LevelsOK2 := by
  intro p hp x hx
  simp only [levels2, List.mem_cons] at hp
  rcases hp with rfl | hp
  · have := h18 x (by simpa using hx)
    simpa using this
  · exact h p hp x hx

def lvOK2 (T1 e : ℚ) : Bool :=
  decide (0 ≤ e) && levels2.any (fun p => decide (p.2 = e ∧ p.1 ≤ T1))

theorem hU2_of (hlev : LevelsOK2) {T1 e : ℚ} (h : lvOK2 T1 e = true) :
    0 ≤ (e : ℝ) ∧ ∀ y : ℝ, Real.exp (T1 : ℝ) ≤ y → Chebyshev.theta y ≤ (1 + (e : ℝ)) * y := by
  simp only [lvOK2, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨he, p, hp, hp2, hp1⟩ := h
  refine ⟨by exact_mod_cast he, ?_⟩
  intro y hy
  have h1 := hlev p hp y ((Real.exp_le_exp.2 (by exact_mod_cast hp1)).trans hy)
  rw [hp2] at h1
  exact h1

theorem exp14_ge : (750000 : ℝ) ≤ Real.exp 14 := by
  have h : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 14 = (Real.exp 1) ^ 14 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (750000 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 14 := by norm_num
    _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) h 14

theorem hL_of' (hthL : ThetaL) {s y : ℝ} (hs : 93 / 5 ≤ s) (hy : Real.exp s ≤ y) :
    (1 - 1 / (2 * s)) * y ≤ Chebyshev.theta y := by
  have hy0 : Real.exp 14 ≤ y :=
    (Real.exp_le_exp.2 (by linarith)).trans hy
  have h750 : (750000 : ℝ) ≤ y := by linarith [exp14_ge]
  have hy1 : 0 < y := by linarith
  have hlog : s ≤ Real.log y := by
    rw [← Real.log_exp s]; exact Real.log_le_log (Real.exp_pos s) hy
  have h := hthL y h750
  have h2 : 1 / (2 * Real.log y) ≤ 1 / (2 * s) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  nlinarith

theorem exp16_ge : (1000000 : ℝ) ≤ Real.exp 16 := by
  have h : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 16 = (Real.exp 1) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (1000000 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 16 := by norm_num
    _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h 16

theorem kappa_small {r : ℝ} (hr : 9 / 5 ≤ r) :
    3 / 100 * Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 7 := by
  have h1 : Real.exp (-(20 * (r - 1))) ≤ Real.exp (-16) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-16) = (Real.exp 16)⁻¹ := Real.exp_neg 16
  have h3 : (Real.exp 16)⁻¹ ≤ (1000000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) exp16_ge
  have h4 : (1000000 : ℝ)⁻¹ = 1 / 10 ^ 6 := by norm_num
  have : Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 6 := by linarith
  have hh : (3 / 100 : ℝ) * (1 / 10 ^ 6) ≤ 1 / 10 ^ 7 := by norm_num
  nlinarith [Real.exp_pos (-(20 * (r - 1)))]

def logUBq (x : ℚ) : ℚ :=
  2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3 +
      ((x - 1) / (x + 1)) ^ 5 / 5 + ((x - 1) / (x + 1)) ^ 7 / 7 +
      ((x - 1) / (x + 1)) ^ 9 / (9 * (1 - ((x - 1) / (x + 1)) ^ 2)))

def Xq (a a' : ℚ) : ℚ := a' / 2 * (20 * a' - 20 - blQ) / (10 * a' - buQ)

def midVal (a a' ep ei : ℚ) : ℚ :=
  (((1 + ep) * buQ + ((1 + ep) - (1 - 1 / (2 * (20 * a - 7 / 5))))) / (a - buQ / 20) +
    ((1 + e20) - (1 - 1 / (2 * 20))) *
      ((1 + ei) * buQ + ((1 + ei) - (1 - 1 / (2 * (10 * a - 7 / 5))))) / (20 * (a - 1) - buQ) +
    (1 + e20) * ((1 + ei) * buQ + ((1 + ei) - (1 - 1 / (2 * (10 * a - 7 / 5))))) *
      logUBq (Xq a a') / (a - buQ / 20)) / cQ - 1

def nodeOK (a b v ep ei : ℚ) : Bool :=
  decide (a < b ∧ 2 ≤ a ∧ b ≤ 3 ∧ 1 ≤ Xq a b ∧ midVal a b ep ei + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && decide (93 / 5 ≤ 10 * a - 7 / 5)

theorem node_bound (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) {a b v ep ei : ℚ}
    (h : nodeOK a b v ep ei = true) {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r) (hrb : r ≤ b) :
    w2D (r * t) t ≤ (midVal a b ep ei : ℝ) := by
  simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, ha2, hb3, hX1, hv⟩, hp⟩, hi⟩, h186⟩ := h
  obtain ⟨hep, hUp⟩ := hU2_of hlev hp
  obtain ⟨hei, hUi⟩ := hU2_of hlev hi
  have hlv20 : lvOK2 20 e20 = true := by decide +kernel
  obtain ⟨he20, hU20⟩ := hU2_of hlev hlv20
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hb3' : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
  have h186' : (93 / 5 : ℝ) ≤ 10 * (a : ℝ) - 7 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 h186
    push_cast at this
    exact this
  have hX1' : (1 : ℝ) ≤ (Xq a b : ℝ) := by exact_mod_cast hX1
  have hlog := log_le_logUB hX1'
  have hLq : 0 ≤ (logUBq (Xq a b) : ℝ) :=
    le_trans (Real.log_nonneg hX1') (by
      refine le_trans hlog (le_of_eq ?_)
      simp only [logUBq]; push_cast; ring)
  have hrho := hbr t ht
  have hmain := mid_bound (t := t) (r := r) (a := a) (a' := b) (c := (77616 / 100000 : ℝ))
    (bl := (blQ : ℝ)) (bu := (buQ : ℝ)) (A1 := 1 - 1 / (2 * 20)) (A2 := 1 + (e20 : ℝ))
    (A1p := 1 - 1 / (2 * (20 * (a : ℝ) - 7 / 5))) (A2p := 1 + (ep : ℝ))
    (A1i := 1 - 1 / (2 * (10 * (a : ℝ) - 7 / 5))) (A2i := 1 + (ei : ℝ))
    (sp := 20 * (a : ℝ) - 7 / 5) (si := 10 * (a : ℝ) - 7 / 5) (X := (Xq a b : ℝ))
    (Lq := (logUBq (Xq a b) : ℝ))
    (by simp only [blQ]; push_cast; linarith) (by simp only [buQ]; push_cast; linarith)
    (by simp only [blQ]; push_cast; norm_num) (by simp only [buQ]; push_cast; norm_num)
    ht ha2' har hrb hb3' (by norm_num) hrho (by linarith)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUp y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 10 * (a : ℝ) - 7 / 5) h186' hy
        linarith, by
        have := hUi y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of hthL (s := 20) (by norm_num) hy
        linarith, by
        have := hU20 y (by simpa using hy)
        linarith⟩)
    (by simp only [Xq]; push_cast; exact le_refl _)
    (le_trans hlog (le_of_eq (by simp only [logUBq]; push_cast; ring))) hLq
  refine le_of_le_of_eq hmain ?_
  simp only [midVal, Xq, logUBq, e20, cQ, buQ, blQ]
  push_cast
  ring

end R1W

theorem levelsOK2_lib : R1W.LevelsOK2 :=
  R1W.levelsOK2_of levelsOK_lib (fun x hx => by
    have := ThetaSharp.thetaU_18_6 x hx
    simpa using this)

section T24
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_pw_split {x w y : ℝ} (hxw : x ≤ w) (hwy : w ≤ y) (g : ℕ → ℝ) :
    ∑ p ∈ pw x y, g p = ∑ p ∈ pw x w, g p + ∑ p ∈ pw w y, g p := by
  unfold pw
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_Ioc_consecutive _ (Nat.floor_le_floor hxw) (Nat.floor_le_floor hwy)]

theorem w3_pw_self (x : ℝ) (g : ℕ → ℝ) : ∑ p ∈ pw x x, g p = 0 := by
  unfold pw
  simp

/-! ## new (t24): monotone cell bound for the log argument of the third layer -/

end
end T24


