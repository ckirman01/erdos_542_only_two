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
import parts.R5LocalAF

/-!
# R5L3GeoRatio (task t97, package P9)   module `parts.r5p9.R5L3GeoRatio`
namespace RatioP: `geo_ratio_holds : GeoRatio` (parts/l3geo/L3GeoRatio.lean; L3Final l.3534-4347 without the LocalAF copy).
-/

namespace RatioP

/-!
# L3GeoRatio (task t55): discharges the named premise `GeoRatio` of parts/l3geo/L3Geo.lean
This file is parts/l3rows/L3RowsTail.lean (t52, copied verbatim: its `l3t_geo_ratio` is the ratio bound for any real window `10^5 ≤ x ≤ y`; needs PaperLib/TauCeti)
plus the last section `L3GeoRatioFinal`, where `GeoRatio` (the same text as in L3Geo.lean, same `s42rho`) is proved: `geo_ratio_holds : GeoRatio`.
-/
/-!
# L3RowsTail (task t52): rows i > 40 (t > 20) of the L3 table -- the ratio bound R(i) for EVERY i ≥ 41, and what an invariant for all rows needs

Standalone (Mathlib + PaperLib + TauCeti imports as L3Ratio.lean).  Text order: imports and section E1 of parts/sieveL3table/L3Ratio.lean (t46, VERBATIM; library `E2Bound`
via `PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le`), `tn`, `Nn`, `exp_half_lo`, `prime_sum_le_window`, `exp_quarter_lo`, `exp_twelve_ge`, `win_block`
(VERBATIM, t46), `s42rho ... l3r_exp`, `l3r_Nn_eq` (VERBATIM) -- then the new part, marked `new in t52`.  No kernel computation, no PrimeBlocks table.

## PROVED (leanlib_check exit=0, no gap; the printed dependency list: propext, Classical.choice, Quot.sound for every theorem below)
* `l3_ratio_tail (i) (41 ≤ i) : s42rho (l3N (i-1)) ≤ (1 + 119/(100*i)) * s42rho (l3N i)`.  CHOSEN R(i) = 1 + 1.19/i for all i ≥ 41, i.e. `hR` of `l3_cell_up/low` (L3Cell.lean) for every
  row i ≥ 41 (same `s42rho`, `l3N` text).  Proof: `win_block (i-7)` (block (e^{(i-1)/2}, e^{i/2}], sum 1/p ≤ (1/2 + 97/1400 + 26/1.284^(i-1))/((i-1)/2)),
  `l3r_gen` with n = N_{i-1} ≥ 10^6 (`l3t_N_ge`), `exp x ≤ 1 + x + x²/2 + 2x³/9` (`l3r_exp`), then the real inequality `l3t_arith` (x ≤ 1.1411/(i-1), i-1 ≥ 40).
[line with measured numbers left out]
* `l3t_geo_ratio (x y) (10^5 ≤ x ≤ y) : ρ_{⌊x⌋} ≤ exp((1+1/⌊x⌋) (log(y/x) + 97/1400 + 26/√x)/log x) ρ_{⌊y⌋}`: the ratio bound for ANY real window (needed if the node
  sequence is not the half-integer lattice, see Part B).
* `L3Row40Premise Lt Ut := ∀ j ≤ 480, L3Inv Lt Ut 40 j` (the premise: `l3w_main` of parts/l3wire/L3Wire.lean at i = 40, text of `rough/H/Dg/L3Inv` copied verbatim),
  `L3TailRatio` (= the statement of `l3_ratio_tail` as a Prop), `l3_tail_ratio_holds : L3TailRatio`.
NOT proved here: any invariant/induction step for the TABLE of rows > 40, the cells j > 480, the diagonal cells (i,i) for i > 40 (they need `∑_{block} 1/p ≤ b ρ_{N_i}`: the chain
ρ_{N_i} ≥ ρ_{N_40}/∏R fails for large i since ∏_{k≤i} R_k ~ (i/40)^1.19 while ρ ~ 1/i; use the library Mertens bound `hbr_of_mertens`/`hrho_lo` of windowjoin there).

## A. Float numbers for the arithmetic table (h = 1/2) continued with R_i = 1 + c/i (python, /work/build/fwd.py, not committed; row 40 = the proved table parsed from L3Rows34.lean,
[line with measured numbers left out]
  (a limit profile in r exists; the rows converge slowly, non-monotonically for r < 3.5).
[line with measured numbers left out]
## B. Why no UNIFORM invariant was found for the arithmetic table, and what works (float)
  The step is U_i(j) = R_i (U_{i-1}(j) + W) - W,  W = max Lm_i(j-i, j-i+1)  (R_i - 1 = c/i).  In r = j/i it reads  u(r) ≥ (1+c/i) u(r i/(i-1)) + (c/i) λ(r-1).
  (1) no step function u works: where u(r i/(i-1)) = u(r) the condition is (c/i)(u+λ) ≤ 0;  (2) a scaled copy `g_i U_40(⌈40 j/i⌉)` of the row-40 envelope fails for the same reason
  (U_40(k') = U_40(k) for most columns once i > 170) and the needed growth g_i/g_{i-1} ≥ 1 + (c/i) λ(r-1)/u(r) is unbounded in r (λ(r-1)/u(r) ~ 1e3..1e8 for r > 6);
[line with measured numbers left out]
  no margin left, and the check is over infinitely many (i, r) (not a finite kernel check).  The arithmetic grid is NOT autonomous in i; that is the obstruction.
  WHAT WORKS IN FLOATS (not in Lean): GEOMETRIC level nodes t_i = 20 q^{i-40}, N_i = ⌊e^{t_i}⌋ and geometric height cells y ∈ (y_0 q^{m-1}, y_0 q^m] (so r_n = q^n, the row-(i-1) cell
  of y is the cell n+1 of row i: the DP is AUTONOMOUS, F_ε, up to the one parameter ε_i = (R_i - 1) - (q - 1) = (97/1400 + 26/√x)/t_{i-1} + ... which decreases like 1/t).  Blocks (e^{t_{i-1}}, e^{t_i}]
  are bounded by `l3t_geo_ratio` (x = e^{t_{i-1}} ≥ e^20 ≥ 10^5):  R_i - 1 = exp((1+1e-6)((q-1) t_{i-1} + 97/1400 + 26 e^{-t_{i-1}/2})/t_{i-1}) - 1.  The map F_ε is monotone in the table and in ε.
  Float run (python /work/build/geo*.py; row 40 of the proved table mapped to the geometric cells by taking the max over the overlapping arithmetic cells; exact cells n < 0; window n ≥ n_thr):
[line with measured numbers left out]
  INVARIANT FOR ALL LATER ROWS (descent / closure principle): if T_L is the table of row L and S ≥ T_L satisfies F_{ε_{L+1}}(S) ≤ S (cellwise), then every later row is ≤ S
  (induction: T_i = F_{ε_i}(T_{i-1}) ≤ F_{ε_{L+1}}(S) ≤ S, monotonicity in the table and in ε).  S = the upward closure S_{k+1} = max(S_k, F(S_k)) of T_L converges in 120-190 iterations
[line with measured numbers left out]
  S differs from T_L only for r > 9 (absolute increase ≤ 7e-8).  So the whole tail t > 20 needs: explicit rows 41..L (a few dozen tables of ~170 cells), ONE check F(S) ≤ S, one `l3t_geo_ratio` instance
  with ε_{L+1} (all later ε smaller), plus the analytic decay row for r > 30 (the boundary value `U(n+1) = 0` beyond the table is an assumption of the float run; with the repeated last value instead
  the closure diverges: the cells beyond the cap need their own decay bound, same open item as j > 480).
  Cost in Lean: a geometric version of `l3_sub/l3_cell_up/l3_cell_low` (node sequence t_i real, cell index arithmetic with ⌈log r / log q⌉; the L3Cell proofs are generic in M but `L3Inv`/`l3N`
  use the lattice i/2), and a bridge row 40 (arithmetic) -> level cell [N_40, N_41] geometric.  Not started.
## Resources: leanlib_check of this file: 2 min 55 s wall (3.7 min on a loaded box), peak RSS 4.76 GB, exit=0 (E1 section and the library imports dominate; no kernel decide).
-/


open Finset

/-- `t k = 3 + k/2`. -/
noncomputable def tn (k : ℕ) : ℝ := 3 + (k : ℝ) / 2

/-- the node `N_k = ⌊e^{t_k}⌋`. -/
noncomputable def Nn (k : ℕ) : ℕ := ⌊Real.exp (tn k)⌋₊

theorem exp_half_lo : (1648721270 : ℝ) / 10 ^ 9 ≤ Real.exp (1 / 2) := by
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.exp_pos (1 / 2)
  by_contra h
  push Not at h
  nlinarith



/-- `∑_{x<p≤y} 1/p ≤ (∑_{x<n≤y} Λ n / n) / log x`, `1 < x`. -/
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

theorem exp_quarter_lo : (1284 : ℝ) / 1000 ≤ Real.exp (1 / 4) := by
  have h1 : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
  have h2 := exp_half_lo
  have h3 := Real.exp_pos (1 / 4)
  by_contra h
  push Not at h
  nlinarith

theorem exp_twelve_ge : (100000 : ℝ) ≤ Real.exp 12 := by
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h := Real.exp_one_gt_d9
  calc (100000 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 12

/-- the window bound for the block `k ≥ 18` (`x = e^{t_k} ≥ e^12`): the prime sum is at most
`(1/2 + 97/1400 + 26/1.284^{6+k}) / t_k`. -/
theorem win_block (k : ℕ) (hk : 18 ≤ k) :
    ∑ p ∈ Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p ≤
      (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2) := by
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hx12 : (12 : ℝ) ≤ tn k := by unfold tn; linarith
  have hxe : (100000 : ℝ) ≤ Real.exp (tn k) := exp_twelve_ge.trans (Real.exp_le_exp.2 hx12)
  have hxy : Real.exp (tn k) ≤ Real.exp (tn (k + 1)) := Real.exp_le_exp.2 (by unfold tn; push_cast; linarith)
  have hE : LocalAF.E2Bound := fun {_} hy => PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le hy
  have hw := LocalAF.window_bound hE hxe hxy
  have hlogr : Real.log (Real.exp (tn (k + 1)) / Real.exp (tn k)) = 1 / 2 := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    unfold tn; push_cast; ring
  rw [hlogr] at hw
  have hsq : ((1284 : ℝ) / 1000) ^ (6 + k) ≤ Real.sqrt (Real.exp (tn k)) := by
    rw [← Real.exp_half]
    have : Real.exp (tn k / 2) = Real.exp (1 / 4) ^ (6 + k) := by
      rw [← Real.exp_nat_mul]; congr 1; unfold tn; push_cast; ring
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) exp_quarter_lo _
  have hsq0 : 0 < ((1284 : ℝ) / 1000) ^ (6 + k) := by positivity
  have h26 : 26 / Real.sqrt (Real.exp (tn k)) ≤ 26 / ((1284 : ℝ) / 1000) ^ (6 + k) :=
    div_le_div_of_nonneg_left (by norm_num) hsq0 hsq
  have hwin : ∑ n ∈ Ioc ⌊Real.exp (tn k)⌋₊ ⌊Real.exp (tn (k + 1))⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ 1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k) := by
    have := (abs_le.1 hw).2
    linarith
  have hx1 : 1 < Real.exp (tn k) := by linarith
  have hmain := prime_sum_le_window (y := Real.exp (tn (k + 1))) hx1
  have hlog : Real.log (Real.exp (tn k)) = 3 + (k : ℝ) / 2 := by rw [Real.log_exp]; rfl
  rw [hlog] at hmain
  have hlpos : 0 < 3 + (k : ℝ) / 2 := by linarith
  unfold Nn
  exact hmain.trans (div_le_div_of_nonneg_right hwin hlpos.le)

section L3Tail
open Finset
noncomputable section
open Classical

/-- verbatim `s42rho` of parts/sieve42/BuchstabD.lean and parts/sieve42L3/L3Cell.lean. -/
def s42rho (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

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

/-- the levels `N_i = ⌊e^{i/2}⌋` of L3Cell.lean (verbatim). -/
def l3N (i : ℕ) : ℕ := ⌊Real.exp ((i : ℝ) / 2)⌋₊

/-- `ρ_b = ρ_a ∏_{a < p ≤ b} (1 - 1/p)`. -/
theorem l3r_split (a b : ℕ) (hab : a ≤ b) :
    s42rho b = s42rho a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [s42rho_succ, ih]
    have : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.filter_insert]
    by_cases h : (b + 1).Prime
    · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]; push_cast; ring
    · rw [if_neg h, if_neg h]

/-- one prime: `1 ≤ exp(1/(p-1)) (1 - 1/p)` (from `1 + u ≤ e^u`). -/
theorem l3r_factor (p : ℕ) (hp : 2 ≤ p) : 1 ≤ Real.exp (1 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) := by
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have h := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
  have hid : (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) = 1 := by
    field_simp; ring
  have hnn : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one h0]; linarith
  calc (1 : ℝ) = (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hnn

/-- `1/(p-1) ≤ (1 + 1/n)/p` for `p - 1 ≥ n ≥ 1`. -/
theorem l3r_inv (p n : ℕ) (hn : 1 ≤ n) (hnp : n + 1 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have e1 : 1 / ((p : ℝ) - 1) = (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by
    field_simp; ring
  have e2 : 1 / ((p : ℝ) - 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn0 (by linarith)
  rw [e1]
  have : (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ≤ (1 / (p : ℝ)) * (1 + 1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- THE GENERIC RATIO BOUND: if `∑_{a < p ≤ b} 1/p ≤ S` and `n ≤ a`, `1 ≤ n`, then `ρ_a ≤ exp((1+1/n) S) ρ_b`. -/
theorem l3r_gen (a b n : ℕ) (hab : a ≤ b) (hn : 1 ≤ n) (hna : n ≤ a) (S : ℝ)
    (hS : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤ S) :
    s42rho a ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * s42rho b := by
  set F := (Finset.Ioc a b).filter Nat.Prime with hF
  have hmem : ∀ p ∈ F, 2 ≤ p ∧ n + 1 ≤ p := by
    intro p hp
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.two_le, by omega⟩
  have hprod : 1 ≤ Real.exp (∑ p ∈ F, 1 / ((p : ℝ) - 1)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod₀ (fun p hp => l3r_factor p (hmem p hp).1)
  have hsig : ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * S := by
    calc ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ F, (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => l3r_inv p n hn (hmem p hp).2)
      _ = (1 + 1 / (n : ℝ)) * ∑ p ∈ F, (1 : ℝ) / p := by rw [Finset.mul_sum]
      _ ≤ (1 + 1 / (n : ℝ)) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have hE := Real.exp_le_exp.2 hsig
  have hP : 0 ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hq : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).1
    have h0 : (0 : ℝ) < p := by linarith
    rw [sub_nonneg, div_le_one h0]; linarith
  have hr := s42rho_pos a
  rw [l3r_split a b hab]
  have h2 : 1 ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) :=
    hprod.trans (mul_le_mul_of_nonneg_right hE hP)
  nlinarith

/-- `exp x ≤ 1 + x + x²/2 + 2x³/9` for `0 ≤ x ≤ 1`. -/
theorem l3r_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h' := (abs_le.1 h).2
  simp [Finset.sum_range_succ, Nat.factorial] at h'
  norm_num at h'
  linarith

-- ===== the table and the link to the blocks of t37 =====

theorem l3r_Nn_eq (k : ℕ) : Nn k = l3N (k + 6) := by
  unfold Nn l3N tn
  congr 2
  push_cast; ring



-- ===== new in t52: the ratio bound for ALL rows i ≥ 41 =====

/-- the arithmetic of the ratio: `x ≤ 1.1411/m`, `m = i - 1 ≥ 40` gives `1 + x + x²/2 + 2x³/9 ≤ 1 + 1.19/(m+1)`. -/
theorem l3t_arith (m x : ℝ) (hm : 40 ≤ m) (hx0 : 0 ≤ x) (hx : x ≤ 11411 / (10000 * m)) :
    1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 ≤ 1 + 119 / (100 * (m + 1)) := by
  have hm0 : 0 < m := by linarith
  have hy : 11411 / (10000 * m) ≤ 11411 / 400000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hx1 : x ≤ 11411 / 400000 := hx.trans hy
  have h2 : x ^ 2 ≤ x * (11411 / 400000) := by nlinarith
  have h3 : x ^ 3 ≤ x * (11411 / 400000) ^ 2 := by
    have : x ^ 2 ≤ (11411 / 400000) ^ 2 := by nlinarith
    nlinarith
  have h4 : 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 ≤ 1 + x * (1.0145 : ℝ) := by
    norm_num at h2 h3 ⊢
    nlinarith
  have h5 : x * (1.0145 : ℝ) ≤ 11411 / (10000 * m) * 1.0145 := by
    exact mul_le_mul_of_nonneg_right hx (by norm_num)
  have h6 : 11411 / (10000 * m) * (1.0145 : ℝ) ≤ 119 / (100 * (m + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    nlinarith
  linarith

/-- `N_{i-1} ≥ 10^6` for `i ≥ 41` (`e^20 ≥ 2^20`). -/
theorem l3t_N_ge (i : ℕ) (hi : 41 ≤ i) : 1000000 ≤ l3N (i - 1) := by
  unfold l3N
  apply Nat.le_floor
  have h1 : (20 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) / 2 := by
    have : (40 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 40 ≤ i - 1)
    linarith
  have h2 : Real.exp 20 ≤ Real.exp (((i - 1 : ℕ) : ℝ) / 2) := Real.exp_le_exp.2 h1
  have h3 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    have : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
  have h4 : ((1000000 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
  linarith

theorem l3t_q40 : (21667 : ℝ) ≤ ((1284 : ℝ) / 1000) ^ 40 := by norm_num

/-- **THE RATIO BOUND FOR EVERY ROW `i ≥ 41`** (`t_i = i/2 ≥ 20.5`): `ρ_{N_{i-1}} ≤ (1 + 1.19/i) ρ_{N_i}`.
Proof: `win_block` (library `E2Bound`, window `(e^{(i-1)/2}, e^{i/2}]`), `l3r_gen` with `n = N_{i-1} ≥ 10^6`, `exp x ≤ 1 + x + x²/2 + 2x³/9`. -/
theorem l3_ratio_tail (i : ℕ) (hi : 41 ≤ i) :
    s42rho (l3N (i - 1)) ≤ (1 + 119 / (100 * (i : ℝ))) * s42rho (l3N i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 7 := ⟨i - 7, by omega⟩
  have hk : 34 ≤ k := by omega
  have hb := win_block k (by omega)
  rw [l3r_Nn_eq, l3r_Nn_eq] at hb
  have e1 : k + 7 - 1 = k + 6 := by omega
  have e2 : k + 1 + 6 = k + 7 := by omega
  rw [e2] at hb
  have hn := l3t_N_ge (k + 7) (by omega)
  rw [e1] at hn ⊢
  have hmono : l3N (k + 6) ≤ l3N (k + 7) := by
    unfold l3N
    apply Nat.floor_mono
    apply Real.exp_le_exp.2
    push_cast; linarith
  have hn1 : 1 ≤ l3N (k + 6) := by omega
  have hkR : (34 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : (40 : ℝ) ≤ (k : ℝ) + 6 := by linarith
  have hm0 : (0 : ℝ) < (k : ℝ) + 6 := by linarith
  have hq1 : (1 : ℝ) ≤ (1284 : ℝ) / 1000 := by norm_num
  have hq : (21667 : ℝ) ≤ ((1284 : ℝ) / 1000) ^ (6 + k) :=
    l3t_q40.trans (pow_le_pow_right₀ hq1 (by omega))
  have h := l3r_gen (l3N (k + 6)) (l3N (k + 7)) (l3N (k + 6)) hmono hn1 le_rfl _ hb
  have hd : (0 : ℝ) < 3 + (k : ℝ) / 2 := by linarith
  have hS26 : 26 / ((1284 : ℝ) / 1000) ^ (6 + k) ≤ 26 / 21667 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have hSb : (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2)
      ≤ 11410 / (10000 * ((k : ℝ) + 6)) := by
    have h1 : (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2)
        ≤ (1 / 2 + 97 / 1400 + 26 / 21667) / (3 + (k : ℝ) / 2) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    refine h1.trans ?_
    rw [div_le_div_iff₀ hd (by positivity)]
    nlinarith
  have hS0 : 0 ≤ (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2) := by positivity
  have ha : (1000000 : ℝ) ≤ (l3N (k + 6) : ℝ) := by exact_mod_cast hn
  have ha1 : 1 / (l3N (k + 6) : ℝ) ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) ha
  set S := (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2) with hSdef
  have hx0 : 0 ≤ (1 + 1 / (l3N (k + 6) : ℝ)) * S := by positivity
  have hx : (1 + 1 / (l3N (k + 6) : ℝ)) * S ≤ 11411 / (10000 * ((k : ℝ) + 6)) := by
    calc (1 + 1 / (l3N (k + 6) : ℝ)) * S ≤ (1 + 1 / 1000000) * (11410 / (10000 * ((k : ℝ) + 6))) :=
          mul_le_mul (by linarith) hSb hS0 (by norm_num)
      _ = ((1 + 1 / 1000000) * 11410) / (10000 * ((k : ℝ) + 6)) := by ring
      _ ≤ 11411 / (10000 * ((k : ℝ) + 6)) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hx1 : (1 + 1 / (l3N (k + 6) : ℝ)) * S ≤ 1 := by
    refine hx.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have hexp := (l3r_exp _ hx0 hx1).trans (l3t_arith ((k : ℝ) + 6) _ hm hx0 hx)
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (s42rho_pos _).le
  refine hexp.trans (le_of_eq ?_)
  push_cast
  ring_nf


/-- **GENERAL REAL WINDOW** (for node sequences that are not on the half-integer lattice, e.g. geometric nodes `t_i = q t_{i-1}`):
for `10^5 ≤ x ≤ y`:  `ρ_{⌊x⌋} ≤ exp((1 + 1/⌊x⌋) · (log(y/x) + 97/1400 + 26/√x)/log x) · ρ_{⌊y⌋}`.
(library `E2Bound` via `window_bound`, then `prime_sum_le_window`, then `l3r_gen` with `n = ⌊x⌋`.) -/
theorem l3t_geo_ratio (x y : ℝ) (hx : 100000 ≤ x) (hxy : x ≤ y) :
    s42rho ⌊x⌋₊ ≤ Real.exp ((1 + 1 / (⌊x⌋₊ : ℝ)) *
        ((Real.log (y / x) + 97 / 1400 + 26 / Real.sqrt x) / Real.log x)) * s42rho ⌊y⌋₊ := by
  have hE : LocalAF.E2Bound := fun {_} hy => PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le hy
  have hw := LocalAF.window_bound hE hx hxy
  have hwin : ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)
      ≤ Real.log (y / x) + 97 / 1400 + 26 / Real.sqrt x := by
    have := (abs_le.1 hw).2
    linarith
  have hx1 : 1 < x := by linarith
  have hmain := prime_sum_le_window (y := y) hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hS := hmain.trans (div_le_div_of_nonneg_right hwin hlx.le)
  have hmono : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hn : 100000 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  exact l3r_gen ⌊x⌋₊ ⌊y⌋₊ ⌊x⌋₊ hmono (by omega) le_rfl _ hS


-- ===== the named premise: the proved table of rows ≤ 40 (L3Wire.lean: `l3w_main`) =====
-- (copied VERBATIM from parts/l3wire/L3Wire.lean = L3Cell.lean: `rough`, `H`, `Dg`, `L3Inv`)

def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

def H (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

def Dg (T x : ℝ) : ℝ := H T x / (Real.log 4 * s42rho ⌊T⌋₊) - 1

def L3Inv (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
    Lt i j ≤ Dg M (Real.exp y) ∧ Dg M (Real.exp y) ≤ Ut i j

/-- PREMISE (= `l3w_main` at `i = 40` of parts/l3wire/L3Wire.lean, for its tables `l3wL`, `l3wU`; a Prop here, so that this file stays standalone):
the row-40 table (t = 20) is a valid bound for every column `j ≤ 480`. -/
def L3Row40Premise (Lt Ut : ℕ → ℕ → ℝ) : Prop := ∀ j : ℕ, j ≤ 480 → L3Inv Lt Ut 40 j

/-- the ratio premise `hR` of `l3_cell_up/low` for all rows `i ≥ 41` (what this file proves: `l3_ratio_tail`). -/
def L3TailRatio : Prop :=
  ∀ i : ℕ, 41 ≤ i → s42rho (l3N (i - 1)) ≤ (1 + 119 / (100 * (i : ℝ))) * s42rho (l3N i)

theorem l3_tail_ratio_holds : L3TailRatio := fun i hi => l3_ratio_tail i hi


end
end L3Tail

section L3GeoRatioFinal
noncomputable section
open Classical

/-- (verbatim from parts/l3geo/L3Geo.lean) the ratio bound for any real window `10^5 ≤ x ≤ y`. -/
def GeoRatio : Prop := ∀ x y : ℝ, 100000 ≤ x → x ≤ y →
  s42rho ⌊x⌋₊ ≤ Real.exp ((1 + 1 / (⌊x⌋₊ : ℝ)) *
        ((Real.log (y / x) + 97 / 1400 + 26 / Real.sqrt x) / Real.log x)) * s42rho ⌊y⌋₊

theorem geo_ratio_holds : GeoRatio := fun x y hx hxy => l3t_geo_ratio x y hx hxy

end
end L3GeoRatioFinal


end RatioP

