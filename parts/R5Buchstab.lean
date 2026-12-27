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
import parts.R5WinFrame

/-!
# R5Buchstab (task t97, package P9)   module `parts.r5p9.R5Buchstab`
Section WayTwoBuchstab (L3Final l.1277-2270 = JoinP copy, a superset of the root copy l.6400-6972 and of the Buchstab part of the old
L3Tail/L3Wire files), as ROOT names, once.  Dropped because `parts.r5p8.R5WinFrame` / `R5Mertens` define them with the same text: `rough`, `H`,
`wb_half`, `wb_rough_iff`, `wb_minFac`, `wb_decomp`, `w2rho`, `w2D`.  Kept: `s42rho`, `Dg`, `s42_*`, `l3_arith_*`, `l3_core`, `l3N`, `L3Inv`, `l3_sub`,
`l3_cell_up/low`, `l3A`, `l3HS`, `l3_base`, `l3_pi20`.  The later copies (namespaces RatioP, DiagP, BridgeP) keep their own namespaced
`s42rho`, `Dg`, `l3N`, ... (they shadow these inside their namespace; defeq by unfolding).
-/

section WayTwoBuchstab
open Finset

noncomputable section
open Classical

def s42rho (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

theorem s42_w2rho (t : ℝ) : w2rho t = s42rho ⌊Real.exp t⌋₊ := rfl

theorem s42rho_succ (n : ℕ) :
    s42rho (n + 1) = if (n + 1).Prime then s42rho n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) else s42rho n := by
  unfold s42rho
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  by_cases h : (n + 1).Prime
  · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]
    ring
  · rw [if_neg h, if_neg h]

/-- THE EXACT WEIGHTS: `rho_T - rho_N = ∑_{T < p ≤ N prime} rho_{p-1}/p` (no prime-number error at all).
Hence the Buchstab layer `∑_p (1/p) H_{p^-}(z - log p)`, written in the normalisation `b rho_{p^-}(1 + D)`,
has the weights `nu_p = rho_{p-1}/p` of total mass exactly `rho_T - rho_N`. -/
theorem s42_tele (T N : ℕ) (h : T ≤ N) :
    s42rho T - s42rho N = ∑ p ∈ (Finset.Ioc T N).filter Nat.Prime, s42rho (p - 1) / p := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hs := s42rho_succ N
    have hI : Finset.Ioc T (N + 1) = insert (N + 1) (Finset.Ioc T N) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    by_cases hp : (N + 1).Prime
    · rw [if_pos hp] at hs
      rw [hI, Finset.filter_insert, if_pos hp,
        Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      rw [hs, ← ih]
      ring
    · rw [if_neg hp] at hs
      rw [hI, Finset.filter_insert, if_neg hp, hs]
      exact ih

/-- ONE exact Buchstab layer between two levels `T ≤ N` (reals): the primes `p ∈ (T, N]` split off.
`m = p` itself (prime in the window) and `m = p m'` with `m' ≥ p`, `m' ≥ 2`. -/
theorem s42_layer (T N x : ℝ) (hT : 0 ≤ T) (hTN : T ≤ N) (hx : 0 ≤ x) :
    H T x = H N x
      + (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p)
      + ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x),
          (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (x / p) := by
  have hN : 0 ≤ N := le_trans hT hTN
  rw [wb_decomp T x hT hx, wb_decomp N x hN hx]
  have e1 := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)))
    (fun p : ℕ => N < (p : ℝ)) (fun p => (1 : ℝ) / p)
  have e2 := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x))
    (fun p : ℕ => N < (p : ℝ)) (fun p => (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (x / p))
  rw [Finset.filter_filter, Finset.filter_filter] at e1 e2
  have c1 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)) ∧ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ N < (p : ℝ) ∧ x < 4 * (p : ℝ)) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c⟩
    · rintro ⟨a, d, c⟩; exact ⟨⟨a, lt_of_le_of_lt hTN d, c⟩, d⟩
  have c2 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x) ∧ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ N < (p : ℝ) ∧ (p : ℝ) * p ≤ x) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, d, c⟩
    · rintro ⟨a, d, c⟩; exact ⟨⟨a, lt_of_le_of_lt hTN d, c⟩, d⟩
  have c3 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)) ∧ ¬ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, not_lt.1 d, c⟩
    · rintro ⟨a, b, d, c⟩; exact ⟨⟨a, b, c⟩, not_lt.2 d⟩
  have c4 : (Finset.Icc 2 ⌊x⌋₊).filter
      (fun p : ℕ => (p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x) ∧ ¬ N < (p : ℝ)) =
      (Finset.Icc 2 ⌊x⌋₊).filter
        (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x) := by
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, not_lt.1 d, c⟩
    · rintro ⟨a, b, d, c⟩; exact ⟨⟨a, b, c⟩, not_lt.2 d⟩
  rw [c1, c3] at e1
  rw [c2, c4] at e2
  linarith



-- ===== new in t16 (BuchstabD): L1, the D-form of one exact Buchstab layer =====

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

lemma s42_floor_half (p : ℕ) (hp : 1 ≤ p) : ⌊(p : ℝ) - 1 / 2⌋₊ = p - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have : q + 1 - 1 = q := by omega
  rw [this, Nat.floor_eq_iff (by push_cast; linarith)]
  push_cast
  constructor <;> linarith

/-- below the level `p - 1/2` nothing survives at height `y < p`: `H_{p-1/2}(y) = 0`
(so `D_{p^-}(y) = -1`). -/
lemma s42_H_zero (p : ℕ) (hp : 2 ≤ p) (y : ℝ) (hy : y < p) : H ((p : ℝ) - 1 / 2) y = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro m hm
  exfalso
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨h2, hmy⟩, _, hr⟩ := hm
  have hr' := (wb_rough_iff p m).1 hr
  have h1 : p ≤ m.minFac := hr' _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
  have h3 : m.minFac ≤ m := Nat.minFac_le (by omega)
  have h4 : (m : ℝ) ≤ y := (Nat.le_floor_iff' (by omega)).1 hmy
  have h5 : (p : ℝ) ≤ m := by exact_mod_cast le_trans h1 h3
  linarith

/-- **L1 (D-form of one exact Buchstab layer)**, real levels `0 ≤ T ≤ N`, height `x ≥ 0`:
`ρ_T D_T(x) = ρ_N D_N(x) + ∑_{T<p≤N prime} ν_p D_{p^-}(x/p) + (1/b) ∑_{T<p≤N, x/4<p≤x} 1/p`,
`ν_p = ρ_{p-1}/p`, `ρ_T = ∏_{q ≤ T} (1 - 1/q)`, `p^- = p - 1/2` (cutoff `p - 1`).
The `ν`-sum runs over ALL primes of the window (those with `p^2 > x` have `D = -1`, see `s42_H_zero`);
the last sum is the `m' = 1` term (`m = p` itself). -/
theorem s42_Dlayer (T N x : ℝ) (hT : 0 ≤ T) (hTN : T ≤ N) (hx : 0 ≤ x) :
    s42rho ⌊T⌋₊ * Dg T x = s42rho ⌊N⌋₊ * Dg N x
      + ∑ p ∈ (Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime,
          s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (x / p)
      + (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p := by
  have hN : 0 ≤ N := le_trans hT hTN
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hρT := s42rho_pos ⌊T⌋₊
  have hρN := s42rho_pos ⌊N⌋₊
  have hlay := s42_layer T N x hT hTN hx
  have htele := s42_tele ⌊T⌋₊ ⌊N⌋₊ (Nat.floor_mono hTN)
  set A2 := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ (p : ℝ) * p ≤ x) with hA2
  set A1 := (Finset.Icc 2 ⌊x⌋₊).filter
    (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)) with hA1
  set P := (Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime with hP
  -- termwise
  have hterm : ∀ p ∈ P, s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (x / p)
      = (1 / Real.log 4) * ((1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (x / p)) - s42rho (p - 1) / p := by
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have h2 := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hr := s42rho_pos (p - 1)
    unfold Dg
    rw [s42_floor_half p (by omega)]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← htele]
  -- reduce the sum over P of H-terms to A2
  have hsub : A2 ⊆ P := by
    intro p hp
    simp only [hA2, hP, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨h2, _⟩, hpp, hTp, hNp, _⟩ := hp
    refine ⟨⟨(Nat.floor_lt hT).2 hTp, Nat.le_floor hNp⟩, hpp⟩
  have hzero : ∀ p ∈ P, p ∉ A2 → (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (x / p) = 0 := by
    intro p hp hnp
    have hpp := (Finset.mem_filter.1 hp).2
    have h2 := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpm := (Finset.mem_filter.1 hp).1
    rw [Finset.mem_Ioc] at hpm
    have hTp : T < (p : ℝ) := (Nat.floor_lt hT).1 hpm.1
    have hNp : (p : ℝ) ≤ N := by
      have : (p : ℝ) ≤ (⌊N⌋₊ : ℝ) := by exact_mod_cast hpm.2
      exact le_trans this (Nat.floor_le hN)
    have hy : x / p < p := by
      by_cases hxp : (p : ℝ) * p ≤ x
      · exfalso
        apply hnp
        simp only [hA2, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨h2, ?_⟩, hpp, hTp, hNp, hxp⟩
        apply Nat.le_floor
        have h2r : (2 : ℝ) ≤ p := by exact_mod_cast h2
        nlinarith
      · rw [div_lt_iff₀ hp0]
        linarith
    rw [s42_H_zero p h2 _ hy, mul_zero]
  have hAP := Finset.sum_subset hsub hzero
  rw [← hAP]
  -- assemble
  have e1 : s42rho ⌊T⌋₊ * Dg T x = H T x / Real.log 4 - s42rho ⌊T⌋₊ := by
    unfold Dg; field_simp
  have e2 : s42rho ⌊N⌋₊ * Dg N x = H N x / Real.log 4 - s42rho ⌊N⌋₊ := by
    unfold Dg; field_simp
  rw [e1, e2, hlay]
  have : (∑ p ∈ A2, (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (x / p)) =
      ∑ p ∈ A2, (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (x / p) := rfl
  rw [this]
  ring

/-- Split form of `s42_Dlayer`: the primes `p` of the window with `x < p²` contribute `-ν_p` exactly
(`D = -1`), only those with `p² ≤ x` carry a genuine `D_{p^-}(x/p)`. -/
theorem s42_Dlayer_split (T N x : ℝ) (hT : 0 ≤ T) (hTN : T ≤ N) (hx : 0 ≤ x) :
    s42rho ⌊T⌋₊ * Dg T x = s42rho ⌊N⌋₊ * Dg N x
      + ∑ p ∈ ((Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) * p ≤ x),
          s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (x / p)
      - ∑ p ∈ ((Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ (p : ℝ) * p ≤ x),
          s42rho (p - 1) / p
      + (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) ≤ N ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p := by
  rw [s42_Dlayer T N x hT hTN hx,
    ← Finset.sum_filter_add_sum_filter_not ((Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime)
      (fun p : ℕ => (p : ℝ) * p ≤ x)]
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h2 : ∀ p ∈ ((Finset.Ioc ⌊T⌋₊ ⌊N⌋₊).filter Nat.Prime).filter (fun p : ℕ => ¬ (p : ℝ) * p ≤ x),
      s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (x / p) = - (s42rho (p - 1) / p) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨⟨_, hpp⟩, hxp⟩ := hp
    have h2 := hpp.two_le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hy : x / p < p := by
      rw [div_lt_iff₀ hp0]; linarith
    unfold Dg
    rw [s42_H_zero p h2 _ hy]
    ring
  rw [Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
  ring

/-- `Dg` at `T = e^t`, `x = e^z` is the `w2D` of WayTwoClose. -/
theorem s42_Dg_eq_w2D (z t : ℝ) : Dg (Real.exp t) (Real.exp z) = w2D z t := rfl

/-- **L1 in the `w2D` syntax** (`ρ_t = w2rho t`), `t ≤ t'`, any `z`; the `p^-` level is `log (p - 1/2)`
(`w2rho (log (p-1/2)) = ρ_{p-1}`) and the height is `z - log p`:
`ρ_t D_t(z) = ρ_t' D_t'(z) + ∑_{e^t<p≤e^t'} (ρ_{p-1}/p) D_{p^-}(z - log p) + (1/b) ∑_{e^z/4<p≤e^z, e^t<p≤e^t'} 1/p`. -/
theorem s42_Dlayer_w2D (t t' z : ℝ) (htt : t ≤ t') :
    w2rho t * w2D z t = w2rho t' * w2D z t'
      + ∑ p ∈ (Finset.Ioc ⌊Real.exp t⌋₊ ⌊Real.exp t'⌋₊).filter Nat.Prime,
          s42rho (p - 1) / p * w2D (z - Real.log p) (Real.log ((p : ℝ) - 1 / 2))
      + (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter
            (fun p : ℕ => p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp t' ∧
              Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p := by
  have h := s42_Dlayer (Real.exp t) (Real.exp t') (Real.exp z) (Real.exp_pos t).le
    (Real.exp_le_exp.2 htt) (Real.exp_pos z).le
  have hs : ∑ p ∈ (Finset.Ioc ⌊Real.exp t⌋₊ ⌊Real.exp t'⌋₊).filter Nat.Prime,
          s42rho (p - 1) / p * w2D (z - Real.log p) (Real.log ((p : ℝ) - 1 / 2)) =
        ∑ p ∈ (Finset.Ioc ⌊Real.exp t⌋₊ ⌊Real.exp t'⌋₊).filter Nat.Prime,
          s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hh : (0 : ℝ) < (p : ℝ) - 1 / 2 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have e : w2D (z - Real.log p) (Real.log ((p : ℝ) - 1 / 2)) =
        Dg ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
      rw [← s42_Dg_eq_w2D, Real.exp_log hh, Real.exp_sub, Real.exp_log hp0]
    rw [e]
  rw [hs]
  exact h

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


-- ===== new in t36: the cell step of the L3 DP =====

/-- real-arithmetic core, upper side:  `ρ_N D ≤ ρ_a U + (ρ_a - ρ_N) W`, `ρ_a ≤ R ρ_N`, `W ≥ 0`
and `Ub ≥ 0`, `Ub ≥ R (U + W) - W`  give  `D ≤ Ub`. -/
theorem l3_arith_up {ρa ρN R U W D Ub : ℝ} (hρN : 0 < ρN) (hρa : 0 ≤ ρa) (hR : ρa ≤ R * ρN)
    (hW : 0 ≤ W) (h : ρN * D ≤ ρa * U + (ρa - ρN) * W) (hU0 : 0 ≤ Ub)
    (hUb : R * (U + W) - W ≤ Ub) : D ≤ Ub := by
  by_cases hs : 0 ≤ U + W
  · have h1 : ρa * (U + W) ≤ R * ρN * (U + W) := mul_le_mul_of_nonneg_right hR hs
    have h2 : ρN * D ≤ ρN * (R * (U + W) - W) := by nlinarith
    have h3 : D ≤ R * (U + W) - W := le_of_mul_le_mul_left h2 hρN
    linarith
  · push Not at hs
    have h1 : ρa * (U + W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρa hs.le
    have h2 : ρN * D ≤ 0 := by nlinarith [mul_nonneg hρN.le hW]
    by_contra hc
    push Not at hc
    have : 0 < ρN * D := mul_pos hρN (by linarith)
    linarith

/-- lower side: `ρ_a L - (ρ_a - ρ_N) W' ≤ ρ_N D`, `ρ_a ≤ R ρ_N`, `W' ≥ 0`, `Lb ≤ 0`, `Lb ≤ R (L - W') + W'`
give `Lb ≤ D`. -/
theorem l3_arith_low {ρa ρN R L W' D Lb : ℝ} (hρN : 0 < ρN) (hρa : 0 ≤ ρa) (hR : ρa ≤ R * ρN)
    (hW' : 0 ≤ W') (h : ρa * L - (ρa - ρN) * W' ≤ ρN * D) (hL0 : Lb ≤ 0)
    (hLb : Lb ≤ R * (L - W') + W') : Lb ≤ D := by
  by_cases hs : L - W' ≤ 0
  · have h1 : R * ρN * (L - W') ≤ ρa * (L - W') := mul_le_mul_of_nonpos_right hR hs
    have h2 : ρN * (R * (L - W') + W') ≤ ρN * D := by nlinarith
    have h3 : R * (L - W') + W' ≤ D := le_of_mul_le_mul_left h2 hρN
    linarith
  · push Not at hs
    have h1 : 0 ≤ ρa * (L - W') := mul_nonneg hρa hs.le
    have h2 : 0 ≤ ρN * D := by nlinarith [mul_nonneg hρN.le hW']
    by_contra hc
    push Not at hc
    have : ρN * D < 0 := mul_neg_of_pos_of_neg hρN (by linarith)
    linarith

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

/-- **one block, both sides.**  `a ≤ ⌊M⌋ ≤ b` (naturals), `T = a`, `x ≥ 0`.  If every `D_{p^-}(x/p)`, `a < p ≤ ⌊M⌋` prime, lies in
`[-W, W']` and `L ≤ D_a(x) ≤ U`, then (`m = ρ_a - ρ_M`)
 `ρ_M D_M(x) ≤ ρ_a U + m W` and, if `x ≥ 4 M` (no window primes), `ρ_a L - m W' ≤ ρ_M D_M(x)`. -/
theorem l3_core (a : ℕ) (M x W W' L U : ℝ) (haM : (a : ℝ) ≤ M) (hx : 0 ≤ x)
    (hP : ∀ p ∈ (Finset.Ioc a ⌊M⌋₊).filter Nat.Prime,
      -W ≤ Dg ((p : ℝ) - 1 / 2) (x / p) ∧ Dg ((p : ℝ) - 1 / 2) (x / p) ≤ W')
    (hL : L ≤ Dg (a : ℝ) x) (hU : Dg (a : ℝ) x ≤ U) :
    s42rho ⌊M⌋₊ * Dg M x ≤ s42rho a * U + (s42rho a - s42rho ⌊M⌋₊) * W ∧
      (4 * M ≤ x → s42rho a * L - (s42rho a - s42rho ⌊M⌋₊) * W' ≤ s42rho ⌊M⌋₊ * Dg M x) := by
  have hid := s42_Dlayer (a : ℝ) M x (Nat.cast_nonneg a) haM hx
  rw [Nat.floor_natCast] at hid
  have hfl : a ≤ ⌊M⌋₊ := by
    have := Nat.floor_mono haM
    rwa [Nat.floor_natCast] at this
  have htele := s42_tele a ⌊M⌋₊ hfl
  have hρa := s42rho_pos a
  set P := (Finset.Ioc a ⌊M⌋₊).filter Nat.Prime with hPdef
  set S := ∑ p ∈ P, s42rho (p - 1) / p * Dg ((p : ℝ) - 1 / 2) (x / p) with hS
  set Wd := (1 / Real.log 4) * ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (a : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ M ∧ x < 4 * (p : ℝ)), (1 : ℝ) / p with hWd
  have hmass : ∑ p ∈ P, s42rho (p - 1) / p = s42rho a - s42rho ⌊M⌋₊ := htele.symm
  have hnu : ∀ p ∈ P, 0 ≤ s42rho (p - 1) / p := by
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have := s42rho_pos (p - 1)
    positivity
  have hS1 : -(W * (s42rho a - s42rho ⌊M⌋₊)) ≤ S := by
    rw [← hmass, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have := (hP p hp).1
    nlinarith [hnu p hp]
  have hS2 : S ≤ W' * (s42rho a - s42rho ⌊M⌋₊) := by
    rw [← hmass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have := (hP p hp).2
    nlinarith [hnu p hp]
  have hWd0 : 0 ≤ Wd := by
    rw [hWd]
    have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hDa : s42rho a * Dg (a : ℝ) x ≤ s42rho a * U := mul_le_mul_of_nonneg_left hU hρa.le
  have hDa' : s42rho a * L ≤ s42rho a * Dg (a : ℝ) x := mul_le_mul_of_nonneg_left hL hρa.le
  constructor
  · nlinarith
  · intro h4
    have hWd1 : Wd = 0 := by
      rw [hWd]
      have : ((Finset.Icc 2 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (a : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ M ∧ x < 4 * (p : ℝ))) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p _ ⟨_, _, hpM, hxp⟩
        linarith
      rw [this]; simp
    nlinarith

/-- the levels `N_i = ⌊e^{i/2}⌋` (h = 1/2). -/
def l3N (i : ℕ) : ℕ := ⌊Real.exp ((i : ℝ) / 2)⌋₊

/-- the cell invariant: for every level `M ∈ [N_{i-1}, N_i]` and height `y ∈ ((j-1)/2, j/2]`,
`Lt i j ≤ D_M(e^y) ≤ Ut i j`. -/
def L3Inv (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) : Prop :=
  ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
    Lt i j ≤ Dg M (Real.exp y) ∧ Dg M (Real.exp y) ≤ Ut i j

/-- the sub-instance of a block: all `D_{p^-}(e^y/p)` for primes `p` of the block `(N_{i-1}, N_i]`, `i + 1 ≤ j`,
lie in the two height cells `j - i`, `j - i + 1` of level cell `i`. -/
theorem l3_sub (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (M y W W' : ℝ)
    (hM : M ≤ (l3N i : ℝ)) (hy1 : ((j : ℝ) - 1) / 2 < y) (hy2 : y ≤ (j : ℝ) / 2)
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W') :
    ∀ p ∈ (Finset.Ioc (l3N (i - 1)) ⌊M⌋₊).filter Nat.Prime,
      -W ≤ Dg ((p : ℝ) - 1 / 2) (Real.exp y / p) ∧ Dg ((p : ℝ) - 1 / 2) (Real.exp y / p) ≤ W' := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hMb : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM
    rwa [Nat.floor_natCast] at this
  have hpb : p ≤ l3N i := hp2.trans hMb
  -- log p ∈ ((i-1)/2, i/2]
  have hpe : (p : ℝ) ≤ Real.exp ((i : ℝ) / 2) :=
    (Nat.cast_le.2 hpb).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlogp2 : Real.log p ≤ (i : ℝ) / 2 := by
    rw [Real.log_le_iff_le_exp hp0]; exact hpe
  have hi1 : Real.exp (((i - 1 : ℕ) : ℝ) / 2) < p := by
    have h1 := Nat.lt_floor_add_one (Real.exp (((i - 1 : ℕ) : ℝ) / 2))
    have h2 : (l3N (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have h3 : (l3N (i - 1) : ℝ) = (⌊Real.exp (((i - 1 : ℕ) : ℝ) / 2)⌋₊ : ℝ) := rfl
    linarith
  have hlogp1 : ((i : ℝ) - 1) / 2 < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp0]
    have : (((i - 1 : ℕ) : ℝ)) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi]; simp
    rw [this] at hi1; exact hi1
  have hz : Real.exp y / p = Real.exp (y - Real.log p) := by
    rw [Real.exp_sub, Real.exp_log hp0]
  rw [hz]
  have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - i := by rw [Nat.cast_sub hij.le]
  have hz1 : (((j - i : ℕ) : ℝ) - 1) / 2 < y - Real.log p := by rw [hji]; linarith
  have hz2 : y - Real.log p < (((j - i + 1 : ℕ) : ℝ)) / 2 := by push_cast; rw [hji]; linarith
  have hlev1 : (l3N (i - 1) : ℝ) ≤ (p : ℝ) - 1 / 2 := by
    have : (l3N (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    linarith
  have hlev2 : (p : ℝ) - 1 / 2 ≤ (l3N i : ℝ) := by
    have : (p : ℝ) ≤ l3N i := by exact_mod_cast hpb
    linarith
  by_cases hc : y - Real.log p ≤ ((j - i : ℕ) : ℝ) / 2
  · obtain ⟨h1, h2⟩ := hs1 _ _ hlev1 hlev2 hz1 hc
    exact ⟨by linarith, by linarith⟩
  · push Not at hc
    have hz3 : (((j - i + 1 : ℕ) : ℝ) - 1) / 2 < y - Real.log p := by
      push_cast; rw [hji] at hc ⊢; linarith
    obtain ⟨h1, h2⟩ := hs2 _ _ hlev1 hlev2 hz3 hz2.le
    exact ⟨by linarith, by linarith⟩

/-- **the cell step (upper bound)**, `i + 1 ≤ j`, `i ≥ 2`:  from the row `i-1` at the same height cell and the sub-cells of row `i`. -/
theorem l3_cell_up (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (R W W' : ℝ)
    (hR : s42rho (l3N (i - 1)) ≤ R * s42rho (l3N i)) (hW : 0 ≤ W)
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W')
    (hprev : L3Inv Lt Ut (i - 1) j)
    (hU0 : 0 ≤ Ut i j) (hU : R * (Ut (i - 1) j + W) - W ≤ Ut i j) :
    ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
      Dg M (Real.exp y) ≤ Ut i j := by
  intro M y hM1 hM2 hy1 hy2
  have hP := l3_sub Lt Ut i j (by omega) hij M y W W' hM2 hy1 hy2 hs1 hs2 hW1 hW2 hW1' hW2'
  have hD := hprev (l3N (i - 1) : ℝ) y (by
      have : l3N (i - 1 - 1) ≤ l3N (i - 1) := by
        unfold l3N
        apply Nat.floor_mono
        apply Real.exp_le_exp.2
        have : ((i - 1 - 1 : ℕ) : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      exact_mod_cast this) le_rfl hy1 hy2
  have hcore := (l3_core (l3N (i - 1)) M (Real.exp y) W W' _ _ hM1 (Real.exp_pos _).le hP hD.1 hD.2).1
  have hρN : 0 < s42rho ⌊M⌋₊ := s42rho_pos _
  have hfl : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM2
    rwa [Nat.floor_natCast] at this
  have hle : s42rho (l3N i) ≤ s42rho ⌊M⌋₊ := by
    have hge : l3N (i - 1) ≤ ⌊M⌋₊ := by
      have := Nat.floor_mono hM1
      rwa [Nat.floor_natCast] at this
    exact s42rho_anti _ _ hfl
  refine l3_arith_up hρN (s42rho_pos _).le ?_ hW hcore hU0 hU
  have hRpos : 0 ≤ R := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (s42rho_pos (l3N i))
    have := s42rho_pos (l3N (i - 1))
    linarith
  calc s42rho (l3N (i - 1)) ≤ R * s42rho (l3N i) := hR
    _ ≤ R * s42rho ⌊M⌋₊ := mul_le_mul_of_nonneg_left hle hRpos

/-- **the cell step (lower bound)**: as `l3_cell_up`, plus the window condition `y - log 4 ≥ t_i` on the whole cell. -/
theorem l3_cell_low (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (R W W' : ℝ)
    (hR : s42rho (l3N (i - 1)) ≤ R * s42rho (l3N i)) (hW' : 0 ≤ W')
    (hs1 : L3Inv Lt Ut i (j - i)) (hs2 : L3Inv Lt Ut i (j - i + 1))
    (hW1 : -W ≤ Lt i (j - i)) (hW2 : -W ≤ Lt i (j - i + 1))
    (hW1' : Ut i (j - i) ≤ W') (hW2' : Ut i (j - i + 1) ≤ W')
    (hprev : L3Inv Lt Ut (i - 1) j)
    (hwin : (i : ℝ) / 2 + Real.log 4 ≤ ((j : ℝ) - 1) / 2)
    (hL0 : Lt i j ≤ 0) (hL : Lt i j ≤ R * (Lt (i - 1) j - W') + W') :
    ∀ M y : ℝ, (l3N (i - 1) : ℝ) ≤ M → M ≤ (l3N i : ℝ) → ((j : ℝ) - 1) / 2 < y → y ≤ (j : ℝ) / 2 →
      Lt i j ≤ Dg M (Real.exp y) := by
  intro M y hM1 hM2 hy1 hy2
  have hP := l3_sub Lt Ut i j (by omega) hij M y W W' hM2 hy1 hy2 hs1 hs2 hW1 hW2 hW1' hW2'
  have hD := hprev (l3N (i - 1) : ℝ) y (by
      have : l3N (i - 1 - 1) ≤ l3N (i - 1) := by
        unfold l3N
        apply Nat.floor_mono
        apply Real.exp_le_exp.2
        have : ((i - 1 - 1 : ℕ) : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith
      exact_mod_cast this) le_rfl hy1 hy2
  have hcore := (l3_core (l3N (i - 1)) M (Real.exp y) W W' _ _ hM1 (Real.exp_pos _).le hP hD.1 hD.2).2
  have h4 : 4 * M ≤ Real.exp y := by
    have h1 : M ≤ Real.exp ((i : ℝ) / 2) :=
      hM2.trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : Real.exp ((i : ℝ) / 2 + Real.log 4) ≤ Real.exp y :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h2
    linarith
  have hρN : 0 < s42rho ⌊M⌋₊ := s42rho_pos _
  have hfl : ⌊M⌋₊ ≤ l3N i := by
    have := Nat.floor_mono hM2
    rwa [Nat.floor_natCast] at this
  have hle : s42rho (l3N i) ≤ s42rho ⌊M⌋₊ := s42rho_anti _ _ hfl
  refine l3_arith_low hρN (s42rho_pos _).le ?_ hW' (hcore h4) hL0 hL
  have hRpos : 0 ≤ R := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc (s42rho_pos (l3N i))
    have := s42rho_pos (l3N (i - 1))
    linarith
  calc s42rho (l3N (i - 1)) ≤ R * s42rho (l3N i) := hR
    _ ≤ R * s42rho ⌊M⌋₊ := mul_le_mul_of_nonneg_left hle hRpos

end
end WayTwoBuchstab
section WayTwoBuchstab
open Finset

noncomputable section
open Classical

-- ===== new in t36: the harmonic block =====

/-- `A M = ∑_{n ≤ M} 1/n`. -/
def l3A : ℕ → ℝ
  | 0 => 0
  | n + 1 => l3A n + 1 / ((n : ℝ) + 1)

theorem l3A_eq (M : ℕ) : l3A M = ∑ n ∈ Finset.Ioc 0 M, (1 : ℝ) / n := by
  induction M with
  | zero => simp [l3A]
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ← ih]
    simp [l3A]

theorem l3A_Ioc (m M : ℕ) (h : m ≤ M) :
    ∑ n ∈ Finset.Ioc m M, (1 : ℝ) / n = l3A M - l3A m := by
  rw [l3A_eq, l3A_eq, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) h]
  ring

/-- `e_n = A_n - log n` and its increments: `1/M - 1/m <= e_M - e_m <= 0` for `1 <= m <= M`. -/
theorem l3_e_bound (m M : ℕ) (hm : 1 ≤ m) (h : m ≤ M) :
    1 / (M : ℝ) - 1 / m ≤ (l3A M - Real.log M) - (l3A m - Real.log m) ∧
      (l3A M - Real.log M) - (l3A m - Real.log m) ≤ 0 := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hl : Real.log ((M : ℝ) + 1) = Real.log M + Real.log (((M : ℝ) + 1) / M) := by
      rw [← Real.log_mul hM0.ne' (by positivity)]
      congr 1; field_simp
    have h1 : Real.log (((M : ℝ) + 1) / M) ≤ ((M : ℝ) + 1) / M - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 - (((M : ℝ) + 1) / M)⁻¹ ≤ Real.log (((M : ℝ) + 1) / M) :=
      Real.one_sub_inv_le_log_of_pos (by positivity)
    have e1 : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
    have e2 : 1 - (((M : ℝ) + 1) / M)⁻¹ = 1 / ((M : ℝ) + 1) := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    have hA : l3A (M + 1) = l3A M + 1 / ((M : ℝ) + 1) := rfl
    push_cast
    rw [hA, hl]
    obtain ⟨ih1, ih2⟩ := ih
    constructor <;> linarith

/-- the base case: `|A_M - A_{M/4} - log 4| <= 4/(M+1)`. -/
theorem l3_base_harm (M : ℕ) : |l3A M - l3A (M / 4) - Real.log 4| ≤ 4 / ((M : ℝ) + 1) := by
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  by_cases hM : M < 16
  · rw [hl4]
    interval_cases M <;> (rw [abs_le]; simp only [l3A, Nat.reduceDiv]; constructor <;> norm_num <;> linarith)
  · push Not at hM
    set m := M / 4 with hmdef
    have hm4 : 4 ≤ m := by omega
    have hmM : 4 * m ≤ M := by omega
    have hMm : M < 4 * m + 4 := by omega
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have hmM' : 4 * (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hMm' : (M : ℝ) < 4 * m + 4 := by exact_mod_cast hMm
    obtain ⟨h1, h2⟩ := l3_e_bound m M (by omega) (by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have hM0 : (0 : ℝ) < M := by linarith
    have hlg : Real.log M = Real.log 4 + Real.log m + Real.log ((M : ℝ) / (4 * m)) := by
      rw [← Real.log_mul (by norm_num) hm0.ne', ← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hv1 : 0 ≤ Real.log ((M : ℝ) / (4 * m)) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hv2 : Real.log ((M : ℝ) / (4 * m)) ≤ ((M : ℝ) - 4 * m) / (4 * m) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / (4 * m) by positivity)
      have e : (M : ℝ) / (4 * m) - 1 = ((M : ℝ) - 4 * m) / (4 * m) := by field_simp
      linarith
    have hMm3 : (M : ℝ) ≤ 4 * m + 3 := by exact_mod_cast (by omega : M ≤ 4 * m + 3)
    have hj0 : 0 ≤ (M : ℝ) - 4 * m := by linarith
    have hj3 : 0 ≤ 4 * (m : ℝ) + 3 - M := by linarith
    have hup : ((M : ℝ) - 4 * m) / (4 * m) ≤ 4 / ((M : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hj0 (show (0 : ℝ) ≤ M + 1 by linarith), mul_nonneg hj3 (show (0 : ℝ) ≤ M + 1 by linarith)]
    have hlow : 1 / (m : ℝ) - 1 / M ≤ 4 / ((M : ℝ) + 1) := by
      rw [div_sub_div _ _ hm0.ne' hM0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hj0 hj3, mul_nonneg (show (0 : ℝ) ≤ 3 * m + 4 by linarith) hj3,
        mul_nonneg (show (0 : ℝ) ≤ m by linarith) (show (0 : ℝ) ≤ m - 4 by linarith)]
    rw [abs_le]
    constructor <;> linarith

-- ===== the sieved block =====

/-- `H_S(R) = ∑_{R/4 < m ≤ R, no prime of S divides m} 1/m` (natural-number form of `H`). -/
def l3HS (S : Finset ℕ) (R : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m), (1 : ℝ) / m

theorem l3HS_empty (R : ℕ) : l3HS ∅ R = l3A R - l3A (R / 4) := by
  unfold l3HS
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true]
  exact l3A_Ioc _ _ (Nat.div_le_self _ _)

/-- one prime: `H_{S ∪ {q}}(R) = H_S(R) - (1/q) H_S(R/q)` (`q` prime, coprime to the primes of `S`). -/
theorem l3HS_insert (S : Finset ℕ) (q : ℕ) (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime) (hqS : q ∉ S) (R : ℕ) :
    l3HS (insert q S) R = l3HS S R - (1 / (q : ℝ)) * l3HS S (R / q) := by
  have hq0 : 0 < q := hq.pos
  unfold l3HS
  set F := (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m) with hF
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun m : ℕ => q ∣ m) (fun m => (1 : ℝ) / m)
  have e1 : (Finset.Ioc (R / 4) R).filter (fun m : ℕ => ∀ p ∈ insert q S, ¬ p ∣ m)
      = F.filter (fun m => ¬ q ∣ m) := by
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have e2 : F.filter (fun m => q ∣ m) = ((Finset.Ioc (R / q / 4) (R / q)).filter
      (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m)).image (fun n => q * n) := by
    ext m
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨n, rfl⟩⟩
      refine ⟨n, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hq0]
        have : n * 4 * q = q * n * 4 := by ring
        omega
      · rw [Nat.le_div_iff_mul_le hq0]; linarith
      · intro p hp hpn
        exact h3 p hp (Dvd.dvd.mul_left hpn q)
    · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right q n⟩
      · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [Nat.div_lt_iff_lt_mul (by norm_num), Nat.div_lt_iff_lt_mul hq0] at h1
        have : n * 4 * q = q * n * 4 := by ring
        omega
      · rw [Nat.le_div_iff_mul_le hq0] at h2; linarith
      · intro p hp hpn
        have hpp := hS p hp
        rcases (Nat.Prime.dvd_mul hpp).1 hpn with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hpp hq).1 h
          exact hqS (this ▸ hp)
        · exact h3 p hp h
  rw [e1]
  rw [e2, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq0 h)] at hsplit
  have e3 : ∑ n ∈ (Finset.Ioc (R / q / 4) (R / q)).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m),
      (1 : ℝ) / ((q * n : ℕ) : ℝ)
      = (1 / (q : ℝ)) * ∑ n ∈ (Finset.Ioc (R / q / 4) (R / q)).filter (fun m : ℕ => ∀ p ∈ S, ¬ p ∣ m),
          (1 : ℝ) / n := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [one_div_mul_one_div]
  rw [e3] at hsplit
  linarith

theorem l3HS_err (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (R : ℕ) :
    |l3HS S R - Real.log 4 * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [l3HS_empty]; simpa using l3_base_harm R
  | insert q S hqS ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hq : q.Prime := hS q (Finset.mem_insert_self _ _)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    rw [l3HS_insert S q hq hS' hqS R, Finset.prod_insert hqS, Finset.card_insert_of_notMem hqS]
    have h1 := ih hS' R
    have h2 := ih hS' (R / q)
    set P := ∏ p ∈ S, (1 - 1 / (p : ℝ))
    have hRq : ((R : ℝ) + 1) ≤ q * ((R / q : ℕ) + 1 : ℝ) := by
      have : R + 1 ≤ q * (R / q + 1) := by
        have := Nat.lt_mul_div_succ R hq.pos
        omega
      exact_mod_cast this
    have h3 : 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1))) ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by
      have hp2 : (0 : ℝ) < 2 ^ S.card := by positivity
      have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
      have hRq1 : (0 : ℝ) < ((R / q : ℕ) : ℝ) + 1 := by positivity
      have : 1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1)) ≤ 4 / ((R : ℝ) + 1) := by
        have e : 1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1)) = 4 / (q * (((R / q : ℕ) : ℝ) + 1)) := by
          field_simp
        rw [e, div_le_div_iff₀ (by positivity) hR1]
        nlinarith
      calc 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1)))
          = 2 ^ S.card * (1 / (q : ℝ) * (4 / (((R / q : ℕ) : ℝ) + 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hp2.le
    have e : l3HS S R - 1 / (q : ℝ) * l3HS S (R / q) - Real.log 4 * ((1 - 1 / (q : ℝ)) * P)
        = (l3HS S R - Real.log 4 * P) - 1 / (q : ℝ) * (l3HS S (R / q) - Real.log 4 * P) := by ring
    rw [e, pow_succ]
    calc _ ≤ |l3HS S R - Real.log 4 * P| + |1 / (q : ℝ) * (l3HS S (R / q) - Real.log 4 * P)| :=
          abs_sub _ _
      _ ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) + 1 / (q : ℝ) * (2 ^ S.card * (4 / (((R / q : ℕ) : ℝ) + 1))) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (q : ℝ))]
          gcongr
      _ ≤ 2 ^ S.card * (4 / ((R : ℝ) + 1)) + 2 ^ S.card * (4 / ((R : ℝ) + 1)) := by linarith
      _ = _ := by ring

-- ===== H = H_S =====

theorem l3_H_eq (T x : ℝ) (hT : 0 ≤ T) (hx : 4 ≤ x) :
    H T x = l3HS ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) ⌊x⌋₊ := by
  unfold H l3HS
  apply Finset.sum_congr _ (fun _ _ => rfl)
  have hR4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_range]
  have hlt : x < 4 * (m : ℝ) ↔ ⌊x⌋₊ / 4 < m := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num), mul_comm m 4, Nat.floor_lt (by linarith)]
    push_cast
    exact Iff.rfl
  have hr : rough T m ↔ ∀ p, (p < ⌊T⌋₊ + 1 ∧ p.Prime) → ¬ p ∣ m := by
    unfold rough
    constructor
    · intro h p ⟨hp1, hp2⟩ hd
      have := h p hp2 hd
      have := (Nat.floor_lt hT).2 this
      omega
    · intro h p hp hd
      by_contra hcon
      push Not at hcon
      apply h p ⟨?_, hp⟩ hd
      have := Nat.le_floor hcon
      omega
  rw [hlt, hr]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4, h5⟩
    exact ⟨⟨h4, h3⟩, h5⟩
  · rintro ⟨⟨h4, h3⟩, h5⟩
    exact ⟨⟨by omega, h3⟩, h4, h5⟩

/-- **L3.0, exact level.** `T ≥ 0`, `x ≥ 4`, `k = π(⌊T⌋)`:  `|D_T(x)| ≤ 4 · 2^k / (x · b · ρ_⌊T⌋)`. -/
theorem l3_base_exact (T x : ℝ) (hT : 0 ≤ T) (hx : 4 ≤ x) :
    |Dg T x| ≤ 4 * 2 ^ (Nat.primeCounting ⌊T⌋₊) / (x * Real.log 4 * s42rho ⌊T⌋₊) := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hρ := s42rho_pos ⌊T⌋₊
  have hx0 : 0 < x := by linarith
  set S := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hcard : S.card = Nat.primeCounting ⌊T⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hprod : ∏ p ∈ S, (1 - 1 / (p : ℝ)) = s42rho ⌊T⌋₊ := rfl
  have herr := l3HS_err S hSp ⌊x⌋₊
  rw [← l3_H_eq T x hT hx, hprod, hcard] at herr
  have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hDg : Dg T x = (H T x - Real.log 4 * s42rho ⌊T⌋₊) / (Real.log 4 * s42rho ⌊T⌋₊) := by
    unfold Dg; field_simp
  rw [hDg, abs_div, abs_of_pos (by positivity : 0 < Real.log 4 * s42rho ⌊T⌋₊)]
  have h4 : (2 : ℝ) ^ Nat.primeCounting ⌊T⌋₊ * (4 / ((⌊x⌋₊ : ℝ) + 1)) ≤ 2 ^ Nat.primeCounting ⌊T⌋₊ * (4 / x) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hx0 hfl.le
  calc _ ≤ 2 ^ Nat.primeCounting ⌊T⌋₊ * (4 / x) / (Real.log 4 * s42rho ⌊T⌋₊) := by
        apply div_le_div_of_nonneg_right (herr.trans h4) (by positivity)
    _ = _ := by field_simp

/-- **L3.0, the Legendre base lemma.** `N0 = ⌊e^3⌋ = 20` (k = π(N0) = 8, 2^8 divisors) or any level `N0`:
for `0 ≤ T ≤ N0`, `x ≥ 4`:  `|D_T(x)| ≤ 4 · 2^{π(N0)} / (x · log 4 · ρ_{N0})`. -/
theorem l3_base (N0 : ℕ) (T x : ℝ) (hT0 : 0 ≤ T) (hT : T ≤ N0) (hx : 4 ≤ x) :
    |Dg T x| ≤ 4 * 2 ^ (Nat.primeCounting N0) / (x * Real.log 4 * s42rho N0) := by
  refine (l3_base_exact T x hT0 hx).trans ?_
  have hk : ⌊T⌋₊ ≤ N0 := Nat.floor_le_of_le hT
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := by linarith
  have h1 := s42rho_anti _ _ hk
  have h2 := s42rho_pos N0
  have h3 : (2 : ℝ) ^ Nat.primeCounting ⌊T⌋₊ ≤ 2 ^ Nat.primeCounting N0 :=
    pow_le_pow_right₀ (by norm_num) (Nat.monotone_primeCounting hk)
  apply div_le_div₀ (by positivity) (by linarith) (by positivity)
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- the number of divisors at the `e^3` level: `⌊e^3⌋ = 20`, `π(20) = 8`. -/
theorem l3_pi20 : Nat.primeCounting 20 = 8 := by decide +kernel

end
end WayTwoBuchstab

