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
import parts.R5L3GTail
import parts.R5L3Tail
import parts.R5Budget20c

/-!
# R5HTail (task t97, package P9)   module `parts.r5p9.R5HTail`
HTail part (htail_bundle_inv, sharpened integral, floor lemma, HTAsm, HTAsm2; L3Final l.8467-9059 without the `Budget20c.HTail` copy l.8957-8963, which
is in R5Budget20c) and the premise-free `l3_tail_final` (FinalJoin: GeoRatio, GeoDiag, row-40 premises proved by R5L3GeoRatio, R5L3GeoDiag, R5L3Join, R5L3Tail).
-/

section HTailPart
/-! ## the tail bound `HTail` (r > 21/5) from the table invariant -/

section L3GeoHTail
noncomputable section
open GeoT

/-- row maxima of the packed tables over the `KR+2` explicit rows (rows `40 .. 40+KR+1`, the last is `S`). -/
def rowMaxU (k : ℕ) : ℕ := (Finset.range (KR + 2)).sup (fun j => gl (rowsU.getD j 0) k)
def rowMaxL (k : ℕ) : ℕ := (Finset.range (KR + 2)).sup (fun j => gl (rowsL.getD j 0) k)
/-- suffix maximum over the cells `n .. NC+1` (antitone in `n`), scaled by `10^10`. -/
def Vn (n : ℕ) : ℕ := (Finset.Icc n (NC + 1)).sup rowMaxU
def Vr (n : ℕ) : ℝ := (Vn n : ℝ) / 10 ^ 10

/-- the step integral `∑_{j=72}^{NC} (V_j - V_{j+1})(q^{j+1} - 21/5)`. -/
def Iq : ℚ := ∑ j ∈ Finset.Ico 72 (NC + 1),
  (((Vn j : ℚ) - (Vn (j + 1) : ℚ)) / 10 ^ 10) * (((51 : ℚ) / 50) ^ (j + 1) - 21 / 5)

theorem Vn72_le : Vn 72 ≤ 1040000000 := by decide +kernel
theorem VnNC : Vn (NC + 1) = 10000 := by decide +kernel
theorem lowChk : ∀ n ∈ Finset.Icc 72 (NC + 1), 100 * rowMaxL n ≤ 364 * Vn n := by decide +kernel
theorem Iq_le : Iq ≤ 518 / 10000 := by decide +kernel

lemma Vn_anti {n m : ℕ} (h : n ≤ m) : Vn m ≤ Vn n := by
  unfold Vn
  exact Finset.sup_mono (Finset.Icc_subset_Icc_left h)

lemma tabU_le_Vr (i n : ℕ) (hn : n ≤ NC + 1) : tabU i n ≤ Vr n := by
  unfold tabU Vr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : gl (rowOf rowsU i) n ≤ rowMaxU n := by
    unfold rowOf rowMaxU
    exact Finset.le_sup (f := fun j => gl (rowsU.getD j 0) n) (Finset.mem_range.2 (by omega))
  have h2 : rowMaxU n ≤ Vn n := by
    unfold Vn
    exact Finset.le_sup (f := rowMaxU) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  exact_mod_cast h1.trans h2

lemma tabL_ge (i n : ℕ) : -((rowMaxL n : ℝ) / 10 ^ 10) ≤ tabL i n := by
  unfold tabL
  have h1 : gl (rowOf rowsL i) n ≤ rowMaxL n := by
    unfold rowOf rowMaxL
    exact Finset.le_sup (f := fun j => gl (rowsL.getD j 0) n) (Finset.mem_range.2 (by omega))
  have : (gl (rowOf rowsL i) n : ℝ) ≤ rowMaxL n := by exact_mod_cast h1
  have h3 : (gl (rowOf rowsL i) n : ℝ) / 10 ^ 10 ≤ (rowMaxL n : ℝ) / 10 ^ 10 :=
    div_le_div_of_nonneg_right this (by positivity)
  linarith

lemma tele (f : ℕ → ℝ) (a : ℕ) : ∀ b, a ≤ b → ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring

end
end L3GeoHTail

section L3GeoHTail2
noncomputable section
open GeoT MeasureTheory Set

/-- the exponential tail of the envelope (beyond the table and the `1e-6` floor): `10^-3 e^{-(r-21/5)/8}`. -/
def gTail (r : ℝ) : ℝ := (1 / 1000) * Real.exp (-((r - 21 / 5) / 8))

/-- the step weights `d_j = V_j - V_{j+1} ≥ 0`. -/
def gd (j : ℕ) : ℝ := Vr j - Vr (j + 1)

lemma gd_nonneg (j : ℕ) : 0 ≤ gd j := by
  unfold gd Vr
  have : (Vn (j + 1) : ℝ) ≤ Vn j := by exact_mod_cast Vn_anti (Nat.le_succ j)
  have h : (Vn (j + 1) : ℝ) / 10 ^ 10 ≤ (Vn j : ℝ) / 10 ^ 10 := div_le_div_of_nonneg_right this (by positivity)
  linarith

/-- THE ENVELOPE (antitone step function + exponential tail). -/
def gft (r : ℝ) : ℝ := gTail r + ∑ j ∈ Finset.Ico 72 (NC + 1), gd j * (if r ≤ gq ^ (j + 1) then 1 else 0)

lemma gTail_pos (r : ℝ) : 0 < gTail r := by unfold gTail; positivity

lemma gTail_anti : Antitone gTail := by
  intro a b hab
  unfold gTail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.2
  linarith

lemma gft_anti : Antitone gft := by
  intro a b hab
  unfold gft
  apply add_le_add (gTail_anti hab)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (gd_nonneg j)
  by_cases hb : b ≤ gq ^ (j + 1)
  · rw [if_pos hb, if_pos (hab.trans hb)]
  · rw [if_neg hb]; split_ifs <;> norm_num

lemma gft_sum_nonneg (r : ℝ) : 0 ≤ ∑ j ∈ Finset.Ico 72 (NC + 1), gd j * (if r ≤ gq ^ (j + 1) then 1 else 0) := by
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg (gd_nonneg j)
  split_ifs <;> norm_num

lemma gft_nonneg (r : ℝ) : 0 ≤ gft r := add_nonneg (gTail_pos r).le (gft_sum_nonneg r)

lemma Vr_le_of_le (n : ℕ) (hn : n ≤ NC + 1) : Vr (NC + 1) ≤ Vr n := by
  unfold Vr
  have : (Vn (NC + 1) : ℝ) ≤ Vn n := by exact_mod_cast Vn_anti hn
  exact div_le_div_of_nonneg_right this (by positivity)

lemma VrNC : Vr (NC + 1) = 1 / 10 ^ 6 := by
  unfold Vr; rw [VnNC]; norm_num

lemma gd_sum (a : ℕ) (ha : a ≤ NC + 1) : ∑ j ∈ Finset.Ico a (NC + 1), gd j = Vr a - Vr (NC + 1) := by
  unfold gd; exact tele Vr a (NC + 1) ha

/-- upper bound of the envelope. -/
lemma gft_le (r : ℝ) : gft r ≤ gTail r + (Vr 72 - Vr (NC + 1)) := by
  unfold gft
  refine add_le_add (le_refl _) ?_
  rw [← gd_sum 72 (by unfold NC; omega)]
  apply Finset.sum_le_sum
  intro j _
  have := gd_nonneg j
  split_ifs <;> nlinarith

/-- lower bound of the envelope: `V_n - V_{NC+1} + tail` as soon as `r ≤ q^{n+1}`. -/
lemma gft_ge (r : ℝ) (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ NC + 1) (hr : r ≤ gq ^ (n + 1)) :
    gTail r + (Vr n - Vr (NC + 1)) ≤ gft r := by
  unfold gft
  refine add_le_add (le_refl _) ?_
  rw [← gd_sum n hn2]
  calc ∑ j ∈ Finset.Ico n (NC + 1), gd j
      = ∑ j ∈ Finset.Ico n (NC + 1), gd j * (if r ≤ gq ^ (j + 1) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_Ico.1 hj
        have : gq ^ (n + 1) ≤ gq ^ (j + 1) := pow_le_pow_right₀ gq_gt_one.le (by omega)
        rw [if_pos (hr.trans this)]; ring
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Ico_subset_Ico hn1 le_rfl
        · intro j _ _
          apply mul_nonneg (gd_nonneg j)
          split_ifs <;> norm_num

end
end L3GeoHTail2

/-!
# HTail (task t62): `htail_bundle` -- the r > 21/5 tail bundle for the geometric envelope `gft` (Budget20c.HTail w2D gft)

Standalone (Mathlib only).  Everything up to `end L3GeoHTail2` is parts/l3geo/L3Geo.lean copied VERBATIM (defs `w2D w2rho s42rho Dg gft gTail gd Vn Vr Iq gq`, the tables,
`GeoRatio GeoDiag GeoBridge GeoTail GeoTailCell`, `geo_inv`, the envelope lemmas); the new part (t62) follows `end L3GeoHTail2`:
* `gft_integral` (copy of parts/l3gint/L3GInt.lean with the literal SHARPENED to 598/10000: step integral Iq <= .0518 + tail .008),
* `H_floor`, `Dg_floor` (copy of L3Read), `exists_level` (row i >= 40 with t_{i-1} <= t <= t_i), `cell_core` (cell lookup: z = r t + s, s in [0,3/2], gives either a table cell
  72 <= n <= NC+1 with r <= q^(n+1) and the table bounds of row i, or a tail height w > q^(NC+1) with the GeoTail bound),
* `up_conj` (up bound with gTail/2 to spare: covers the t > 20 conjunct and the t = 20 conjunct with margin 3/100 e^{-20(r-1)} <= gTail/2), `low_conj` (lower window, factor 91/25, kernel check `lowChk`),
* `htail_bundle_inv`, `htail_bundle`: ALL THREE conjuncts of `Budget20c.HTail w2D gft` are proved, plus antitone, 0 <= gft <= .104, integrable, integral <= 598/10000.
PREMISES of `htail_bundle`: GeoRatio, GeoDiag, GeoBridge, GeoTailCell (as in the spec) AND `GeoTail` (needed for the cells n > NC+1, i.e. r > q^(NC+1) ~ 30.7: GeoTailCell only covers the single cell NC+1).
`htail_bundle_inv (hinv : ∀ i ≥ 40, ∀ n, 1 ≤ n → n ≤ NC+1 → GInv tabL tabU i n) (hTl : GeoTail)` is the version for parts/l3gbridge/L3GTail.lean's `geo_inv_full`/`geoTail_full`.
Lean pitfall found: a binder whose type is `gq ^ NC < _` (or any `<` on reals with the literal-valued power) breaks the linter constructorNameAsVariable (max recursion) and the unifier;
`≤` and equalities `c = gq ^ NC` are fine, so the numerics use an abstract `c`.
-/

open Finset MeasureTheory

/-! ## sharpened integral (t62) -/
section HTInt
noncomputable section
open GeoT

lemma gTail_eq (r : ℝ) : gTail r = (Real.exp (21 / 40) / 1000) * Real.exp ((-1 / 8 : ℝ) * r) := by
  unfold gTail
  have : -((r - 21 / 5) / 8) = (21 / 40 : ℝ) + (-1 / 8 : ℝ) * r := by ring
  rw [this, Real.exp_add]; ring

lemma gTail_int : IntegrableOn gTail (Set.Ioi (21 / 5)) ∧ ∫ r in Set.Ioi (21 / 5 : ℝ), gTail r = 8 / 1000 := by
  have hfun : gTail = fun r => (Real.exp (21 / 40) / 1000) * Real.exp ((-1 / 8 : ℝ) * r) := funext gTail_eq
  rw [hfun]
  refine ⟨(integrableOn_exp_mul_Ioi (by norm_num) _).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  have : Real.exp ((-1 / 8 : ℝ) * (21 / 5)) = (Real.exp (21 / 40))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; norm_num
  rw [this]
  have hp := Real.exp_pos (21 / 40 : ℝ)
  field_simp

lemma step_int (b : ℝ) (hb : 21 / 5 ≤ b) (c : ℝ) :
    IntegrableOn (fun r : ℝ => c * (if r ≤ b then (1 : ℝ) else 0)) (Set.Ioi (21 / 5)) ∧
    ∫ r in Set.Ioi (21 / 5 : ℝ), c * (if r ≤ b then (1 : ℝ) else 0) = c * (b - 21 / 5) := by
  have hf : (fun r : ℝ => c * (if r ≤ b then (1 : ℝ) else 0)) = (Set.Iic b).indicator (fun _ => c) := by
    funext r
    by_cases h : r ≤ b <;> simp [Set.indicator, h]
  rw [hf]
  have hi : Set.Ioi (21 / 5 : ℝ) ∩ Set.Iic b = Set.Ioc (21 / 5) b := by
    ext x; simp [Set.mem_Ioc, and_comm]
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.IntegrableOn, MeasureTheory.integrable_indicator_iff measurableSet_Iic,
      MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hi]
    exact integrableOn_const (s := Set.Ioc (21 / 5) b) (by simp)
  · rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, hi]
    simp [Real.volume_real_Ioc, hb, mul_comm]

lemma gq_pow_ge (j : ℕ) (hj : 72 ≤ j) : (21 / 5 : ℝ) ≤ gq ^ (j + 1) := by
  have h73 : (21 / 5 : ℝ) ≤ gq ^ 73 := by unfold gq; norm_num
  exact h73.trans (pow_le_pow_right₀ gq_gt_one.le (by omega))

lemma Iq_cast : (Iq : ℝ) = ∑ j ∈ Finset.Ico 72 (NC + 1), gd j * (gq ^ (j + 1) - 21 / 5) := by
  unfold Iq gd Vr gq
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- (a) the SHARPENED integral bound: `∫_{r>21/5} gft ≤ .0598` (step integral `Iq ≤ .0518` + tail `.008`). -/
theorem gft_integral : IntegrableOn gft (Set.Ioi (21 / 5)) ∧ ∫ r in Set.Ioi (21 / 5 : ℝ), gft r ≤ 598 / 10000 := by
  obtain ⟨hT1, hT2⟩ := gTail_int
  have hs : ∀ j ∈ Finset.Ico 72 (NC + 1),
      IntegrableOn (fun r : ℝ => gd j * (if r ≤ gq ^ (j + 1) then (1 : ℝ) else 0)) (Set.Ioi (21 / 5)) := by
    intro j hj
    exact (step_int _ (gq_pow_ge j (Finset.mem_Ico.1 hj).1) (gd j)).1
  have hfun : gft = fun r => gTail r + ∑ j ∈ Finset.Ico 72 (NC + 1), gd j * (if r ≤ gq ^ (j + 1) then (1 : ℝ) else 0) := rfl
  have hsum : IntegrableOn (fun r : ℝ => ∑ j ∈ Finset.Ico 72 (NC + 1), gd j * (if r ≤ gq ^ (j + 1) then (1 : ℝ) else 0))
      (Set.Ioi (21 / 5)) := integrable_finsetSum _ hs
  refine ⟨by rw [hfun]; exact hT1.add hsum, ?_⟩
  rw [hfun]
  rw [integral_add hT1 hsum, hT2, integral_finsetSum _ hs]
  have h1 : ∑ j ∈ Finset.Ico 72 (NC + 1), ∫ r in Set.Ioi (21 / 5 : ℝ), gd j * (if r ≤ gq ^ (j + 1) then (1 : ℝ) else 0)
      = (Iq : ℝ) := by
    rw [Iq_cast]
    apply Finset.sum_congr rfl
    intro j hj
    exact (step_int _ (gq_pow_ge j (Finset.mem_Ico.1 hj).1) (gd j)).2
  rw [h1]
  have h2 : (Iq : ℝ) ≤ 518 / 10000 := by
    have := (Rat.cast_le (K := ℝ)).2 Iq_le
    push_cast at this
    exact this
  linarith

end
end HTInt

/-! ## floor lemma, level lookup, numerics -/
section HTRead
noncomputable section
open Classical GeoT

theorem H_floor (T x : ℝ) (hT : 0 ≤ T) : H T x = H (⌊T⌋₊ : ℝ) x := by
  have h : rough T = rough (⌊T⌋₊ : ℝ) := by
    funext m
    apply propext
    unfold rough
    constructor
    · intro h p hp hpm
      have := h p hp hpm
      exact_mod_cast (Nat.floor_lt hT).2 this
    · intro h p hp hpm
      have := h p hp hpm
      exact (Nat.floor_lt hT).1 (by exact_mod_cast this)
  unfold H
  rw [h]

theorem Dg_floor (T x : ℝ) (hT : 0 ≤ T) : Dg T x = Dg (⌊T⌋₊ : ℝ) x := by
  unfold Dg
  rw [H_floor T x hT, Nat.floor_natCast]

/-- (c)(d) for `t ≥ 20` there is a row `i ≥ 40` with `t_{i-1} ≤ t ≤ t_i`. -/
lemma exists_level (t : ℝ) (ht : 20 ≤ t) : ∃ i : ℕ, 40 ≤ i ∧ gτ (i - 1) ≤ t ∧ t ≤ gτ i := by
  have hex : ∃ i : ℕ, t ≤ gτ i := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / 20) gq_gt_one
    refine ⟨m + 40, ?_⟩
    unfold gτ
    rw [show m + 40 - 40 = m by omega]
    have := (div_lt_iff₀ (by norm_num : (0:ℝ) < 20)).1 hm
    linarith
  have hspec := Nat.find_spec hex
  set i0 := Nat.find hex with hi0
  by_cases h : 41 ≤ i0
  · refine ⟨i0, by omega, ?_, hspec⟩
    have := Nat.find_min hex (show i0 - 1 < i0 by omega)
    push Not at this
    exact this.le
  · refine ⟨40, le_refl _, ?_, ?_⟩
    · have : gτ (40 - 1) = 20 := by unfold gτ; norm_num
      rw [this]; exact ht
    · have h1 : gτ i0 = 20 := by
        unfold gτ
        rw [show i0 - 40 = 0 by omega]; norm_num
      have h2 : gτ 40 = 20 := by unfold gτ; norm_num
      rw [h2]; rw [h1] at hspec; exact hspec

lemma gτ_le_q (i : ℕ) (hi : 40 ≤ i) : gτ i ≤ gq * gτ (i - 1) := by
  by_cases h : 41 ≤ i
  · rw [gτ_pred i h]
  · have h40 : i = 40 := by omega
    subst h40
    have : gτ (40 - 1) = 20 := by unfold gτ; norm_num
    have h2 : gτ 40 = 20 := by unfold gτ; norm_num
    rw [this, h2]; unfold gq; norm_num

-- NOTE: no hypothesis of the form `gq ^ (big literal) < _` may be introduced as a binder (linter constructorNameAsVariable
-- fails with max recursion); the numerics are stated with an abstract `x ≤ gq ^ n` instead.
theorem lt71 (n : ℕ) (hn : n ≤ 71) (x : ℝ) (hx : x ≤ gq ^ n) : x < 21 / 5 / gq :=
  lt_of_le_of_lt (hx.trans (pow_le_pow_right₀ gq_gt_one.le hn)) (by unfold gq; norm_num)

theorem le174 (n : ℕ) (hn : n ≤ 174) (x : ℝ) (hx : x ≤ gq ^ n) : x ≤ 32 :=
  (hx.trans (pow_le_pow_right₀ gq_gt_one.le hn)).trans (by unfold gq; norm_num)

theorem le172 (x : ℝ) (hx : x = gq ^ NC) : x ≤ 35 :=
  hx.le.trans (by unfold gq NC; norm_num)

lemma r_le_32 (n : ℕ) (hn : n ≤ NC + 1) (r : ℝ) (hr : r ≤ gq ^ (n + 1)) : r ≤ 32 :=
  le174 (n + 1) (by unfold NC at hn; omega) r hr

lemma c_le_pow (c : ℝ) (hc : c = gq ^ NC) (k : ℕ) (hk : NC + 1 ≤ k) : c * gq ≤ gq ^ k := by
  rw [hc, ← pow_succ]; exact pow_le_pow_right₀ gq_gt_one.le hk

lemma c_le_pow' (c : ℝ) (hc : c = gq ^ NC) (k : ℕ) (hk : NC + 1 ≤ k) : c ≤ gq ^ k := by
  rw [hc]; exact pow_le_pow_right₀ gq_gt_one.le (by omega)

end
end HTRead

open Finset MeasureTheory

section HTCell
noncomputable section
open Classical GeoT

lemma tail_pack (hTl : GeoTail) (i : ℕ) (hi : 40 ≤ i) (M y c : ℝ) (hc : c = gq ^ NC)
    (h1 : (gN (i - 1) : ℝ) ≤ M) (h2 : M ≤ (gN i : ℝ)) (hy : gτ i * c < y) :
    |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - c)) := by
  have key := hTl i hi M y h1 h2 (by rw [← hc]; exact hy)
  rw [hc]; exact key

/-- the cell lookup (b): for `t ≥ 20`, `z = r t + s` (`0 ≤ s ≤ 3/2`), `r > 21/5`: either a table cell `72 ≤ n ≤ NC+1`
with `r ≤ q^(n+1)` (and the table bounds of some row `i`), or a tail height `w = z/t_i > q^(NC+1)` with the `GeoTail` bound. -/
lemma cell_core (hinv : ∀ i, 40 ≤ i → ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n) (hTl : GeoTail)
    (t s r : ℝ) (ht : 20 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 2) (hr : 21 / 5 < r) :
    (∃ i n : ℕ, 72 ≤ n ∧ n ≤ NC + 1 ∧ r ≤ gq ^ (n + 1) ∧
        tabL i n ≤ Dg (Real.exp t) (Real.exp (r * t + s)) ∧ Dg (Real.exp t) (Real.exp (r * t + s)) ≤ tabU i n) ∨
    (∃ w c : ℝ, c = gq ^ NC ∧ c * gq < w ∧ r / gq ≤ w ∧ w ≤ r + 3 / 40 ∧
        |Dg (Real.exp t) (Real.exp (r * t + s))| ≤ 1 / 10 ^ 6 * Real.exp (-(w - c))) := by
  obtain ⟨i, hi, h1, h2⟩ := exists_level t ht
  have hτ := gτ_pos i
  have hτ20 := gτ_ge i
  have hgq := gq_pos
  have hgq1 := gq_gt_one
  have hτq : gτ i ≤ gq * t := (gτ_le_q i hi).trans (mul_le_mul_of_nonneg_left h1 hgq.le)
  set τ := gτ i with hτdef
  set y := r * t + s with hy
  have hr0 : 0 < r := by linarith
  have hw1 : r / gq ≤ y / τ := by
    rw [div_le_div_iff₀ hgq hτ]
    nlinarith
  have hw2 : y / τ ≤ r + 3 / 40 := by
    rw [div_le_iff₀ hτ]
    nlinarith
  have hex : ∃ m : ℕ, y / τ ≤ gq ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (y / τ) gq_gt_one
    exact ⟨m, hm.le⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ y / τ ≤ gq ^ k := fun k hk => Nat.find_min hex hk
  set n := Nat.find hex with hn
  have hrg : (21 / 5 : ℝ) / gq < r / gq := div_lt_div_of_pos_right hr hgq
  have hn72 : 72 ≤ n := by
    by_contra hlt
    push Not at hlt
    have := lt71 n (by omega) (y / τ) hspec
    linarith
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hcell1 : gq ^ k < y / τ := by
    have := hmin k (by omega)
    push Not at this
    exact this
  have hcell2 : y / τ ≤ gq ^ (k + 1) := by rw [← hk]; exact hspec
  have hM := (Real.exp_pos t).le
  have hD := Dg_floor (Real.exp t) (Real.exp y) hM
  have hM1 : (gN (i - 1) : ℝ) ≤ (⌊Real.exp t⌋₊ : ℝ) := by
    unfold gN
    exact_mod_cast Nat.floor_mono (Real.exp_le_exp.2 h1)
  have hM2 : (⌊Real.exp t⌋₊ : ℝ) ≤ (gN i : ℝ) := by
    unfold gN
    exact_mod_cast Nat.floor_mono (Real.exp_le_exp.2 h2)
  by_cases hnN : n ≤ NC + 1
  · left
    refine ⟨i, n, hn72, hnN, ?_, ?_⟩
    · have : r / gq ≤ gq ^ n := hw1.trans hspec
      rw [div_le_iff₀ hgq] at this
      calc r ≤ gq ^ n * gq := this
        _ = gq ^ (n + 1) := by rw [pow_succ]
    · have hc := hinv i hi n (by omega) hnN (⌊Real.exp t⌋₊ : ℝ) y hM1 hM2 (by
          rw [hk, pow_succ]
          have e : τ * (gq ^ k * gq) / gq = τ * gq ^ k := by field_simp
          rw [e]
          have := (lt_div_iff₀ hτ).1 hcell1
          linarith) (by
          have := (div_le_iff₀ hτ).1 (hspec)
          linarith)
      rw [hD]; exact hc
  · right
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gq ^ NC := ⟨_, rfl⟩
    have hNk : NC + 1 ≤ k := by omega
    have hck := c_le_pow c hc k hNk
    have hck' := c_le_pow' c hc k hNk
    refine ⟨y / τ, c, hc, by linarith, hw1, hw2, ?_⟩
    have hyy : gτ i * c < y := by
      have := (lt_div_iff₀ hτ).1 (show c < y / τ by linarith)
      linarith
    rw [hD]
    exact tail_pack hTl i hi _ y c hc hM1 hM2 hyy

end
end HTCell

open Finset MeasureTheory

section HTAsm
noncomputable section
open Classical GeoT

theorem Vn72_le' : Vn 72 ≤ 1000000000 := by decide +kernel

lemma exp4_le : Real.exp 4 ≤ 100 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := (Real.exp_pos 1).le
  rw [h]
  calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1.le 4
    _ ≤ 100 := by norm_num

lemma gTail_lb (r : ℝ) (hr : r ≤ 32) : 1 / 10 ^ 5 ≤ gTail r := by
  unfold gTail
  have h1 : Real.exp (-4) ≤ Real.exp (-((r - 21 / 5) / 8)) := Real.exp_le_exp.2 (by linarith)
  have h2 : (1 : ℝ) / 100 ≤ Real.exp (-4) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 4)]
    simpa using exp4_le
  nlinarith

lemma gTail_le_milli (r : ℝ) (hr : 21 / 5 < r) : gTail r ≤ 1 / 1000 := by
  unfold gTail
  have : Real.exp (-((r - 21 / 5) / 8)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

lemma gTail_margin (r : ℝ) (hr : 21 / 5 < r) :
    3 / 100 * Real.exp (-(20 * (r - 1))) ≤ gTail r / 2 := by
  unfold gTail
  have e : Real.exp (-(20 * (r - 1))) =
      Real.exp (-((r - 21 / 5) / 8)) * Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h63 : Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) ≤ 1 / 60 := by
    have h1 : Real.exp (-(20 * (r - 1) - (r - 21 / 5) / 8)) ≤ Real.exp (-63) :=
      Real.exp_le_exp.2 (by linarith)
    have h2 : (60 : ℝ) ≤ Real.exp 63 := by
      have := Real.add_one_le_exp (63 : ℝ); linarith
    have h3 : Real.exp (-63) ≤ 1 / 60 := by
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 63) (by norm_num)]
      simpa using h2
    exact h1.trans h3
  rw [e]
  have hp := Real.exp_pos (-((r - 21 / 5) / 8))
  nlinarith

/-- case B (tail height): `|D| ≤ gTail r / 2`. -/
lemma tail_small (r w c d : ℝ) (hr : 21 / 5 < r) (hc : c ≤ 35) (hw : c * gq < w) (hrw : r / gq ≤ w)
    (hd : |d| ≤ 1 / 10 ^ 6 * Real.exp (-(w - c))) : |d| ≤ gTail r / 2 := by
  refine hd.trans ?_
  unfold gTail
  have hq : gq = 51 / 50 := rfl
  rw [hq] at hw hrw
  have hrw' : r ≤ w * (51 / 50) := by
    rw [div_le_iff₀ (by norm_num)] at hrw; exact hrw
  have e : Real.exp (-(w - c)) =
      Real.exp (-((r - 21 / 5) / 8)) * Real.exp (-(w - c) + (r - 21 / 5) / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-(w - c) + (r - 21 / 5) / 8) ≤ Real.exp 4 := Real.exp_le_exp.2 (by nlinarith)
  have h5 := exp4_le
  have hp := Real.exp_pos (-((r - 21 / 5) / 8))
  have h6 : Real.exp (-(w - c) + (r - 21 / 5) / 8) ≤ 100 := h4.trans h5
  rw [e]
  nlinarith

end
end HTAsm

open Finset MeasureTheory


section HTAsm2
noncomputable section
open Classical GeoT

lemma gft_ge_tail (r : ℝ) : gTail r ≤ gft r := by
  unfold gft
  have := gft_sum_nonneg r
  linarith

/-- case A: the table value is below the envelope, with `gTail/2` to spare. -/
lemma caseA_up (r : ℝ) (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ NC + 1) (hr : r ≤ gq ^ (n + 1)) :
    Vr n + gTail r / 2 ≤ gft r := by
  have h1 := gft_ge r n hn1 hn2 hr
  have h2 := gTail_lb r (r_le_32 n hn2 r hr)
  rw [VrNC] at h1
  linarith

lemma rowMaxL_le (n : ℕ) (hn1 : 72 ≤ n) (hn2 : n ≤ NC + 1) : (rowMaxL n : ℝ) / 10 ^ 10 ≤ 91 / 25 * Vr n := by
  have h := lowChk n (Finset.mem_Icc.2 ⟨hn1, hn2⟩)
  have h' : (100 : ℝ) * rowMaxL n ≤ 364 * Vn n := by exact_mod_cast h
  unfold Vr
  rw [div_le_iff₀ (by positivity)]
  have : (91 / 25 : ℝ) * ((Vn n : ℝ) / 10 ^ 10) * 10 ^ 10 = 91 / 25 * Vn n := by field_simp
  rw [this]
  linarith

theorem up_conj (hinv : ∀ i, 40 ≤ i → ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n) (hTl : GeoTail)
    (t : ℝ) (ht : 20 ≤ t) (r : ℝ) (hr : 21 / 5 < r) :
    Dg (Real.exp t) (Real.exp (r * t)) ≤ gft r - gTail r / 2 := by
  have hc := cell_core hinv hTl t 0 r ht le_rfl (by norm_num) hr
  rw [add_zero] at hc
  rcases hc with ⟨i, n, h1, h2, h3, _, h5⟩ | ⟨w, c, hc, hw, hrw, _, hd⟩
  · have := caseA_up r n h1 h2 h3
    have := tabU_le_Vr i n h2
    linarith
  · have := tail_small r w c _ hr (le172 c hc) hw hrw hd
    have h1 := le_abs_self (Dg (Real.exp t) (Real.exp (r * t)))
    have := gft_ge_tail r
    linarith

theorem low_conj (hinv : ∀ i, 40 ≤ i → ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n) (hTl : GeoTail)
    (t : ℝ) (ht : 20 ≤ t) (r : ℝ) (hr : 21 / 5 < r) :
    -(91 / 25 : ℝ) * gft r ≤ Dg (Real.exp t) (Real.exp (r * t + Real.log 4)) := by
  have hl4 : Real.log 4 < 1.3863 := g_log4
  have hl0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc := cell_core hinv hTl t (Real.log 4) r ht hl0.le (by linarith) hr
  rcases hc with ⟨i, n, h1, h2, h3, h4, _⟩ | ⟨w, c, hc, hw, hrw, _, hd⟩
  · have := caseA_up r n h1 h2 h3
    have := tabL_ge i n
    have := rowMaxL_le n h1 h2
    have := gTail_pos r
    linarith
  · have := tail_small r w c _ hr (le172 c hc) hw hrw hd
    have h1 := neg_abs_le (Dg (Real.exp t) (Real.exp (r * t + Real.log 4)))
    have := gft_ge_tail r
    have := gTail_pos r
    linarith

theorem htail_bundle_inv (hinv : ∀ i, 40 ≤ i → ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n) (hTl : GeoTail) :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft := by
  refine ⟨gft, gft_anti.antitoneOn _, fun r _ => gft_nonneg r, ?_, gft_integral.1, gft_integral.2, ?_, ?_, ?_⟩
  · intro r hr
    have h1 := gft_le r
    have h2 := gTail_le_milli r hr
    have h3 : Vr 72 ≤ 1 / 10 := by
      unfold Vr
      have : (Vn 72 : ℝ) ≤ 1000000000 := by exact_mod_cast Vn72_le'
      rw [div_le_iff₀ (by positivity)]; linarith
    have h4 : (0 : ℝ) ≤ Vr (NC + 1) := by unfold Vr; positivity
    linarith
  · intro t ht r hr
    have := up_conj hinv hTl t ht.le r hr
    have := gTail_pos r
    show Dg (Real.exp t) (Real.exp (r * t)) ≤ gft r
    linarith
  · intro r hr
    have h := up_conj hinv hTl 20 le_rfl r hr
    have := gTail_margin r hr
    show Dg (Real.exp 20) (Real.exp (r * 20)) ≤ gft r - 3 / 100 * Real.exp (-(20 * (r - 1)))
    linarith
  · intro t ht r hr
    exact low_conj hinv hTl t ht r hr

theorem htail_bundle (hG : GeoRatio) (hD : GeoDiag) (hB : GeoBridge) (hTc : GeoTailCell) (hTl : GeoTail) :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft :=
  htail_bundle_inv (geo_inv hG hD hB hTc) hTl

end
end HTAsm2

end HTailPart
theorem l3_htail_from_row40 (hG : GeoRatio) (hD : GeoDiag) (hJ : BridgeP.L3Row40Prem) (hT : BridgeP.L3TailRow40) :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft :=
  htail_bundle_inv (geo_inv_full hG hD (geoBridge_of_40 hJ hT) (tailI_40 hT)) (geoTail_final hG hD hJ hT)

/-! ## the join: premise-free `l3_tail_final` -/
section FinalJoin
noncomputable section

/-- `GeoRatio` (root text) from `RatioP.geo_ratio_holds` (same statement, own copy of `s42rho`). -/
theorem geo_ratio_final : GeoRatio := fun x y hx hxy => RatioP.geo_ratio_holds x y hx hxy

/-- `GeoDiag` (root text) from `DiagP.geo_diag_holds` (same statement, own copies of `gq gτ gN H Dg`). -/
theorem geo_diag_final : GeoDiag :=
  fun i hi M y h1 h2 h3 h4 => DiagP.geo_diag_holds i hi M y h1 h2 h3 h4

/-- `BridgeP.L3Row40Prem` from `JoinP.l3_inv_rows6_40 40`. -/
theorem row40_prem_final : BridgeP.L3Row40Prem :=
  fun j hj M y h1 h2 h3 h4 => JoinP.l3_inv_rows6_40 40 (by norm_num) le_rfl j hj M y h1 h2 h3 h4

/-- `BridgeP.L3TailRow40` from `JoinP.l3t_tail_row40`. -/
theorem row40_tail_final : BridgeP.L3TailRow40 :=
  fun M y h1 h2 h3 => JoinP.l3t_tail_row40 M y h1 h2 h3

/-- **THE TAIL, NO HYPOTHESES**. -/
theorem l3_tail_final :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft :=
  l3_htail_from_row40 geo_ratio_final geo_diag_final row40_prem_final row40_tail_final


end
end FinalJoin

