import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import TauCeti.NumberTheory.Mertens

/-!
# R5Mertens (task t79, package P8): `LibBridge.hbr`, Mertens + von Mangoldt bounds from PaperLib / TauCeti, no hypotheses
Module `parts.r5p8.R5Mertens`.  Source: parts/libbridge/HbrProved.lean (text unchanged apart from this header).
Namespaces LocalAF, MertensS, MertensPowers, WayTwoMertensBridge, LibBridge; root def `w2rho` (the ONLY definition of `w2rho` in the tree:
R5WinFrame imports this module).  Export: `LibBridge.hbr : ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t`.
MEASURED (lean -o, scratch tree): 51.7 s, 4,840,920 KB peak RSS, exit 0.
-/

section E1
open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators Interval Topology



namespace LocalAF

/-- The library constant (was a copy in the run-3 file). -/
noncomputable def vonMangoldtLogConst : ℝ := _root_.PaperLib.ArithmeticFunction.vonMangoldtLogConst

/-- First-order von Mangoldt reciprocal sum
$S_\Lambda(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} \Lambda(n) / n$. -/
noncomputable def vonMangoldtReciprocalSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)

/-- Second-order von Mangoldt logarithmic sum
$L_2(x) = \sum_{1 \le n \le \lfloor x \rfloor_+} (\Lambda(n) / n) \log(x / n)$. -/
noncomputable def vonMangoldtLogSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) * Real.log (x / (n : ℝ))

/-- First-order von Mangoldt remainder $E_1(x) = S_\Lambda(x) - \log x + \gamma$. -/
noncomputable def vonMangoldtErrorOne (x : ℝ) : ℝ :=
  vonMangoldtReciprocalSum x - Real.log x + Real.eulerMascheroniConstant

/-- Second-order von Mangoldt remainder
$E_2(c, x) = L_2(x) - (\frac{1}{2} \log^2 x - \gamma \log x + c)$. -/
noncomputable def vonMangoldtErrorTwo (c x : ℝ) : ℝ :=
  vonMangoldtLogSum x - (Real.log x ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log x + c)

/-- Sum representation of `vonMangoldtReciprocalSum`. -/
theorem vonMangoldtReciprocalSum_eq_sum (x : ℝ) :
    vonMangoldtReciprocalSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) := by rfl

/-- Sum representation of `vonMangoldtLogSum`. -/
theorem vonMangoldtLogSum_eq_sum (x : ℝ) :
    vonMangoldtLogSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) * Real.log (x / (n : ℝ)) := by rfl

/-- Expansion of `vonMangoldtErrorOne`. -/
theorem vonMangoldtErrorOne_eq (x : ℝ) :
    vonMangoldtErrorOne x =
      vonMangoldtReciprocalSum x - Real.log x + Real.eulerMascheroniConstant := by rfl

/-- Expansion of `vonMangoldtErrorTwo`. -/
theorem vonMangoldtErrorTwo_eq (c x : ℝ) :
    vonMangoldtErrorTwo c x =
      vonMangoldtLogSum x - (Real.log x ^ 2 / 2 - Real.eulerMascheroniConstant * Real.log x + c) :=
  by rfl

private lemma sum_Icc_split {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 b, f n = ∑ n ∈ Finset.Icc 1 a, f n + ∑ n ∈ Finset.Ioc a b, f n := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hunion : Finset.Icc 1 a ∪ Finset.Ioc a b = Finset.Icc 1 b := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma posLog_div_of_le {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Real.posLog (a / b) = Real.log (a / b) :=
  Real.posLog_eq_log
    (by rw [abs_of_nonneg (div_nonneg (by linarith) hb.le)]; exact (one_le_div hb).mpr hba)

private lemma posLog_div_of_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    Real.posLog (a / b) = 0 :=
  (Real.posLog_eq_zero_iff _).mpr
    (by rw [abs_of_nonneg (div_nonneg ha hb.le)]; exact (div_le_one hb).mpr hab)

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = (fun x ↦ ∑ i ∈ s, f i x) := by ext x; exact Finset.sum_apply x s f
  rwa [← heq]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_fun s hs), ih hs]

private lemma intervalIntegrable_const_div {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ C / t) volume a b :=
  ContinuousOn.intervalIntegrable (by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1]))

private lemma integral_const_div_eq {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, C / t) = C * Real.log (b / a) := by
  have hrew : (fun t : ℝ ↦ C / t) = (fun t : ℝ ↦ C * t⁻¹) := by ext t; rw [div_eq_mul_inv]
  rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

private lemma intervalIntegrable_vonMangoldtReciprocalSum_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ vonMangoldtReciprocalSum t / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact (integrableOn_mul_sum_Icc (fun n : ℕ ↦ Λ n / (n : ℝ)) (m := 1) ha.le
    (continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (by linarith [ht.1])).integrableOn_Icc).congr_fun
    (fun t _ ↦ by rw [vonMangoldtReciprocalSum_eq_sum]; ring) measurableSet_Icc

private lemma vonMangoldtLogSum_sub_eq_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    vonMangoldtLogSum b - vonMangoldtLogSum a = ∫ t in a..b, vonMangoldtReciprocalSum t / t := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set N : ℕ := ⌊b⌋₊
  set f : ℕ → ℝ → ℝ := fun n ↦ (Set.Ici (n : ℝ)).indicator (fun u : ℝ ↦ Λ n / (n : ℝ) / u)
  have hterm : ∀ t ∈ Set.Ioc a b,
      vonMangoldtReciprocalSum t / t = ∑ n ∈ Finset.Icc 1 N, f n t := by
    intro t ht; have ht0 : 0 < t := lt_trans ha ht.1
    rw [vonMangoldtReciprocalSum_eq_sum]
    rw [Finset.sum_div, sum_Icc_split (Nat.floor_mono ht.2) (fun n ↦ f n t)]
    have hleft : (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n t) = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, Λ n / (n : ℝ) / t :=
      Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem
        ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊t⌋₊).trans
          (Nat.floor_le ht0.le)) _
    have hright : (∑ n ∈ Finset.Ioc ⌊t⌋₊ N, f n t) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (by
        simp only [Set.mem_Ici, not_le]; exact (Nat.floor_lt ht0.le).mp (Finset.mem_Ioc.mp hn).1) _
    rw [hleft, hright, add_zero]
  have hint_ind : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable (f n) volume a b := fun n _ ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_const_div ha hab)).indicator measurableSet_Ici
  have hsingle : ∀ n ∈ Finset.Icc 1 N,
      (∫ t in a..b, f n t) =
        Λ n / (n : ℝ) * (Real.posLog (b / (n : ℝ)) - Real.posLog (a / (n : ℝ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_le_b : (n : ℝ) ≤ b :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ N).trans (Nat.floor_le hb.le)
    have hmeas_eq :
        (Set.Ioc a b ∩ Set.Ici (n : ℝ) : Set ℝ) =ᵐ[volume] Set.Ioc (max a (n : ℝ)) b := by
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ (n : ℝ) := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hae] with u hu
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, max_lt_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, lt_of_le_of_ne h3 hu.symm⟩, h2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2.le⟩⟩
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Ici,
      MeasureTheory.setIntegral_congr_set hmeas_eq,
      ← intervalIntegral.integral_of_le (max_le hab hn_le_b),
      integral_const_div_eq (lt_of_lt_of_le ha (le_max_left a _)) hb,
      posLog_div_of_le hn0 hn_le_b]
    by_cases hna : (n : ℝ) ≤ a
    · rw [max_eq_left hna, posLog_div_of_le hn0 hna,
        Real.log_div hb.ne' ha.ne', Real.log_div hb.ne' hn0.ne', Real.log_div ha.ne' hn0.ne']; ring
    · push Not at hna
      rw [max_eq_right hna.le, posLog_div_of_ge ha.le hn0 hna.le, sub_zero]
  have hsum_posLog : ∀ {u : ℝ}, 0 < u → u ≤ b →
      vonMangoldtLogSum u = ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ)) := by
    intro u hu hub; rw [vonMangoldtLogSum_eq_sum]
    rw [sum_Icc_split (Nat.floor_mono hub) (fun n ↦ Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ)))]
    have hleft : (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ))) =
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Λ n / (n : ℝ) * Real.log (u / (n : ℝ)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hn_le : (n : ℝ) ≤ u :=
          (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊u⌋₊).trans (Nat.floor_le hu.le)
        rw [posLog_div_of_le hn0 hn_le]
    have hright : (∑ n ∈ Finset.Ioc ⌊u⌋₊ N, Λ n / (n : ℝ) * Real.posLog (u / (n : ℝ))) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hu_lt : u < (n : ℝ) := (Nat.floor_lt hu.le).mp (Finset.mem_Ioc.mp hn).1
        rw [posLog_div_of_ge hu.le (lt_trans hu hu_lt) hu_lt.le, mul_zero]
    rw [hleft, hright, add_zero]
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hterm,
    ← intervalIntegral.integral_of_le hab, intervalIntegral_finset_sum (Finset.Icc 1 N) hint_ind,
    Finset.sum_congr rfl hsingle, hsum_posLog hb (le_refl b), hsum_posLog ha hab,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The first-order von Mangoldt reciprocal sum $S_\Lambda$ is monotone. -/
@[gcongr] theorem vonMangoldtReciprocalSum_mono {a b : ℝ} (hab : a ≤ b) :
    vonMangoldtReciprocalSum a ≤ vonMangoldtReciprocalSum b := by
  unfold vonMangoldtReciprocalSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
    fun n _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)

/-- The statement of `abs_vonMangoldtErrorTwo_le`
(VonMangoldtBounds.lean line 863), as a hypothesis. -/
def E2Bound : Prop :=
  ∀ {y : ℝ}, 10 ≤ y →
    |vonMangoldtErrorTwo vonMangoldtLogConst y| ≤
      3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3)

private lemma sqrt_100000_ge : (316 : ℝ) ≤ Real.sqrt 100000 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ 1 / (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.exp_neg] at h1
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ (Real.exp t)⁻¹ * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos t).ne'
  exact (le_div_iff₀' hpos).mpr h2

/-- Monotonicity transfer: a bound on $E_2(c, t)$ for $t \ge T_0$ yields an explicit bound on
$E_1(y)$ for $y \ge T_0 e^\delta$. -/
theorem abs_vonMangoldtErrorOne_le_of_errorTwo {c A B C T₀ δ y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hT₀ : 1 ≤ T₀) (hδ : 0 < δ)
    (hy : T₀ * Real.exp δ ≤ y)
    (hE2 : ∀ t, T₀ ≤ t → |vonMangoldtErrorTwo c t| ≤ A + B / Real.sqrt t + C / t) :
    |vonMangoldtErrorOne y| ≤
      δ / 2 + (2 / δ) * (A + B * Real.exp (δ / 2) / Real.sqrt y + C * Real.exp δ / y) := by
  have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hexp_ge1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hy_ge_T0 : T₀ ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  set y1 : ℝ := y * Real.exp (-δ); set y2 : ℝ := y * Real.exp δ
  set M : ℝ := A + B * Real.exp (δ / 2) / Real.sqrt y + C * Real.exp δ / y
  have hy1_ge : T₀ ≤ y1 := by
    have h1 := mul_le_mul_of_nonneg_right hy (Real.exp_pos (-δ)).le
    have h2 : T₀ * Real.exp δ * Real.exp (-δ) = T₀ := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hy1_pos : 0 < y1 := by linarith
  have hy1_le_y : y1 ≤ y := by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -δ ≤ 0)]
  have hy_le_y2 : y ≤ y2 := by nlinarith
  have hlog_y1 : Real.log y1 = Real.log y - δ := by
    rw [Real.log_mul hy0.ne' (Real.exp_pos (-δ)).ne', Real.log_exp]; ring
  have hlog_y2 : Real.log y2 = Real.log y + δ := by
    rw [Real.log_mul hy0.ne' hexp_pos.ne', Real.log_exp]
  have hlo_int : vonMangoldtLogSum y - vonMangoldtLogSum y1 ≤ δ * vonMangoldtReciprocalSum y := by
    rw [vonMangoldtLogSum_sub_eq_integral hy1_pos hy1_le_y,
      show δ * vonMangoldtReciprocalSum y = ∫ t in y1..y, vonMangoldtReciprocalSum y / t by
        rw [integral_const_div_eq hy1_pos hy0, Real.log_div hy0.ne' hy1_pos.ne', hlog_y1]; ring]
    exact intervalIntegral.integral_mono_on hy1_le_y
      (intervalIntegrable_vonMangoldtReciprocalSum_div hy1_pos hy1_le_y)
      (intervalIntegrable_const_div hy1_pos hy1_le_y) fun t ht ↦
        div_le_div_of_nonneg_right (vonMangoldtReciprocalSum_mono ht.2) (by linarith [ht.1])
  have hhi_int : δ * vonMangoldtReciprocalSum y ≤ vonMangoldtLogSum y2 - vonMangoldtLogSum y := by
    rw [vonMangoldtLogSum_sub_eq_integral hy0 hy_le_y2,
      show δ * vonMangoldtReciprocalSum y = ∫ t in y..y2, vonMangoldtReciprocalSum y / t by
        rw [integral_const_div_eq hy0 (by linarith), Real.log_div (by linarith) hy0.ne',
          hlog_y2]; ring]
    exact intervalIntegral.integral_mono_on hy_le_y2
      (intervalIntegrable_const_div hy0 hy_le_y2)
      (intervalIntegrable_vonMangoldtReciprocalSum_div hy0 hy_le_y2) fun t ht ↦
        div_le_div_of_nonneg_right (vonMangoldtReciprocalSum_mono ht.1) (by linarith [ht.1])
  have hbound_mono : ∀ t : ℝ, y1 ≤ t → A + B / Real.sqrt t + C / t ≤ M := by
    intro t ht
    have hsq_y1 : Real.sqrt y1 = Real.sqrt y / Real.exp (δ / 2) := by
      have hsq_exp : Real.sqrt (Real.exp (-δ)) = (Real.exp (δ / 2))⁻¹ := by
        rw [Real.exp_neg, Real.sqrt_inv, show Real.exp δ = Real.exp (δ / 2) ^ 2 by
          rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_pos _).le]
      rw [show y1 = y * Real.exp (-δ) from rfl, Real.sqrt_mul hy0.le, hsq_exp, ← div_eq_mul_inv]
    have hB_le : B / Real.sqrt t ≤ B * Real.exp (δ / 2) / Real.sqrt y := by
      have h1 := div_le_div_of_nonneg_left hB (Real.sqrt_pos.mpr hy1_pos) (Real.sqrt_le_sqrt ht)
      rwa [hsq_y1, div_div_eq_mul_div] at h1
    have hC_le : C / t ≤ C * Real.exp δ / y := by
      have h1 := div_le_div_of_nonneg_left hC hy1_pos ht
      have h2 : C / y1 = C * Real.exp δ / y := by
        simp only [y1, Real.exp_neg]; field_simp [hy0.ne', hexp_pos.ne']
      linarith
    linarith
  have hE2_y1 := abs_le.mp ((hE2 y1 hy1_ge).trans (hbound_mono y1 (le_refl y1)))
  have hE2_y := abs_le.mp ((hE2 y hy_ge_T0).trans (hbound_mono y hy1_le_y))
  have hE2_y2 := abs_le.mp ((hE2 y2 (hy_ge_T0.trans hy_le_y2)).trans
    (hbound_mono y2 (hy1_le_y.trans hy_le_y2)))
  have hdiff_hi : vonMangoldtLogSum y2 - vonMangoldtLogSum y =
      δ * (Real.log y - Real.eulerMascheroniConstant) + δ ^ 2 / 2 +
        vonMangoldtErrorTwo c y2 - vonMangoldtErrorTwo c y := by
    rw [vonMangoldtErrorTwo_eq, vonMangoldtErrorTwo_eq, hlog_y2]; ring
  have hdiff_lo : vonMangoldtLogSum y - vonMangoldtLogSum y1 =
      δ * (Real.log y - Real.eulerMascheroniConstant) - δ ^ 2 / 2 +
        vonMangoldtErrorTwo c y - vonMangoldtErrorTwo c y1 := by
    rw [vonMangoldtErrorTwo_eq, vonMangoldtErrorTwo_eq, hlog_y1]; ring
  have hM0 : 0 ≤ M := by positivity
  have habs_mul : |δ * vonMangoldtErrorOne y| ≤ δ ^ 2 / 2 + 2 * M :=
    abs_le.mpr ⟨by rw [vonMangoldtErrorOne_eq]; linarith, by rw [vonMangoldtErrorOne_eq]; linarith⟩
  rw [abs_mul, abs_of_pos hδ] at habs_mul
  have hdiv := (le_div_iff₀' hδ).mpr habs_mul
  have hrhs : (δ ^ 2 / 2 + 2 * M) / δ = δ / 2 + (2 / δ) * M := by field_simp [hδ.ne']
  linarith



theorem e1_bound (hE : E2Bound) {y : ℝ} (hy : 100000 ≤ y) :
    |vonMangoldtErrorOne y| ≤ 97 / 2800 + (13 : ℝ) / Real.sqrt y := by
  have hδ : (0 : ℝ) < 7 / 200 := by norm_num
  have hexp_d : Real.exp (7 / 200 : ℝ) ≤ 200 / 193 := by
    simpa [show (1 : ℝ) - 7 / 200 = 193 / 200 by norm_num] using
      exp_le_inv_one_sub (t := 7 / 200) (by norm_num)
  have hexp_dh : Real.exp ((7 / 200 : ℝ) / 2) ≤ 400 / 393 := by
    simpa [show (1 : ℝ) - (7 / 200 : ℝ) / 2 = 393 / 400 by norm_num] using
      exp_le_inv_one_sub (t := (7 / 200 : ℝ) / 2) (by norm_num)
  have hT0y : (50000 : ℝ) * Real.exp (7 / 200 : ℝ) ≤ y := by nlinarith
  have hE2 : ∀ t : ℝ, 50000 ≤ t →
      |vonMangoldtErrorTwo vonMangoldtLogConst t| ≤
        3 / 10000 + (22 / 100 : ℝ) / Real.sqrt t + (1 / (8 * 50000 ^ 2) : ℝ) / t := by
    intro t ht
    have hbase := hE (y := t) (by linarith)
    have ht0 : 0 < t := by linarith
    have h1 : 1 / (8 * t ^ 3) ≤ (1 / (8 * 50000 ^ 2) : ℝ) / t := by
      rw [div_le_div_iff₀ (by positivity) ht0]
      have ht2 : (50000 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    linarith
  have htr := abs_vonMangoldtErrorOne_le_of_errorTwo (c := vonMangoldtLogConst)
    (A := 3 / 10000) (B := 22 / 100) (C := 1 / (8 * 50000 ^ 2)) (T₀ := 50000) (δ := 7 / 200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ hT0y hE2
  have hy0 : 0 < y := by linarith
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have hsq_ge : (316 : ℝ) ≤ Real.sqrt y := sqrt_100000_ge.trans (Real.sqrt_le_sqrt hy)
  have hinv_y : (1 : ℝ) / y ≤ (1 / 316 : ℝ) / Real.sqrt y := by
    rw [div_le_div_iff₀ hy0 hsq_pos, one_mul]
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
    nlinarith
  have hCterm : (1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ) / y ≤
      ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y := by
    calc (1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ) / y
        = ((1 / (8 * 50000 ^ 2) : ℝ) * Real.exp (7 / 200 : ℝ)) * (1 / y) := by ring
      _ ≤ ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193)) * ((1 / 316 : ℝ) / Real.sqrt y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_d (by norm_num)) hinv_y
            (by positivity) (by positivity)
      _ = ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y := by ring
  have hBterm : (22 / 100 : ℝ) * Real.exp ((7 / 200 : ℝ) / 2) / Real.sqrt y ≤
      ((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_dh (by norm_num)) hsq_pos.le
  have hcomb : (2 / (7 / 200 : ℝ)) *
      (((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y +
        ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y) ≤
      (13 : ℝ) / Real.sqrt y := by
    have hcoeff : (2 / (7 / 200 : ℝ)) *
        ((22 / 100 : ℝ) * (400 / 393) +
          (1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) ≤ 13 := by norm_num
    have heq : (2 / (7 / 200 : ℝ)) *
        (((22 / 100 : ℝ) * (400 / 393)) / Real.sqrt y +
          ((1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316)) / Real.sqrt y) =
        ((2 / (7 / 200 : ℝ)) *
          ((22 / 100 : ℝ) * (400 / 393) +
            (1 / (8 * 50000 ^ 2) : ℝ) * (200 / 193) * (1 / 316))) / Real.sqrt y := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hcoeff hsq_pos.le
  linarith [htr, hBterm, hCterm, hcomb]


/-- Window form for `Λ(n)/n`, no hypothesis: `S(y) - S(x) = E1(y) - E1(x) + log(y/x)`. -/
theorem window_abs {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ)) - Real.log (y / x)| ≤
      |vonMangoldtErrorOne x| + |vonMangoldtErrorOne y| := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsplit := sum_Icc_split (Nat.floor_mono hxy) (fun n : ℕ ↦ Λ n / (n : ℝ))
  have hS : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ)) =
      vonMangoldtReciprocalSum y - vonMangoldtReciprocalSum x := by
    rw [vonMangoldtReciprocalSum_eq_sum, vonMangoldtReciprocalSum_eq_sum]; linarith
  have hlog : Real.log (y / x) = Real.log y - Real.log x := Real.log_div hy.ne' hx.ne'
  have hdiff : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ)) - Real.log (y / x) =
      vonMangoldtErrorOne y - vonMangoldtErrorOne x := by
    rw [hS, hlog, vonMangoldtErrorOne_eq, vonMangoldtErrorOne_eq]; ring
  rw [hdiff]
  calc |vonMangoldtErrorOne y - vonMangoldtErrorOne x|
      ≤ |vonMangoldtErrorOne y| + |vonMangoldtErrorOne x| := abs_sub _ _
    _ = _ := add_comm _ _

/-- Window form under `E2Bound`: for `10^5 ≤ x ≤ y`,
`|∑_{x<n≤y} Λ(n)/n - log(y/x)| ≤ 97/1400 + 26/√x`. -/
theorem window_bound (hE : E2Bound) {x y : ℝ} (hx : 100000 ≤ x) (hxy : x ≤ y) :
    |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n / (n : ℝ)) - Real.log (y / x)| ≤
      97 / 1400 + 26 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h := window_abs hx0 hxy
  have h1 := e1_bound hE hx
  have h2 := e1_bound hE (hx.trans hxy)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hle : (13 : ℝ) / Real.sqrt y ≤ 13 / Real.sqrt x :=
    div_le_div_of_nonneg_left (by norm_num) hsx (Real.sqrt_le_sqrt hxy)
  have : (26 : ℝ) / Real.sqrt x = 13 / Real.sqrt x + 13 / Real.sqrt x := by ring
  linarith

end LocalAF

end E1

section SS
open Filter MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval Topology

namespace MertensS

open LocalAF

noncomputable def S (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊y⌋₊, Λ n / (n * Real.log n)

noncomputable def cc (n : ℕ) : ℝ := Λ n / (n : ℝ)

lemma cc_zero : cc 0 = 0 := by simp [cc]

lemma sum_Icc0 (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cc k = vonMangoldtReciprocalSum t := by
  have : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [this, Finset.sum_insert (by simp), cc_zero, zero_add]; rfl

lemma hasDerivAt_invlog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => (Real.log t)⁻¹) (-(t⁻¹) / Real.log t ^ 2) t := by
  have h0 : t ≠ 0 := by linarith
  have h1 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have := (Real.hasDerivAt_log h0).inv h1
  convert this using 1

lemma deriv_invlog {t : ℝ} (ht : 1 < t) :
    deriv (fun t => (Real.log t)⁻¹) t = -(t⁻¹) / Real.log t ^ 2 := (hasDerivAt_invlog ht).deriv

lemma abel_step {y Y : ℝ} (hy : 2 ≤ y) (hyY : y ≤ Y) :
    S Y - S y = (Real.log Y)⁻¹ * vonMangoldtReciprocalSum Y
      - (Real.log y)⁻¹ * vonMangoldtReciprocalSum y
      + ∫ t in y..Y, vonMangoldtReciprocalSum t / (t * Real.log t ^ 2) := by
  have hy0 : 0 ≤ y := by linarith
  have hdiff : ∀ t ∈ Set.Icc y Y, DifferentiableAt ℝ (fun t => (Real.log t)⁻¹) t :=
    fun t ht => (hasDerivAt_invlog (by linarith [ht.1])).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => -(t⁻¹) / Real.log t ^ 2) (Set.Icc y Y) := by
    apply ContinuousOn.div
    · exact (continuousOn_inv₀.mono (fun t ht => by simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).neg
    · exact (Real.continuousOn_log.mono (fun t ht => by simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).pow 2
    · intro t ht; have := Real.log_pos (show 1 < t by linarith [ht.1]); exact (pow_pos this 2).ne'
  have hint : IntegrableOn (deriv fun t => (Real.log t)⁻¹) (Set.Icc y Y) := by
    refine (hcont.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact (deriv_invlog (by linarith [ht.1])).symm
  have key := sum_mul_eq_sub_sub_integral_mul cc hy0 hyY hdiff hint
  rw [← intervalIntegral.integral_of_le hyY] at key
  simp only [sum_Icc0] at key
  have hL : S Y - S y = ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Y⌋₊, (Real.log k)⁻¹ * cc k := by
    have hle : ⌊y⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_le_floor hyY
    have h2 : 2 ≤ ⌊y⌋₊ := (Nat.le_floor (by exact_mod_cast hy))
    unfold S
    have : Finset.Icc 2 ⌊Y⌋₊ = Finset.Icc 2 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊Y⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk hk'
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'; omega)]
    rw [add_sub_cancel_left]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    unfold cc; ring
  rw [hL, key]
  have : ∫ t in y..Y, deriv (fun t => (Real.log t)⁻¹) t * vonMangoldtReciprocalSum t
      = -∫ t in y..Y, vonMangoldtReciprocalSum t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hyY] at ht
    rw [deriv_invlog (by linarith [ht.1])]
    have : t ≠ 0 := by linarith [ht.1]
    field_simp
  rw [this]; ring

lemma logSum_eq {s : ℝ} (hs : 0 < s) :
    vonMangoldtLogSum s = vonMangoldtReciprocalSum s * Real.log s
      - ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, cc n * Real.log n := by
  unfold vonMangoldtLogSum vonMangoldtReciprocalSum
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : (n : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  rw [Real.log_div hs.ne' hn1]; unfold cc; ring

lemma logSum_eq_max {N : ℕ} {t : ℝ} (ht : 1 ≤ t) (hN : ⌊t⌋₊ ≤ N) :
    vonMangoldtLogSum t = ∑ n ∈ Finset.Icc 1 N, cc n * max (Real.log t - Real.log n) 0 := by
  have ht0 : 0 < t := by linarith
  have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hN
  rw [← Finset.sum_subset hsub]
  · unfold vonMangoldtLogSum
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : (n : ℝ) ≤ t := (Nat.le_floor_iff ht0.le).mp (Finset.mem_Icc.mp hn).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have := Real.log_le_log hn0 hn2
    rw [Real.log_div ht0.ne' hn0.ne', max_eq_left (by linarith)]; rfl
  · intro n hn hn'
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : t < n := by
      by_contra hc
      exact hn' (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff ht0.le).mpr (not_lt.mp hc)⟩)
    have := Real.log_lt_log ht0 this
    rw [max_eq_right (by linarith)]; ring

lemma continuousOn_logSum {a b : ℝ} (ha : 1 ≤ a) : ContinuousOn vonMangoldtLogSum (Set.Icc a b) := by
  have : ContinuousOn (fun t => ∑ n ∈ Finset.Icc 1 ⌊b⌋₊,
      cc n * max (Real.log t - Real.log n) 0) (Set.Icc a b) := by
    refine continuousOn_finsetSum _ (fun n hn => ?_)
    refine continuousOn_const.mul ((continuous_id.max (continuous_const (y := (0:ℝ)))).comp_continuousOn ?_)
    exact (Real.continuousOn_log.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).sub continuousOn_const
  refine this.congr (fun t ht => ?_)
  exact logSum_eq_max (by linarith [ht.1]) (Nat.floor_le_floor ht.2)

lemma continuousOn_E2 (c : ℝ) {a b : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (vonMangoldtErrorTwo c) (Set.Icc a b) := by
  unfold vonMangoldtErrorTwo
  refine (continuousOn_logSum ha).sub ?_
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])
  exact (((hl.pow 2).div_const 2).sub (continuousOn_const.mul hl)).add continuousOn_const

lemma hasDerivWithinAt_E2 (c : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivWithinAt (vonMangoldtErrorTwo c) (vonMangoldtErrorOne t / t) (Set.Ioi t) t := by
  have ht0 : 0 < t := by linarith
  set m := ⌊t⌋₊ with hm
  set γ := Real.eulerMascheroniConstant
  have hF : HasDerivAt (fun s => vonMangoldtReciprocalSum t * Real.log s
      - ∑ n ∈ Finset.Icc 1 m, cc n * Real.log n
      - (Real.log s ^ 2 / 2 - γ * Real.log s + c))
      (vonMangoldtReciprocalSum t * t⁻¹ - (Real.log t * t⁻¹ - γ * t⁻¹)) t := by
    have hl := Real.hasDerivAt_log ht0.ne'
    have h1 := (hl.const_mul (vonMangoldtReciprocalSum t)).sub_const (∑ n ∈ Finset.Icc 1 m, cc n * Real.log n)
    have h2 := (((hl.pow 2).div_const 2).sub (hl.const_mul γ)).add_const c
    convert h1.sub h2 using 1
    simp only [Nat.cast_ofNat]; field_simp; ring
  have hev : (fun s => vonMangoldtReciprocalSum t * Real.log s
      - ∑ n ∈ Finset.Icc 1 m, cc n * Real.log n
      - (Real.log s ^ 2 / 2 - γ * Real.log s + c)) =ᶠ[nhdsWithin t (Set.Ioi t)]
      vonMangoldtErrorTwo c := by
    have hlt : t < m + 1 := Nat.lt_floor_add_one t
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hfl : ⌊s⌋₊ = m := by
      rw [Nat.floor_eq_iff hs0.le]
      exact ⟨by linarith [Nat.floor_le ht0.le, hs.1], hs.2⟩
    have hA : vonMangoldtReciprocalSum s = vonMangoldtReciprocalSum t := by
      unfold vonMangoldtReciprocalSum; rw [hfl]
    unfold vonMangoldtErrorTwo
    rw [logSum_eq hs0, hA, hfl]
  have := (hF.hasDerivWithinAt (s := Set.Ioi t)).congr_of_eventuallyEq hev.symm (by
    have : ⌊t⌋₊ = m := rfl
    unfold vonMangoldtErrorTwo; rw [logSum_eq ht0])
  convert this using 1
  unfold vonMangoldtErrorOne; field_simp; ring

lemma intervalIntegrable_E1_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => vonMangoldtErrorOne t / t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have ha0 : 0 < a := by linarith
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    (continuousOn_inv₀.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).integrableOn_Icc
  have h1 := integrableOn_mul_sum_Icc (m := 0) cc ha0.le hinv
  have h2 : IntegrableOn (fun t : ℝ => t⁻¹ * (Real.eulerMascheroniConstant - Real.log t))
      (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_ ?_)
    · exact continuousOn_inv₀.mono (fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])
    · exact continuousOn_const.sub (Real.continuousOn_log.mono (fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1]))
  refine (h1.add h2).congr_fun (fun t _ => ?_) measurableSet_Icc
  simp only [Pi.add_apply, sum_Icc0, vonMangoldtErrorOne]; ring

lemma hasDerivAt_u {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => (Real.log t ^ 2)⁻¹) (-2 / (t * Real.log t ^ 3)) t := by
  have h0 : t ≠ 0 := by linarith
  have h1 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log h0).pow 2).inv (pow_ne_zero 2 h1)
  convert this using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma ibp (c : ℝ) {y Y : ℝ} (hy : 2 ≤ y) (hyY : y ≤ Y) :
    ∫ t in y..Y, (Real.log t ^ 2)⁻¹ * (vonMangoldtErrorOne t / t)
      = (Real.log Y ^ 2)⁻¹ * vonMangoldtErrorTwo c Y - (Real.log y ^ 2)⁻¹ * vonMangoldtErrorTwo c y
        - ∫ t in y..Y, (-2 / (t * Real.log t ^ 3)) * vonMangoldtErrorTwo c t := by
  have hlog : ∀ t ∈ Set.Icc y Y, Real.log t ≠ 0 := fun t ht =>
    (Real.log_pos (by linarith [ht.1])).ne'
  have hcu : ContinuousOn (fun t : ℝ => (Real.log t ^ 2)⁻¹) (Set.Icc y Y) := by
    refine ContinuousOn.inv₀ ?_ (fun t ht => pow_ne_zero 2 (hlog t ht))
    exact (Real.continuousOn_log.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).pow 2
  have hcu' : ContinuousOn (fun t : ℝ => -2 / (t * Real.log t ^ 3)) (Set.Icc y Y) := by
    refine continuousOn_const.div ?_ (fun t ht => ?_)
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).pow 3)
    · exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 3 (hlog t ht))
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun t : ℝ => (Real.log t ^ 2)⁻¹) (v := vonMangoldtErrorTwo c)
    (u' := fun t : ℝ => -2 / (t * Real.log t ^ 3)) (v' := fun t => vonMangoldtErrorOne t / t)
    (a := y) (b := Y)
    (by rw [Set.uIcc_of_le hyY]; exact hcu)
    (by rw [Set.uIcc_of_le hyY]; exact continuousOn_E2 c (by linarith))
    (fun x hx => by
      rw [min_eq_left hyY, max_eq_right hyY] at hx
      exact (hasDerivAt_u (by linarith [hx.1])).hasDerivWithinAt)
    (fun x hx => by
      rw [min_eq_left hyY, max_eq_right hyY] at hx
      exact hasDerivWithinAt_E2 c (by linarith [hx.1]))
    (hcu'.intervalIntegrable_of_Icc hyY)
    (intervalIntegrable_E1_div (by linarith) hyY)
  exact this

/-- Finite-`Y` bound: for `2 ≤ y`, `y0 ≤ y ≤ Y` and `|E2 c t| ≤ M` for `t ≥ y0`,
`|∫_y^Y E1(t)/(t log² t) dt| ≤ 2 M / log² y`. -/
theorem I_bound (c M y0 : ℝ) {y Y : ℝ} (hy2 : 2 ≤ y) (hy0y : y0 ≤ y) (hyY : y ≤ Y)
    (hM : ∀ t : ℝ, y0 ≤ t → |vonMangoldtErrorTwo c t| ≤ M) :
    |∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2)| ≤ 2 * M / Real.log y ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y hy0y)
  have e1 : ∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2)
      = ∫ t in y..Y, (Real.log t ^ 2)⁻¹ * (vonMangoldtErrorOne t / t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    ring
  rw [e1, ibp c hy2 hyY]
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hLY : Real.log y ≤ Real.log Y :=
    Real.log_le_log (by linarith) hyY
  have hLY0 : 0 < Real.log Y := lt_of_lt_of_le hL hLY
  set p := (Real.log Y ^ 2)⁻¹ with hp
  set q := (Real.log y ^ 2)⁻¹ with hq
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hb1 : |p * vonMangoldtErrorTwo c Y| ≤ p * M := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left (hM Y (by linarith)) hp0
  have hb2 : |q * vonMangoldtErrorTwo c y| ≤ q * M := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact mul_le_mul_of_nonneg_left (hM y hy0y) hq0
  -- the integral
  have hg_deriv : ∀ t ∈ Set.uIcc y Y,
      HasDerivAt (fun t : ℝ => (-M) * (Real.log t ^ 2)⁻¹)
        ((-M) * (-2 / (t * Real.log t ^ 3))) t := by
    intro t ht
    rw [Set.uIcc_of_le hyY] at ht
    exact (hasDerivAt_u (by linarith [ht.1])).const_mul (-M)
  have hg_cont : ContinuousOn (fun t : ℝ => (-M) * (-2 / (t * Real.log t ^ 3))) (Set.uIcc y Y) := by
    rw [Set.uIcc_of_le hyY]
    have hlog : ∀ t ∈ Set.Icc y Y, Real.log t ≠ 0 := fun t ht =>
      (Real.log_pos (by linarith [ht.1])).ne'
    refine continuousOn_const.mul (continuousOn_const.div ?_ (fun t ht => ?_))
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => by
        simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])).pow 3)
    · exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 3 (hlog t ht))
  have hg_int : ∫ t in y..Y, (-M) * (-2 / (t * Real.log t ^ 3)) = (-M) * p - (-M) * q :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hg_cont.intervalIntegrable)
  have hf_bound := intervalIntegral.norm_integral_le_of_norm_le hyY
    (f := fun t : ℝ => (-2 / (t * Real.log t ^ 3)) * vonMangoldtErrorTwo c t)
    (g := fun t : ℝ => (-M) * (-2 / (t * Real.log t ^ 3)))
    (Filter.Eventually.of_forall (fun t ht => by
      have ht1 : 1 < t := by linarith [ht.1]
      have hx : 0 < t * Real.log t ^ 3 := by
        have := Real.log_pos ht1
        positivity
      have hE := hM t (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / (t * Real.log t ^ 3))]
      have hw : 0 ≤ 2 / (t * Real.log t ^ 3) := by positivity
      have := mul_le_mul_of_nonneg_left hE hw
      nlinarith))
    (hg_cont.intervalIntegrable (μ := volume))
  rw [hg_int, Real.norm_eq_abs] at hf_bound
  have hb3 := hf_bound
  have hpq : p ≤ q := inv_anti₀ (by positivity) (pow_le_pow_left₀ hL.le hLY 2)
  have hMpq : (-M) * p - (-M) * q = M * (q - p) := by ring
  rw [hMpq] at hb3
  have h1 := abs_le.mp hb1
  have h2 := abs_le.mp hb2
  have h3 := abs_le.mp hb3
  have e2 : 2 * M / Real.log y ^ 2 = 2 * M * q := by rw [hq]; ring
  rw [e2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma hasDerivAt_G {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => Real.log (Real.log t) + Real.eulerMascheroniConstant * (Real.log t)⁻¹)
      ((Real.log t - Real.eulerMascheroniConstant) / (t * Real.log t ^ 2)) t := by
  have h0 : t ≠ 0 := by linarith
  have h1 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hl := Real.hasDerivAt_log h0
  have h2 := hl.log h1
  have h3 := (hasDerivAt_invlog ht).const_mul Real.eulerMascheroniConstant
  convert h2.add h3 using 1
  field_simp
  ring

lemma main_identity {y Y : ℝ} (hy : 2 ≤ y) (hyY : y ≤ Y) :
    S Y - S y = Real.log (Real.log Y) - Real.log (Real.log y)
      + vonMangoldtErrorOne Y / Real.log Y - vonMangoldtErrorOne y / Real.log y
      + ∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2) := by
  have h := abel_step hy hyY
  have hlog : ∀ t ∈ Set.Icc y Y, Real.log t ≠ 0 := fun t ht =>
    (Real.log_pos (by linarith [ht.1])).ne'
  have hcl : ContinuousOn Real.log (Set.Icc y Y) :=
    Real.continuousOn_log.mono (fun t ht => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])
  have hcu : ContinuousOn (fun t : ℝ => (Real.log t ^ 2)⁻¹) (Set.Icc y Y) :=
    ContinuousOn.inv₀ (hcl.pow 2) (fun t ht => pow_ne_zero 2 (hlog t ht))
  have hI1 : IntervalIntegrable (fun t => vonMangoldtErrorOne t / (t * Real.log t ^ 2))
      volume y Y := by
    have := (intervalIntegrable_E1_div (by linarith) hyY).mul_continuousOn
      (g := fun t : ℝ => (Real.log t ^ 2)⁻¹) (by rw [Set.uIcc_of_le hyY]; exact hcu)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hyY] at this ⊢
    exact this.congr_fun (fun t _ => by ring) measurableSet_Ioc
  have hc2 : ContinuousOn (fun t : ℝ => (Real.log t - Real.eulerMascheroniConstant) /
      (t * Real.log t ^ 2)) (Set.Icc y Y) := by
    refine (hcl.sub continuousOn_const).div ?_ (fun t ht => ?_)
    · exact continuousOn_id.mul (hcl.pow 2)
    · exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (hlog t ht))
  have hI2 : IntervalIntegrable (fun t : ℝ => (Real.log t - Real.eulerMascheroniConstant) /
      (t * Real.log t ^ 2)) volume y Y := hc2.intervalIntegrable_of_Icc hyY
  have hsplit : ∫ t in y..Y, vonMangoldtReciprocalSum t / (t * Real.log t ^ 2)
      = (∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2))
        + ∫ t in y..Y, (Real.log t - Real.eulerMascheroniConstant) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_add hI1 hI2]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    simp only [vonMangoldtErrorOne]; ring
  have hG : ∫ t in y..Y, (Real.log t - Real.eulerMascheroniConstant) / (t * Real.log t ^ 2)
      = (Real.log (Real.log Y) + Real.eulerMascheroniConstant * (Real.log Y)⁻¹)
        - (Real.log (Real.log y) + Real.eulerMascheroniConstant * (Real.log y)⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (Real.log t) + Real.eulerMascheroniConstant * (Real.log t)⁻¹)
      (fun t ht => by
        rw [Set.uIcc_of_le hyY] at ht
        exact hasDerivAt_G (by linarith [ht.1])) hI2
  rw [h, hsplit, hG]
  simp only [vonMangoldtErrorOne]
  have hLy : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hLY : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp
  ring

/-- Final bound. -/
theorem S_bound (c M y0 : ℝ) (hy0 : (10 : ℝ) ^ 5 ≤ y0)
    (hS : Tendsto (fun y => S y - Real.log (Real.log y)) atTop
      (𝓝 Real.eulerMascheroniConstant))
    (hM : ∀ t : ℝ, y0 ≤ t → |vonMangoldtErrorTwo c t| ≤ M)
    (hE1 : ∃ C : ℝ, ∀ t : ℝ, y0 ≤ t → |vonMangoldtErrorOne t| ≤ C)
    {y : ℝ} (hy : y0 ≤ y) :
    |S y - Real.log (Real.log y) - Real.eulerMascheroniConstant
        - vonMangoldtErrorOne y / Real.log y| ≤ 2 * M / Real.log y ^ 2 := by
  obtain ⟨C, hC⟩ := hE1
  have hy2 : 2 ≤ y := by linarith
  set γ := Real.eulerMascheroniConstant with hγ
  set D := S y - Real.log (Real.log y) - γ - vonMangoldtErrorOne y / Real.log y with hD
  have hlim : Tendsto (fun Y : ℝ => |S Y - Real.log (Real.log Y) - γ| + C / Real.log Y)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℝ => |S Y - Real.log (Real.log Y) - γ|) atTop (𝓝 0) := by
      have := (hS.sub_const γ).abs
      simpa using this
    have h2 : Tendsto (fun Y : ℝ => C / Real.log Y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using h1.add h2
  have hev : ∀ᶠ Y : ℝ in atTop, |D| - 2 * M / Real.log y ^ 2
      ≤ |S Y - Real.log (Real.log Y) - γ| + C / Real.log Y := by
    filter_upwards [eventually_ge_atTop y] with Y hYy
    have hid := main_identity hy2 hYy
    have hI := I_bound c M y0 hy2 hy hYy hM
    have hLY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hE : |vonMangoldtErrorOne Y / Real.log Y| ≤ C / Real.log Y := by
      rw [abs_div, abs_of_pos hLY]
      exact div_le_div_of_nonneg_right (hC Y (by linarith)) hLY.le
    have hDe : D = (S Y - Real.log (Real.log Y) - γ) - vonMangoldtErrorOne Y / Real.log Y
        - ∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2) := by
      rw [hD]; linarith
    have : |D| ≤ |S Y - Real.log (Real.log Y) - γ| + |vonMangoldtErrorOne Y / Real.log Y|
        + |∫ t in y..Y, vonMangoldtErrorOne t / (t * Real.log t ^ 2)| := by
      rw [hDe]
      refine (abs_sub _ _).trans ?_
      gcongr
      exact abs_sub _ _
    linarith
  have := ge_of_tendsto hlim hev
  linarith

end MertensS

end SS

section PP
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MertensPowers

open MertensS (S)

noncomputable def V (y : ℝ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))

lemma sum_primePow (g : ℕ → ℝ) (hg : ∀ n, ¬ IsPrimePow n → g n = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n
      = ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 1 (Nat.log p N), g (p ^ k) := by
  calc ∑ n ∈ Finset.Icc 1 N, g n
      = ∑ m ∈ ((Finset.Icc 1 N).filter Nat.Prime).biUnion
          fun p ↦ Finset.image (p ^ ·) (Finset.Icc 1 (Nat.log p N)), g m := by
        refine (Finset.sum_subset (fun q hq ↦ ?_) fun x hx hxn ↦ ?_).symm
        · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_image] at hq ⊢
          obtain ⟨p, _, k, ⟨_, hk⟩, rfl⟩ := hq
          exact ⟨by grind, Nat.pow_le_of_le_log (by lia) hk⟩
        · apply hg
          intro hpp
          apply hxn
          obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).1 hpp
          simp only [Finset.mem_Icc] at hx
          have hpn : p ≤ N :=
            (Nat.le_of_dvd (by lia) (dvd_pow_self p hk.ne')).trans hx.2
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          exact ⟨p, ⟨⟨hp.one_le, hpn⟩, hp⟩, k, ⟨by lia, Nat.le_log_of_pow_le hp.one_lt hx.2⟩, rfl⟩
    _ = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          ∑ q ∈ Finset.image (fun k ↦ p ^ k) (Finset.Icc 1 (Nat.log p N)), g q := by
        rw [Finset.sum_biUnion <| by
          rw [Finset.pairwiseDisjoint_iff]; grind [Nat.Prime.pow_inj']]
    _ = ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 1 (Nat.log p N), g (p ^ k) := by
        refine Finset.sum_congr (Nat.primesLE_eq_filter_Icc_one N).symm fun p hp ↦ ?_
        exact Finset.sum_image fun a _ b _ hab ↦
          Nat.pow_right_injective (Nat.two_le_of_mem_primesLE hp) hab

lemma S_eq (y : ℝ) :
    S y = ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊y⌋₊),
      1 / ((k : ℝ) * (p : ℝ) ^ k) := by
  set N := ⌊y⌋₊
  have h1 : S y = ∑ n ∈ Finset.Icc 1 N, Λ n / (n * Real.log n) := by
    unfold S
    refine Finset.sum_subset ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro x hx hx2
      simp only [Finset.mem_Icc] at hx hx2
      have : x = 1 := by omega
      subst this; simp
  rw [h1, sum_primePow (fun n ↦ Λ n / (n * Real.log n))]
  · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hk1 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk1,
      ArithmeticFunction.vonMangoldt_apply_prime hpp]
    push_cast
    rw [Real.log_pow]
    have : (0 : ℝ) < k := by positivity
    field_simp
  · intro n hn
    simp [ArithmeticFunction.vonMangoldt_eq_zero_iff, hn]


lemma sum_Icc_eq_range (p : ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, 1 / ((k : ℝ) * (p : ℝ) ^ k)
      = ∑ i ∈ Finset.range m, (1 / (p : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast
    rw [div_pow, one_pow]
    field_simp

lemma remainder (p : ℕ) (hp : p.Prime) (m : ℕ) :
    0 ≤ -Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 m, 1 / ((k : ℝ) * (p : ℝ) ^ k) ∧
    -Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 m, 1 / ((k : ℝ) * (p : ℝ) ^ k)
      ≤ (1 / (p : ℝ)) ^ (m + 1) / (((m : ℝ) + 1) * (1 - 1 / (p : ℝ))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hx1 : 1 / (p : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  set x := 1 / (p : ℝ) with hx
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have hsplit := hsum.summable.sum_add_tsum_nat_add m
  rw [hsum.tsum_eq] at hsplit
  rw [sum_Icc_eq_range, ← hx, ← hsplit, add_sub_cancel_left]
  have hs2 : Summable (fun i : ℕ => x ^ (i + m + 1) / ((i + m : ℕ) + 1 : ℝ)) :=
    (summable_nat_add_iff m).2 hsum.summable
  have hgeo : Summable (fun i : ℕ => x ^ (m + 1) / ((m : ℝ) + 1) * x ^ i) :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left _
  have h1x : 1 - x ≠ 0 := by linarith
  constructor
  · exact tsum_nonneg fun i => by positivity
  · calc ∑' i : ℕ, x ^ (i + m + 1) / ((i + m : ℕ) + 1 : ℝ)
        ≤ ∑' i : ℕ, x ^ (m + 1) / ((m : ℝ) + 1) * x ^ i := by
          refine Summable.tsum_le_tsum (fun i => ?_) hs2 hgeo
          have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have h2 : (m : ℝ) + 1 ≤ ((i + m : ℕ) : ℝ) + 1 := by
            push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
          have this : x ^ (m + 1) / (((i + m : ℕ) : ℝ) + 1) ≤ x ^ (m + 1) / ((m : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) h1 h2
          have e : x ^ (i + m + 1) / (((i + m : ℕ) : ℝ) + 1)
              = x ^ (m + 1) / (((i + m : ℕ) : ℝ) + 1) * x ^ i := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = x ^ (m + 1) / ((m : ℝ) + 1) * (1 - x)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
      _ = _ := by field_simp


lemma tele (a : ℕ) (ha : 1 ≤ a) (N : ℕ) (hN : a ≤ N) :
    ∑ n ∈ Finset.Ioc a N, 1 / (2 * ((n : ℝ) * ((n : ℝ) - 1))) ≤ (1 / 2) * (1 / (a : ℝ)) := by
  have key : ∀ N, a ≤ N → ∑ n ∈ Finset.Ioc a N, 1 / (2 * ((n : ℝ) * ((n : ℝ) - 1)))
      ≤ (1 / 2) * (1 / (a : ℝ) - 1 / (N : ℝ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ioc_succ_top hN]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans ha hN
      have hN0 : (0 : ℝ) < N := by linarith
      have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
      have hN2 : (N : ℝ) + 1 ≠ 0 := by positivity
      have : 1 / (2 * (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1))) = (1 / 2) * (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
        push_cast
        have e2 : (N : ℝ) + 1 - 1 = N := by ring
        rw [e2]
        rw [div_sub_div _ _ hN0' hN2]
        field_simp
        ring
      rw [this]
      linarith
  have h := key N hN
  have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith

lemma log_pos_pow (p : ℕ) (hp : p.Prime) (N : ℕ) (y : ℝ) (hyN : y < N + 1) :
    y < (p : ℝ) ^ (Nat.log p N + 1) := by
  have h := Nat.lt_pow_succ_log_self hp.one_lt N
  have h2 : (N + 1 : ℝ) ≤ (p : ℝ) ^ (Nat.log p N + 1) := by exact_mod_cast h
  linarith

lemma T_small (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 2 ≤ m) (y : ℝ) (hy : 0 < y)
    (hq : y < (p : ℝ) ^ (m + 1)) :
    (1 / (p : ℝ)) ^ (m + 1) / (((m : ℝ) + 1) * (1 - 1 / (p : ℝ))) ≤ 2 / (3 * y) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (3 : ℝ) / 2 ≤ ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) := by nlinarith
  have hpos : (0 : ℝ) < ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) := by linarith
  rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul hq.le h1 (by norm_num) (by positivity)
  nlinarith

lemma T_large (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 1 ≤ m) :
    (1 / (p : ℝ)) ^ (m + 1) / (((m : ℝ) + 1) * (1 - 1 / (p : ℝ)))
      ≤ 1 / (2 * ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hm2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (m + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h1 : 2 * (1 - 1 / (p : ℝ)) ≤ ((m : ℝ) + 1) * (1 - 1 / (p : ℝ)) := by nlinarith
  have hpos : (0 : ℝ) < 2 * (1 - 1 / (p : ℝ)) := by linarith
  have hp1' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_pow, one_pow, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have := mul_le_mul hq h1 hpos.le (by positivity)
  have e : (p : ℝ) ^ 2 * (2 * (1 - 1 / (p : ℝ))) = 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp
  linarith


lemma V_eq (y : ℝ) : V y = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ)) := by
  unfold V
  rw [Nat.primesLE_eq_filter_Icc_one]

theorem powers_bound {y : ℝ} (hy : 100 ≤ y) :
    0 ≤ -Real.log (V y) - S y ∧ -Real.log (V y) - S y ≤ 3 / Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  set N := ⌊y⌋₊ with hNdef
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy0.le
  have hyN : y < N + 1 := Nat.lt_floor_add_one y
  have hlog : Real.log (V y) = ∑ p ∈ Nat.primesLE N, Real.log (1 - 1 / (p : ℝ)) := by
    rw [V_eq]
    apply Real.log_prod
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hdiff : -Real.log (V y) - S y = ∑ p ∈ Nat.primesLE N,
      (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p N), 1 / ((k : ℝ) * (p : ℝ) ^ k)) := by
    rw [S_eq, hlog, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  rw [hdiff]
  constructor
  · exact Finset.sum_nonneg fun p hp => (remainder p (Nat.prime_of_mem_primesLE hp) _).1
  set a := ⌊Real.sqrt y⌋₊ with ha
  have hs10 : (10 : ℝ) ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by linarith)
  have hs2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  have has : (a : ℝ) ≤ Real.sqrt y := Nat.floor_le (by linarith)
  have hsa : Real.sqrt y < a + 1 := Nat.lt_floor_add_one _
  have ha10 : 10 ≤ a := Nat.le_floor (by exact_mod_cast hs10)
  have ha10' : (10 : ℝ) ≤ a := by exact_mod_cast ha10
  have haN : a ≤ N := by
    have : (a : ℝ) ≤ N := by
      have : Real.sqrt y ≤ y := by nlinarith
      have h2 : (a : ℝ) < N + 1 := by linarith
      have : a < N + 1 := by exact_mod_cast h2
      exact_mod_cast Nat.lt_succ_iff.mp this
    exact_mod_cast this
  -- termwise bound
  have hterm : ∀ p ∈ Nat.primesLE N,
      (-Real.log (1 - 1 / (p : ℝ)) - ∑ k ∈ Finset.Icc 1 (Nat.log p N), 1 / ((k : ℝ) * (p : ℝ) ^ k))
        ≤ (if (p : ℝ) ^ 2 ≤ y then 2 / (3 * y) else 0)
          + (if ¬ (p : ℝ) ^ 2 ≤ y then 1 / (2 * ((p : ℝ) * ((p : ℝ) - 1))) else 0) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpN : p ≤ N := Nat.le_of_mem_primesLE hp
    refine (remainder p hpp _).2.trans ?_
    by_cases h : (p : ℝ) ^ 2 ≤ y
    · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
      apply T_small p hpp _ _ y hy0 (log_pos_pow p hpp N y hyN)
      apply Nat.le_log_of_pow_le hpp.one_lt
      have : (p : ℝ) ^ 2 < N + 1 := lt_of_le_of_lt h hyN
      have : p ^ 2 < N + 1 := by exact_mod_cast this
      omega
    · rw [if_neg h, if_pos h, zero_add]
      apply T_large p hpp
      exact Nat.le_log_of_pow_le hpp.one_lt (by simpa using hpN)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Nat.primesLE N).filter fun p : ℕ => (p : ℝ) ^ 2 ≤ y).card ≤ a := by
    calc _ ≤ (Finset.Icc 1 a).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          have hpp := Nat.prime_of_mem_primesLE hp.1
          simp only [Finset.mem_Icc]
          refine ⟨hpp.one_le, Nat.le_floor ?_⟩
          exact Real.le_sqrt_of_sq_le hp.2
      _ = a := by simp
  have hB : ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => ¬ (p : ℝ) ^ 2 ≤ y),
      1 / (2 * ((p : ℝ) * ((p : ℝ) - 1))) ≤ (1 / 2) * (1 / (a : ℝ)) := by
    refine le_trans ?_ (tele a (by omega) N haN)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primesLE hp.1
      simp only [Finset.mem_Ioc]
      refine ⟨?_, Nat.le_of_mem_primesLE hp.1⟩
      have : Real.sqrt y < p := by
        by_contra hc
        push_neg at hc
        exact hp.2 (by nlinarith [Real.sqrt_nonneg y])
      have : (a : ℝ) < p := lt_of_le_of_lt has this
      exact_mod_cast this
    · intro n hn _
      simp only [Finset.mem_Ioc] at hn
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
  have hcard' : ((((Nat.primesLE N).filter fun p : ℕ => (p : ℝ) ^ 2 ≤ y).card : ℕ) : ℝ) ≤ a := by
    exact_mod_cast hcard
  set s := Real.sqrt y with hs
  have hs0 : 0 < s := by linarith
  have hy' : y = s ^ 2 := hs2.symm
  have h1 : (((Nat.primesLE N).filter fun p : ℕ => (p : ℝ) ^ 2 ≤ y).card : ℝ) * (2 / (3 * y))
      ≤ 2 / (3 * s) := by
    calc _ ≤ (a : ℝ) * (2 / (3 * y)) := mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ ≤ s * (2 / (3 * y)) := mul_le_mul_of_nonneg_right has (by positivity)
      _ = 2 / (3 * s) := by rw [hy']; field_simp
  have h2 : (1 / 2) * (1 / (a : ℝ)) ≤ 1 / s := by
    have : s ≤ a + 1 := hsa.le
    rw [show (1 / 2 : ℝ) * (1 / (a : ℝ)) = 1 / (2 * a) by field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h3 : 2 / (3 * s) + 1 / s ≤ 3 / s := by
    have : 2 / (3 * s) + 1 / s = (5 / 3) / s := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) hs0.le
  linarith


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

/-- Mertens' third theorem, limit form (statement of PaperLib `tendsto_prod_prime_one_sub_one_div_mul_log`). -/
def MertensLimit : Prop :=
  Tendsto (fun x : ℝ ↦
      (∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log x)
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

/-- The product of `MertensLimit` is `V y`. -/
lemma mertens_prod_eq (y : ℝ) :
    (∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log y = V y * Real.log y :=
  rfl

theorem S_limit (h : MertensLimit) :
    Tendsto (fun y : ℝ ↦ S y - Real.log (Real.log y)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hlim : Tendsto (fun y : ℝ ↦ V y * Real.log y) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := h
  have hpos : (Real.exp (-Real.eulerMascheroniConstant)) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Tendsto (fun y : ℝ ↦ -Real.log (V y * Real.log y)) atTop
      (𝓝 (-Real.log (Real.exp (-Real.eulerMascheroniConstant)))) :=
    ((Real.continuousAt_log hpos).tendsto.comp hlim).neg
  rw [Real.log_exp, neg_neg] at h1
  -- eventually V y > 0 and log y > 0
  have hev : ∀ᶠ y : ℝ in atTop, 100 ≤ y := eventually_ge_atTop 100
  have hid : ∀ᶠ y : ℝ in atTop,
      -Real.log (V y * Real.log y) = -Real.log (V y) - Real.log (Real.log y) := by
    filter_upwards [hev] with y hy
    have hV : 0 < V y := by
      unfold V
      apply Finset.prod_pos
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hL : 0 < Real.log y := Real.log_pos (by linarith)
    rw [Real.log_mul hV.ne' hL.ne']
    ring
  have h2 : Tendsto (fun y : ℝ ↦ -Real.log (V y) - Real.log (Real.log y)) atTop
      (𝓝 Real.eulerMascheroniConstant) := h1.congr' hid
  -- the difference tends to 0
  have h3 : Tendsto (fun y : ℝ ↦ 3 / Real.sqrt y) atTop (𝓝 0) := by
    have : Tendsto Real.sqrt atTop atTop := by
      simpa using Real.tendsto_sqrt_atTop
    exact tendsto_const_nhds.div_atTop this
  have h4 : Tendsto (fun y : ℝ ↦ -Real.log (V y) - S y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [hev] with y hy using (powers_bound hy).1
    · filter_upwards [hev] with y hy using (powers_bound hy).2
  have h5 := h2.sub h4
  rw [sub_zero] at h5
  refine h5.congr fun y => by ring

end MertensPowers

end PP


/-! ## Part 2 of the file: `mertens_product` and the bound `hbr` -/

section Bridge

open Filter Topology

namespace WayTwoMertensBridge

open LocalAF in
/-- Step 2.  `|log (V(y) * log y * e^γ)| ≤ (97/2800 + 13/√y)/L + 2M/L² + 3/√y`, `L = log y`,
`M = 3/10000 + .22/√y + 1/(8 y³)`, for `y ≥ 10^5`; from `E2Bound` (the library's `abs_vonMangoldtErrorTwo_le`)
and `MertensLimit` (Mertens' third theorem, limit form). -/
theorem mertens_product (h2 : E2Bound) (hl : MertensPowers.MertensLimit) {y : ℝ}
    (hy : 100000 ≤ y) :
    |Real.log (MertensPowers.V y * Real.log y * Real.exp Real.eulerMascheroniConstant)| ≤
      (97 / 2800 + 13 / Real.sqrt y) / Real.log y
        + 2 * (3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3)) / Real.log y ^ 2
        + 3 / Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hV : 0 < MertensPowers.V y := by
    unfold MertensPowers.V
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  set M : ℝ := 3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3) with hMdef
  set C : ℝ := 97 / 2800 + 13 / Real.sqrt y with hCdef
  have hM : ∀ t : ℝ, y ≤ t → |vonMangoldtErrorTwo vonMangoldtLogConst t| ≤ M := by
    intro t ht
    have ht0 : 0 < t := by linarith
    refine (h2 (by linarith)).trans ?_
    have h1 : Real.sqrt y ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have h3 : (22 / 100 : ℝ) / Real.sqrt t ≤ (22 / 100 : ℝ) / Real.sqrt y :=
      div_le_div_of_nonneg_left (by norm_num) hsy h1
    have h4 : y ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hy0.le ht 3
    have h5 : 1 / (8 * t ^ 3) ≤ 1 / (8 * y ^ 3) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [hMdef]; linarith
  have hE1 : ∃ C' : ℝ, ∀ t : ℝ, y ≤ t → |vonMangoldtErrorOne t| ≤ C' := by
    refine ⟨C, fun t ht => ?_⟩
    refine (e1_bound h2 (by linarith)).trans ?_
    have h1 : Real.sqrt y ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have h3 : (13 : ℝ) / Real.sqrt t ≤ 13 / Real.sqrt y :=
      div_le_div_of_nonneg_left (by norm_num) hsy h1
    rw [hCdef]; linarith
  have hSb := MertensS.S_bound vonMangoldtLogConst M y (by norm_num; linarith)
    (MertensPowers.S_limit hl) hM hE1 le_rfl
  have hE1y := e1_bound h2 hy
  have hpb := MertensPowers.powers_bound (y := y) (by linarith)
  have hlog : Real.log (MertensPowers.V y * Real.log y * Real.exp Real.eulerMascheroniConstant)
      = Real.log (MertensPowers.V y) + Real.log (Real.log y) + Real.eulerMascheroniConstant := by
    rw [Real.log_mul (mul_pos hV hL).ne' (Real.exp_pos _).ne', Real.log_mul hV.ne' hL.ne',
      Real.log_exp]
  rw [hlog]
  have hE1L : |vonMangoldtErrorOne y / Real.log y| ≤ C / Real.log y := by
    rw [abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hE1y hL.le
  set D := MertensS.S y - Real.log (Real.log y) - Real.eulerMascheroniConstant
    - vonMangoldtErrorOne y / Real.log y with hD
  have hid : Real.log (MertensPowers.V y) + Real.log (Real.log y) + Real.eulerMascheroniConstant
      = -(-Real.log (MertensPowers.V y) - MertensS.S y) - D - vonMangoldtErrorOne y / Real.log y := by
    rw [hD]; ring
  rw [hid]
  have habs := abs_le.1 hSb
  have habs2 := abs_le.1 hE1L
  have hpb1 := hpb.1
  have hpb2 := hpb.2
  have : 2 * M / Real.log y ^ 2 = 2 * M / Real.log y ^ 2 := rfl
  rw [abs_le]
  have hdiv : C / Real.log y = (97 / 2800 + 13 / Real.sqrt y) / Real.log y := rfl
  constructor <;> nlinarith [habs.1, habs.2, habs2.1, habs2.2]

end WayTwoMertensBridge

end Bridge


/-! ## Part 3 of the file: a numeric upper bound for γ, and `hbr` -/

section Gamma

open Filter Topology

namespace WayTwoMertensBridge

/-- `γ ≤ H_n - log n - 1/(2(n+1))` for `n ≥ 1`: the tail of `u_N = H_N - log N` satisfies
`u_N - u_{N+1} = log(1+1/N) - 1/(N+1) ≥ 2/(2N+1) - 1/(N+1) ≥ 1/(2(N+1)) - 1/(2(N+2))`. -/
lemma gamma_le_harmonic (n : ℕ) (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant ≤
      ((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1)) := by
  have key : ∀ N : ℕ, n ≤ N → ((harmonic N : ℚ) : ℝ) - Real.log N ≤
      ((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((N : ℝ) + 1)) := by
    intro N hnN
    induction N, hnN using Nat.le_induction with
    | base => linarith
    | succ N hnN ih =>
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn.trans hnN
      have hNp : (0 : ℝ) < N := by linarith
      have hser := Real.hasSum_log_one_add_inv hNp
      have hge : 2 / (2 * (N : ℝ) + 1) ≤ Real.log (1 + (N : ℝ)⁻¹) := by
        have h0 := le_hasSum hser 0 (fun i _ => by positivity)
        rw [div_eq_mul_inv]
        simpa using h0
      have hlogN : Real.log ((N : ℝ) + 1) = Real.log N + Real.log (1 + (N : ℝ)⁻¹) := by
        rw [← Real.log_mul hNp.ne' (by positivity)]
        congr 1
        field_simp
      have hharm : (((harmonic (N + 1) : ℚ)) : ℝ) = ((harmonic N : ℚ) : ℝ) + 1 / ((N : ℝ) + 1) := by
        rw [harmonic_succ]; push_cast; ring
      have hnum : 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * (((N + 1 : ℕ) : ℝ) + 1))
          ≤ 2 / (2 * (N : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
        nlinarith [mul_pos hNp hNp, mul_pos (mul_pos hNp hNp) hNp, mul_pos hNp hNp]
      rw [hharm]
      push_cast at hnum ⊢
      linarith
  have hlim := Real.tendsto_harmonic_sub_log
  have hK : Tendsto (fun N : ℕ => (((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1)))
      + 1 / 2 * (1 / ((N : ℝ) + 1))) atTop
      (𝓝 ((((harmonic n : ℚ) : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1))) + 1 / 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2)).const_add _
  rw [mul_zero, add_zero] at hK
  refine le_of_tendsto_of_tendsto hlim hK ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  have := key N hN
  have e : 1 / (2 * ((N : ℝ) + 1)) = 1 / 2 * (1 / ((N : ℝ) + 1)) := by field_simp
  rw [e] at this
  exact this

/-- Numeric upper bound for `γ` (true value `0.5772157`); `n = 32`, so `log 32 = 5 log 2`. -/
theorem gamma_le : Real.eulerMascheroniConstant ≤ 5777 / 10000 := by
  have h := gamma_le_harmonic 32 (by norm_num)
  have hl2 := Real.log_two_gt_d9
  have h32 : Real.log ((32 : ℕ) : ℝ) = 5 * Real.log 2 := by
    rw [show (((32 : ℕ)) : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have hHq : (harmonic 32 : ℚ) ≤ 40585 / 10000 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hH : ((harmonic 32 : ℚ) : ℝ) ≤ 40585 / 10000 := by
    have := (Rat.cast_le (K := ℝ)).2 hHq
    push_cast at this
    exact this
  rw [h32] at h
  norm_num at h
  linarith

end WayTwoMertensBridge

end Gamma


/-! ## Part 4 of the file: `hbr` of `parts/WayTwoClose.lean` -/

/-- `rho_t = ∏_{p ≤ e^t prime} (1 - 1/p)` (the text of `w2rho` in `parts/WayTwoClose.lean`). -/
noncomputable def w2rho (t : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

section Hbr

namespace WayTwoMertensBridge

lemma w2rho_eq_V (t : ℝ) : w2rho t = MertensPowers.V (Real.exp t) := by
  unfold w2rho MertensPowers.V
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩

lemma exp_twenty_ge : (480000000 : ℝ) ≤ Real.exp 20 := by
  have h1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have : Real.exp 20 = Real.exp 1 ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (480000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 20 := by norm_num
    _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20

lemma exp_le_num : Real.exp (5797 / 10000) ≤ 17857 / 10000 := by
  have hb := Real.exp_bound (x := (5797 / 10000 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (n := 9) (by norm_num)
  have h2 := (abs_le.1 hb).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- Step 3: `hbr` of `parts/WayTwoClose.lean` with `t0 = 20`, `c = .77616`, from `E2Bound` and
`MertensLimit` only (the bound on `γ` is proved above). -/
theorem hbr_of_mertens (h2 : LocalAF.E2Bound)
    (hl : MertensPowers.MertensLimit) :
    ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t := by
  intro t ht
  have ht0 : 0 < t := by linarith
  have hy20 : Real.exp 20 ≤ Real.exp t := Real.exp_le_exp.2 ht
  have hy8 : (480000000 : ℝ) ≤ Real.exp t := exp_twenty_ge.trans hy20
  have hy : (100000 : ℝ) ≤ Real.exp t := by linarith
  have hs : (21900 : ℝ) ≤ Real.sqrt (Real.exp t) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hsp : (0 : ℝ) < Real.sqrt (Real.exp t) := by linarith
  have hmp := mertens_product h2 hl hy
  rw [Real.log_exp] at hmp
  set y := Real.exp t with hydef
  have hV : 0 < MertensPowers.V y := by
    unfold MertensPowers.V
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  -- bound the three terms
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
  have hg := gamma_le
  have hlow : -(5797 / 10000 : ℝ) ≤ Real.log (MertensPowers.V y * t) := by
    have := (abs_le.1 hB).1
    rw [hlog] at this
    linarith
  have hVt : Real.exp (-(5797 / 10000 : ℝ)) ≤ MertensPowers.V y * t := by
    have := Real.exp_le_exp.2 hlow
    rwa [Real.exp_log (mul_pos hV ht0)] at this
  have hexp : (10000 / 17857 : ℝ) ≤ Real.exp (-(5797 / 10000 : ℝ)) := by
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (5797 / 10000 : ℝ)
    rw [← one_div, div_le_div_iff₀ (by norm_num) hpos]
    have := exp_le_num
    linarith
  have hlog4 : (13862943 / 10000000 : ℝ) ≤ Real.log 4 := by
    have := Real.log_two_gt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at this ⊢
    linarith
  rw [div_le_iff₀ ht0, w2rho_eq_V]
  have h1 : (10000 / 17857 : ℝ) ≤ MertensPowers.V y * t := hexp.trans hVt
  have h2' : (13862943 / 10000000 : ℝ) * (10000 / 17857) ≤ Real.log 4 * (MertensPowers.V y * t) :=
    mul_le_mul hlog4 h1 (by norm_num) (by linarith)
  have : (77616 / 100000 : ℝ) ≤ (13862943 / 10000000 : ℝ) * (10000 / 17857) := by norm_num
  nlinarith

end WayTwoMertensBridge

end Hbr



/-! ## The two premises as theorems of the library (from parts/LibFacts.lean, t2) -/

section Proved
open Filter
open scoped Topology

namespace LibBridge

theorem e2 : LocalAF.E2Bound := fun {_} hy =>
  PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le hy

theorem mertens : MertensPowers.MertensLimit := by
  have h := TauCeti.tendsto_prod_primesLE_one_sub_inv_mul_log
  refine h.congr fun x => ?_
  have : Nat.primesLE ⌊x⌋₊ = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  rw [this]
  simp [one_div]

/-- `hbr`, no hypotheses. -/
theorem hbr : ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t :=
  WayTwoMertensBridge.hbr_of_mertens e2 mertens

end LibBridge
end Proved

