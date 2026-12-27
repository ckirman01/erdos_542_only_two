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
import parts.R5L3Geo
import parts.R5L3GeoRatio
import parts.R5L3GeoDiag
import parts.R5L3GBridge

/-!
# R5L3GTail (task t97, package P9)   module `parts.r5p9.R5L3GTail`
Root: L3GeoTailInd (geometric tail induction, l.7806-8154) and L3GTailFinal (`geo_inv_full`, `geoTail_final`, l.8408-8465).
-/

/-! ## new in t59: the geometric tail induction (rows `i ≥ 41`, heights `y > t_i q^NC`) -/

section L3GeoTailInd
noncomputable section
open GeoT

/-- `r0 = q^NC = 30.12`. -/
@[irreducible] def gr0 : ℝ := gq ^ NC

def K1 : ℕ := 170

lemma gr0_eq : gr0 = gq ^ (K1 + 2) := by unfold gr0 NC K1; ring

lemma gq170 : (289 / 10 : ℝ) ≤ gq ^ K1 := by unfold gq K1; norm_num

lemma gr0_ge : 30 ≤ gr0 ∧ gq ^ K1 ≤ gr0 - 1 := by
  have h : gr0 = gq ^ K1 * (gq * gq) := by rw [gr0_eq]; ring
  have hg : gq * gq = 2601 / 2500 := by unfold gq; norm_num
  have := gq170
  rw [h, hg]; constructor <;> nlinarith

lemma find_cell_tail (z τ : ℝ) (hτ : 0 < τ) (h1 : τ * (gr0 - 1) < z) (h2 : z ≤ τ * gr0) :
    ∃ m : ℕ, (m = K1 + 1 ∨ m = K1 + 2) ∧ τ * gq ^ m / gq < z ∧ z ≤ τ * gq ^ m := by
  have hq := gq_pos
  have hf := gr0_ge
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = gq ^ K1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = gq ^ (K1 + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = gq ^ (K1 + 2) := ⟨_, rfl⟩
  have hab : a = b * gq := by rw [ha, hb]; exact pow_succ gq K1
  have hca : c = a * gq := by rw [hc, ha]; exact pow_succ gq (K1 + 1)
  have hcg : c = gr0 := by rw [hc, gr0_eq]
  rw [← hb] at hf
  rcases le_or_gt z (τ * a) with hz | hz
  · refine ⟨K1 + 1, Or.inl rfl, ?_, ?_⟩
    · rw [← ha]
      have : τ * a / gq = τ * b := by rw [hab]; field_simp
      rw [this]
      have h3 := mul_le_mul_of_nonneg_left hf.2 hτ.le
      linarith
    · rw [← ha]; exact hz
  · refine ⟨K1 + 2, Or.inr rfl, ?_, ?_⟩
    · rw [← hc]
      have : τ * c / gq = τ * a := by rw [hca]; field_simp
      rw [this]; exact hz
    · rw [← hc, hcg]; exact h2

lemma exp_neg_le (x : ℝ) (hx : 3 / 5 ≤ x) : Real.exp (-x) ≤ 0.5619 := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have : (0.5619 : ℝ)⁻¹ ≤ 1.78 := by norm_num
  nlinarith

lemma tail_num (R s : ℝ) (hR1 : 1 ≤ R) (hR2 : R ≤ 1.0239) (hs : 0 < s) :
    R * (0.5619 * s) + (R - 1) * (3 * Real.exp 1 * s) ≤ s := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h1 : (R - 1) * (3 * Real.exp 1) ≤ 0.0239 * 8.16 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h2 : R * 0.5619 + (R - 1) * (3 * Real.exp 1) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hs.le]

def TailI (i : ℕ) : Prop := ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * gr0 < y →
  |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - gr0))

lemma rnAt_le (i : ℕ) : (rnAt i : ℝ) ≤ 2380290 := by
  have : rnAt i ≤ 2380290 := by
    unfold rnAt
    have h : ∀ k, k ≤ 12 → rnT.getD k 0 ≤ 2380290 := by decide +kernel
    have := KR_eq
    exact h _ (by omega)
  exact_mod_cast this

def endChk : Bool := (List.range 14).all (fun j =>
  decide (gl (rowsU.getD j 0) 171 ≤ 30000) && decide (gl (rowsU.getD j 0) 172 ≤ 30000) &&
  decide (gl (rowsL.getD j 0) 171 ≤ 30000) && decide (gl (rowsL.getD j 0) 172 ≤ 30000))

theorem endChk_true : endChk = true := by decide +kernel

lemma tab_end (i m : ℕ) (hm : m = K1 + 1 ∨ m = K1 + 2) : tabU i m ≤ 3 / 10 ^ 6 ∧ -(3 / 10 ^ 6) ≤ tabL i m := by
  have h := endChk_true
  unfold endChk at h
  rw [List.all_eq_true] at h
  have h1 := h (min (i - 40) 13) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have eU : rowOf rowsU i = rowsU.getD (min (i - 40) 13) 0 := by unfold rowOf; rfl
  have eL : rowOf rowsL i = rowsL.getD (min (i - 40) 13) 0 := by unfold rowOf; rfl
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  have key : ∀ x : ℕ, x ≤ 30000 → (x : ℝ) / 10 ^ 10 ≤ 3 / 10 ^ 6 := by
    intro x hx
    have : (x : ℝ) ≤ 30000 := by exact_mod_cast hx
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  unfold tabU tabL
  rw [eU, eL]
  have e1 : K1 + 1 = 171 := rfl
  have e2 : K1 + 2 = 172 := rfl
  rcases hm with rfl | rfl
  · rw [e1]; exact ⟨key _ a1, by have := key _ a3; linarith⟩
  · rw [e2]; exact ⟨key _ a2, by have := key _ a4; linarith⟩

lemma tail_blocks (i : ℕ) (hi : 41 ≤ i)
    (hc : ∀ m, (m = K1 + 1 ∨ m = K1 + 2) → GInv tabL tabU i m) (k : ℕ)
    (hk : ∀ M z : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * gr0 < z →
      z ≤ gτ i * gr0 + k * gτ (i - 1) →
      |Dg M (Real.exp z)| ≤ 1 / 10 ^ 6 * Real.exp (-(z / gτ i - gr0)))
    (M y : ℝ) (hM1 : (gN (i - 1) : ℝ) ≤ M) (hM2 : M ≤ (gN i : ℝ)) (hy1 : gτ i * gr0 < y)
    (hy2 : y ≤ gτ i * gr0 + (k + 1) * gτ (i - 1)) (s W : ℝ)
    (hs : s = Real.exp (-(y / gτ i - gr0))) (hs0 : 0 < s) (hW : W = 3 / 10 ^ 6 * Real.exp 1 * s) :
    ∀ p ∈ (Finset.Ioc (gN (i - 1)) ⌊M⌋₊).filter Nat.Prime,
      -W ≤ Dg ((p : ℝ) - 1 / 2) (Real.exp y / p) ∧ Dg ((p : ℝ) - 1 / 2) (Real.exp y / p) ≤ W := by
  have hgq := gq_pos
  have hτ0 := gτ_pos i
  have hτp := gτ_pred i hi
  have hτp0 := gτ_pos (i - 1)
  have hr0 := gr0_ge.1
  have hτ20 := gτ_ge i
  have hlt : gτ (i - 1) < gτ i := by rw [hτp]; nlinarith [gq_gt_one]
  have he0 := Real.exp_pos 1
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hp1, hp2⟩, hpp⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hMb : ⌊M⌋₊ ≤ gN i := by
    have := Nat.floor_mono hM2
    rwa [Nat.floor_natCast] at this
  have hpb : p ≤ gN i := hp2.trans hMb
  have hpe : (p : ℝ) ≤ Real.exp (gτ i) :=
    (Nat.cast_le.2 hpb).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlogp2 : Real.log p ≤ gτ i := by
    rw [Real.log_le_iff_le_exp hp0]; exact hpe
  have hpN : Real.exp (gτ (i - 1)) < p := by
    have h1 := Nat.lt_floor_add_one (Real.exp (gτ (i - 1)))
    have h2 : (gN (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    have h3 : (gN (i - 1) : ℝ) = (⌊Real.exp (gτ (i - 1))⌋₊ : ℝ) := rfl
    linarith
  have hlogp1 : gτ (i - 1) < Real.log p := by
    rw [Real.lt_log_iff_exp_lt hp0]; exact hpN
  have hz : Real.exp y / p = Real.exp (y - Real.log p) := by
    rw [Real.exp_sub, Real.exp_log hp0]
  rw [hz]
  have hlev1 : (gN (i - 1) : ℝ) ≤ (p : ℝ) - 1 / 2 := by
    have : (gN (i - 1) : ℝ) + 1 ≤ p := by exact_mod_cast hp1
    linarith
  have hlev2 : (p : ℝ) - 1 / 2 ≤ (gN i : ℝ) := by
    have : (p : ℝ) ≤ gN i := by exact_mod_cast hpb
    linarith
  have hz1 : gτ i * (gr0 - 1) < y - Real.log p := by
    have : gτ i * (gr0 - 1) = gτ i * gr0 - gτ i := by ring
    linarith
  have hz3 : y - Real.log p ≤ gτ i * gr0 + k * gτ (i - 1) := by
    have : ((k : ℝ) + 1) * gτ (i - 1) = k * gτ (i - 1) + gτ (i - 1) := by ring
    linarith
  by_cases hcase : gτ i * gr0 < y - Real.log p
  · have hb := hk _ _ hlev1 hlev2 hcase hz3
    have hr1 : y / gτ i - 1 ≤ (y - Real.log p) / gτ i := by
      rw [le_div_iff₀ hτ0, sub_mul, div_mul_cancel₀ _ hτ0.ne']; linarith
    have hex : Real.exp (-((y - Real.log p) / gτ i - gr0)) ≤ Real.exp 1 * s := by
      rw [hs, ← Real.exp_add]
      apply Real.exp_le_exp.2; linarith
    have hfin : 1 / 10 ^ 6 * Real.exp (-((y - Real.log p) / gτ i - gr0)) ≤ W := by
      rw [hW]
      have := mul_le_mul_of_nonneg_left hex (show (0 : ℝ) ≤ 1 / 10 ^ 6 by norm_num)
      nlinarith [mul_pos he0 hs0]
    exact abs_le.1 (hb.trans hfin)
  · push Not at hcase
    obtain ⟨m, hm, hc1, hc2⟩ := find_cell_tail _ _ hτ0 hz1 hcase
    obtain ⟨h1', h2'⟩ := hc m hm _ _ hlev1 hlev2 hc1 hc2
    obtain ⟨t1, t2⟩ := tab_end i m hm
    have hrle : y / gτ i ≤ gr0 + 1 := by
      rw [div_le_iff₀ hτ0]; nlinarith
    have hsge : Real.exp (-1) ≤ s := by
      rw [hs]; apply Real.exp_le_exp.2; linarith
    have hW3 : 3 / 10 ^ 6 ≤ W := by
      rw [hW]
      have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      have h5 := mul_le_mul_of_nonneg_left hsge he0.le
      nlinarith
    constructor <;> linarith

lemma tail_step (hG : GeoRatio) (i : ℕ) (hi : 41 ≤ i) (hprev : TailI (i - 1))
    (hc : ∀ m, (m = K1 + 1 ∨ m = K1 + 2) → GInv tabL tabU i m) (k : ℕ)
    (hk : ∀ M z : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * gr0 < z →
      z ≤ gτ i * gr0 + k * gτ (i - 1) →
      |Dg M (Real.exp z)| ≤ 1 / 10 ^ 6 * Real.exp (-(z / gτ i - gr0))) :
    ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * gr0 < y →
      y ≤ gτ i * gr0 + (k + 1) * gτ (i - 1) →
      |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - gr0)) := by
  intro M y hM1 hM2 hy1 hy2
  have hgq := gq_pos
  have hτ0 := gτ_pos i
  have hτp := gτ_pred i hi
  have hτp0 := gτ_pos (i - 1)
  have hr0 := gr0_ge.1
  have hτ20 := gτ_ge i
  have hlt : gτ (i - 1) < gτ i := by rw [hτp]; nlinarith [gq_gt_one]
  have hrr : gr0 < y / gτ i := by rw [lt_div_iff₀ hτ0]; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Real.exp (-(y / gτ i - gr0)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.exp_pos _
  obtain ⟨W, hW⟩ : ∃ W, W = 3 / 10 ^ 6 * Real.exp 1 * s := ⟨_, rfl⟩
  have he0 := Real.exp_pos 1
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hP := tail_blocks i hi hc k hk M y hM1 hM2 hy1 hy2 s W hs hs0 hW
  have hD := hprev (gN (i - 1) : ℝ) y
    (by exact_mod_cast gN_mono (show i - 1 - 1 ≤ i - 1 by omega)) le_rfl
    (by have := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < gr0 by linarith); linarith)
  have hq' : y / gτ (i - 1) = gq * (y / gτ i) := by rw [hτp]; field_simp
  have hUp : Real.exp (-(y / gτ (i - 1) - gr0)) ≤ 0.5619 * s := by
    have : -(y / gτ (i - 1) - gr0) = -(y / gτ i - gr0) + -(y / gτ i / 50) := by
      rw [hq']; unfold gq; ring
    rw [this, Real.exp_add, ← hs, mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_neg_le _ (by linarith)) hs0.le
  have hDa : -(1 / 10 ^ 6 * (0.5619 * s)) ≤ Dg (gN (i - 1) : ℝ) (Real.exp y) ∧
      Dg (gN (i - 1) : ℝ) (Real.exp y) ≤ 1 / 10 ^ 6 * (0.5619 * s) := by
    have h1 := hD.trans (mul_le_mul_of_nonneg_left hUp (show (0 : ℝ) ≤ 1 / 10 ^ 6 by norm_num))
    exact abs_le.1 h1
  have hcore := l3_core (gN (i - 1)) M (Real.exp y) W W _ _ hM1 (Real.exp_pos _).le hP hDa.1 hDa.2
  have hrat := ratio_row hG i hi
  obtain ⟨hρN, hRM⟩ := g_rho_aux i _ hi M hM1 hM2 hrat
  have hR1 : 1 ≤ 1 + (rnAt i : ℝ) / 10 ^ 8 := by
    have : (0 : ℝ) ≤ (rnAt i : ℝ) / 10 ^ 8 := by positivity
    linarith
  have hR2 : 1 + (rnAt i : ℝ) / 10 ^ 8 ≤ 1.0239 := by
    have := rnAt_le i
    have : (rnAt i : ℝ) / 10 ^ 8 ≤ 2380290 / 10 ^ 8 := by gcongr
    linarith
  have hnum := mul_le_mul_of_nonneg_left (tail_num _ s hR1 hR2 hs0) (show (0 : ℝ) ≤ 1 / 10 ^ 6 by norm_num)
  have hUb : (1 + (rnAt i : ℝ) / 10 ^ 8) * (1 / 10 ^ 6 * (0.5619 * s) + W) - W ≤ 1 / 10 ^ 6 * s := by
    rw [hW]; nlinarith
  have hUb0 : 0 ≤ 1 / 10 ^ 6 * s := by positivity
  have hup := l3_arith_up hρN (s42rho_pos _).le hRM hW0 hcore.1 hUb0 hUb
  have h4 : 4 * M ≤ Real.exp y := by
    have h1 : M ≤ Real.exp (gτ i) := hM2.trans (Nat.floor_le (Real.exp_pos _).le)
    have h2 : 4 ≤ Real.exp (y - gτ i) := by
      have := Real.add_one_le_exp (y - gτ i)
      have h30 := mul_le_mul_of_nonneg_left hr0 hτ0.le
      linarith only [this, h30, hy1, hτ20]
    have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (gτ i)).le
    rw [← Real.exp_add, show gτ i + (y - gτ i) = y by ring] at h5
    linarith only [h5, h1]
  have hlow := l3_arith_low (Lb := -(1 / 10 ^ 6 * s)) hρN (s42rho_pos _).le hRM hW0 (hcore.2 h4)
    (by linarith) (by nlinarith [hUb])
  rw [abs_le, ← hs]
  exact ⟨hlow, hup⟩

lemma tail_row (hG : GeoRatio) (i : ℕ) (hi : 41 ≤ i) (hprev : TailI (i - 1))
    (hc : ∀ m, (m = K1 + 1 ∨ m = K1 + 2) → GInv tabL tabU i m) : TailI i := by
  intro M y hM1 hM2 hy
  obtain ⟨k, hk⟩ := exists_nat_ge ((y - gτ i * gr0) / gτ (i - 1))
  have hk' : y ≤ gτ i * gr0 + k * gτ (i - 1) := by
    rw [div_le_iff₀ (gτ_pos _)] at hk; linarith
  have key : ∀ k : ℕ, ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * gr0 < y →
      y ≤ gτ i * gr0 + k * gτ (i - 1) →
      |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - gr0)) := by
    intro k
    induction k with
    | zero =>
      intro M y _ _ h1 h2
      simp at h2; linarith
    | succ k ih =>
      intro M y a b c d
      exact tail_step hG i hi hprev hc k ih M y a b c (by push_cast at d; exact d)
  exact key k M y hM1 hM2 hy hk'


/-- cells `1..NC` of row `i ≥ 41` from the cells `1..NC+1` of row `i-1` (`geo_step` without the tail cell). -/
theorem geo_step_le (hG : GeoRatio) (hD : GeoDiag) (i : ℕ) (hi : 41 ≤ i)
    (hprev : ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU (i - 1) n) :
    ∀ n, n ≤ NC → GInv tabL tabU i n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · intro M y h1 h2 h3 h4
      have hgq := gq_pos
      have e1 : gτ i * gq ^ 0 / gq = gτ i / gq := by simp
      have e2 : gτ i * gq ^ 0 = gτ i := by simp
      rw [e1] at h3; rw [e2] at h4
      obtain ⟨_, hl, _, _⟩ := edge i
      refine ⟨by rw [tab_one i hl]; exact Dg_ge _ _, ?_⟩
      have := hD i hi M y h1 h2 h3 h4
      have hu : tabU i 0 = 3 / 2 := by
        unfold tabU; rw [(edge i).1]; norm_num
      rw [hu]; exact this
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact g_cell_tab i k hi hn (ratio_row hG i hi) (fun m hm => ih m hm (by omega))
        (hprev (k + 2) (by omega) (by omega))

/-- the tail cell `NC+1` from the tail bound (generic power `c = q^(NC+1)`, to avoid big powers in binders). -/
lemma tailI_cell_gen (i : ℕ) (c : ℝ) (hc : c = gr0 * gq) (h : TailI i) :
    ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * c / gq < y → y ≤ gτ i * c →
      tabL i (NC + 1) ≤ Dg M (Real.exp y) ∧ Dg M (Real.exp y) ≤ tabU i (NC + 1) := by
  intro M y h1 h2 h3 h4
  have hgq := gq_pos
  have e : gτ i * c / gq = gτ i * gr0 := by rw [hc]; field_simp
  rw [e] at h3
  have hb := h M y h1 h2 h3
  have hτ := gτ_pos i
  have hr : gr0 < y / gτ i := by rw [lt_div_iff₀ hτ]; linarith
  have hex : Real.exp (-(y / gτ i - gr0)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hb' : |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 := by
    calc _ ≤ _ := hb
      _ ≤ 1 / 10 ^ 6 * 1 := mul_le_mul_of_nonneg_left hex (by norm_num)
      _ = _ := by ring
  have hU : tabU i (NC + 1) = 1 / 10 ^ 6 := by
    unfold tabU; rw [(edge i).2.2.1]; norm_num
  have hL : tabL i (NC + 1) = -(1 / 10 ^ 6) := by
    unfold tabL; rw [(edge i).2.2.2]; norm_num
  rw [hU, hL]
  exact abs_le.1 hb'

lemma gr0_succ : gq ^ (NC + 1) = gr0 * gq := by unfold gr0; exact pow_succ gq NC

lemma tailI_cell (i : ℕ) (h : TailI i) : GInv tabL tabU i (NC + 1) :=
  tailI_cell_gen i _ gr0_succ.symm.symm h

/-- **THE INDUCTION**: for every row `i ≥ 40`: the tail bound `TailI i` and the table cells `1..NC+1`. -/
theorem geo_full (hG : GeoRatio) (hD : GeoDiag) (hB : GeoBridge) (h40 : TailI 40) :
    ∀ i, 40 ≤ i → TailI i ∧ ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨h40, fun n h1 h2 => hB n h1 h2⟩
  | succ i hi ih =>
    have hprev : ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU (i + 1 - 1) n := by
      intro n h1 h2; simpa using ih.2 n h1 h2
    have hle := geo_step_le hG hD (i + 1) (by omega) hprev
    have hT : TailI (i + 1) := by
      refine tail_row hG (i + 1) (by omega) (by simpa using ih.1) ?_
      intro m hm
      exact hle m (by rcases hm with rfl | rfl <;> unfold NC K1 <;> omega)
    refine ⟨hT, fun n h1 h2 => ?_⟩
    by_cases hn : n ≤ NC
    · exact hle n hn
    · have : n = NC + 1 := by omega
      subst this
      exact tailI_cell (i + 1) hT

/-- `GeoTail` (all rows `i ≥ 40`) in `TailI` form (`gr0 = gq ^ NC`, `GeoTail i ↔ TailI i`), and the table invariant for all rows. -/
theorem geoTailI_full (hG : GeoRatio) (hD : GeoDiag) (hB : GeoBridge) (h40 : TailI 40) :
    ∀ i, 40 ≤ i → TailI i :=
  fun i hi => (geo_full hG hD hB h40 i hi).1

theorem geo_inv_full (hG : GeoRatio) (hD : GeoDiag) (hB : GeoBridge) (h40 : TailI 40) :
    ∀ i, 40 ≤ i → ∀ n, 1 ≤ n → n ≤ NC + 1 → GInv tabL tabU i n :=
  fun i hi => (geo_full hG hD hB h40 i hi).2

end
end L3GeoTailInd
/-! ## glue and the final theorems -/
section L3GTailFinal
noncomputable section
open GeoT

lemma rowOf_rowsU_40 : rowOf rowsU 40 = BridgeP.urow := by decide +kernel
lemma rowOf_rowsL_40 : rowOf rowsL 40 = BridgeP.lrow := by decide +kernel

lemma tabU_40 (n : ℕ) : tabU 40 n = BridgeP.tU0 n := by
  unfold tabU BridgeP.tU0; rw [rowOf_rowsU_40]; rfl
lemma tabL_40 (n : ℕ) : tabL 40 n = BridgeP.tL0 n := by
  unfold tabL BridgeP.tL0; rw [rowOf_rowsL_40]; rfl

/-- `GeoBridge` of L3Geo from the row-40 premise of `BridgeP`. -/
theorem geoBridge_of_40 (hJ : BridgeP.L3Row40Prem) (hT : BridgeP.L3TailRow40) : GeoBridge := by
  intro n h1 h2
  have h := BridgeP.geo_bridge_40 hJ hT n h1 h2
  intro M y a b c d
  have := h M y a b c d
  rw [tabL_40, tabU_40]
  exact this

lemma tailI_of_gen (i : ℕ) (c : ℝ) (hc : c = gr0)
    (h : ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * c < y →
      |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - c))) : TailI i := by
  subst hc; exact h

lemma gen_of_tailI (i : ℕ) (c : ℝ) (hc : c = gr0) (h : TailI i) :
    ∀ M y : ℝ, (gN (i - 1) : ℝ) ≤ M → M ≤ (gN i : ℝ) → gτ i * c < y →
      |Dg M (Real.exp y)| ≤ 1 / 10 ^ 6 * Real.exp (-(y / gτ i - c)) := by
  subst hc; exact h

lemma gr0_pow : gq ^ NC = gr0 := by unfold gr0; rfl

/-- `TailI 40` from the row-40 tail premise. -/
theorem tailI_40 (hT : BridgeP.L3TailRow40) : TailI 40 :=
  tailI_of_gen 40 _ gr0_pow (BridgeP.geo_tail_aux _ BridgeP.gq_NC_ge hT)

/-- `GeoTail` of L3Geo (same text) from `TailI`. -/
theorem geoTail_of_tailI (h : ∀ i, 40 ≤ i → TailI i) : GeoTail :=
  fun i hi => gen_of_tailI i _ gr0_pow (h i hi)

/-- **MAIN**: `GeoTail` (for all rows `i ≥ 40`, literally the statement of L3Geo.lean) from `GeoRatio`, `GeoDiag` (proved in L3GeoRatio / L3GeoDiag)
and the two row-40 premises `BridgeP.L3Row40Prem`, `BridgeP.L3TailRow40` (proved in L3Join / L3Tail). -/
theorem geoTail_final (hG : GeoRatio) (hD : GeoDiag) (hJ : BridgeP.L3Row40Prem) (hT : BridgeP.L3TailRow40) : GeoTail :=
  geoTail_of_tailI (geoTailI_full hG hD (geoBridge_of_40 hJ hT) (tailI_40 hT))

/-- **MAIN**: `GeoTailCell` (literally the statement of L3Geo.lean). -/
theorem geoTailCell_final (hG : GeoRatio) (hD : GeoDiag) (hJ : BridgeP.L3Row40Prem) (hT : BridgeP.L3TailRow40) : GeoTailCell :=
  fun i hi => geo_inv_full hG hD (geoBridge_of_40 hJ hT) (tailI_40 hT) i (by omega) (NC + 1) (by omega) le_rfl

/-- all three: `GeoBridge ∧ GeoTail ∧ GeoTailCell` from the row-40 premises (and `GeoRatio`, `GeoDiag`). -/
theorem geo_premises_final (hG : GeoRatio) (hD : GeoDiag) (hJ : BridgeP.L3Row40Prem) (hT : BridgeP.L3TailRow40) :
    GeoBridge ∧ GeoTail ∧ GeoTailCell :=
  ⟨geoBridge_of_40 hJ hT, geoTail_final hG hD hJ hT, geoTailCell_final hG hD hJ hT⟩

end
end L3GTailFinal

