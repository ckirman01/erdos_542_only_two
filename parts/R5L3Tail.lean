module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Real.Archimedean
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
public import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
public import TauCeti.NumberTheory.Mertens
public import parts.R5L3Join

@[expose] public section

/-!
# R5L3Tail
-/

namespace JoinP
-- ===== the column tail j > 480 =====
section L3Tail
open Finset

noncomputable section
open Classical

def L3TabG (Lt Ut : ℕ → ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 6 ≤ i → i ≤ 40 → ∀ j : ℕ, j ≤ 480 → L3Inv Lt Ut i j

/-- PREMISE: the table of L3Join (`∀ i, 6 ≤ i → i ≤ 40 → ∀ j ≤ 480, L3Inv l3wL l3wU i j`), discharged by `l3_inv_rows6_40`. -/
def L3TabPremise : Prop :=
  ∀ i : ℕ, 6 ≤ i → i ≤ 40 → ∀ j : ℕ, j ≤ 480 → L3Inv l3wL l3wU i j


/-- tail amplitudes `Q_i` (units `10^-12`), `i = 6 .. 40`: `Q_i ≥` the table in the columns 441..480 and
`R_i Q_{i-1} + (R_i - 1) Q_i (32/31)^i ≤ Q_i`. -/
def qT : List ℕ := [2, 3, 5, 7, 9, 12, 15, 19, 24, 29, 35, 42, 50, 59, 69, 81, 94, 109, 126, 145, 173, 205, 241, 283, 331, 386, 448, 519, 601, 695, 802, 925, 1066, 1228, 2310]
def qv (i : ℕ) : ℕ := qT.getD (i - 6) 0
def qr (i : ℕ) : ℝ := (qv i : ℝ) / 10 ^ 12
/-- the geometric decay `(31/32)^(j-480)` (`1` for `j ≤ 480`). -/
@[irreducible] def tg (j : ℕ) : ℝ := (31 / 32 : ℝ) ^ (j - 480)

/-- the extended tables: the given table for `j ≤ 480`, `± Q_i (31/32)^(j-480)` beyond. -/
def tU (Ut : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := if j ≤ 480 then Ut i j else qr i * tg j
def tL (Lt : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := if j ≤ 480 then Lt i j else -(qr i * tg j)

/-- the table side condition: columns 441..480 are `≤ Q_i`. -/
def L3QCols (Lt Ut : ℕ → ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 6 ≤ i → i ≤ 40 → ∀ j : ℕ, 441 ≤ j → j ≤ 480 → Ut i j ≤ qr i ∧ -(qr i) ≤ Lt i j

def qRec : Bool :=
  (List.range 34).all fun k =>
    decide ((10 ^ 6 + rnum k) * qv (k + 6) * 31 ^ (k + 7) + rnum k * qv (k + 7) * 32 ^ (k + 7)
      ≤ qv (k + 7) * 10 ^ 6 * 31 ^ (k + 7))

theorem qRec_ok : qRec = true := by decide +kernel

theorem tg_pos (j : ℕ) : 0 < tg j := by unfold tg; positivity
theorem tg_le_one (j : ℕ) : tg j ≤ 1 := by
  unfold tg; exact pow_le_one₀ (by norm_num) (by norm_num)
theorem tg_anti {a b : ℕ} (h : a ≤ b) : tg b ≤ tg a := by
  unfold tg
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right h 480)
theorem tg_of_le {j : ℕ} (h : j ≤ 480) : tg j = 1 := by
  unfold tg; rw [Nat.sub_eq_zero_of_le h]; simp
theorem tg_sub (i j : ℕ) (hj : 480 < j) (hi : i ≤ j) : tg (j - i) * (31 / 32 : ℝ) ^ i ≤ tg j := by
  unfold tg
  by_cases h : 480 ≤ j - i
  · rw [← pow_add]
    have : j - i - 480 + i = j - 480 := by omega
    rw [this]
  · rw [show j - i - 480 = 0 by omega, pow_zero, one_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem qr_nonneg (i : ℕ) : 0 ≤ qr i := by unfold qr; positivity

/-- the table entries in the columns `≥ 441` are bounded by the amplitude times the decay. -/
theorem tab_bd (Lt Ut : ℕ → ℕ → ℝ) (hQ : L3QCols Lt Ut) (i : ℕ) (h6 : 6 ≤ i) (h40 : i ≤ 40) (j : ℕ)
    (hj : 441 ≤ j) : tU Ut i j ≤ qr i * tg j ∧ -(qr i * tg j) ≤ tL Lt i j := by
  by_cases h : j ≤ 480
  · have := hQ i h6 h40 j hj h
    unfold tU tL
    rw [if_pos h, if_pos h, tg_of_le h, mul_one]
    exact this
  · unfold tU tL
    rw [if_neg h, if_neg h]
    exact ⟨le_rfl, le_rfl⟩

theorem tab_inv_le (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hj : j ≤ 480) :
    L3Inv (tL Lt) (tU Ut) i j ↔ L3Inv Lt Ut i j := by
  unfold L3Inv tL tU
  rw [if_pos hj, if_pos hj]

/-- the arithmetic of the tail closure: `R_i Q_{i-1} + (R_i - 1) Q_i (32/31)^i ≤ Q_i`. -/
theorem l3t_arith (i : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) :
    (l3R i : ℝ) * qr (i - 1) + ((l3R i : ℝ) - 1) * (qr i * (32 / 31 : ℝ) ^ i) ≤ qr i := by
  have h := qRec_ok
  unfold qRec at h
  rw [List.all_eq_true] at h
  have h2 := h (i - 7) (List.mem_range.2 (by omega))
  rw [decide_eq_true_eq] at h2
  have e1 : i - 7 + 6 = i - 1 := by omega
  have e2 : i - 7 + 7 = i := by omega
  rw [e1, e2] at h2
  have h3 : (((10 ^ 6 + rnum (i - 7)) * qv (i - 1) * 31 ^ i + rnum (i - 7) * qv i * 32 ^ i : ℕ) : ℝ)
      ≤ ((qv i * 10 ^ 6 * 31 ^ i : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  have hl : (l3R i : ℝ) = 1 + (rnum (i - 7) : ℝ) / 10 ^ 6 := by
    unfold l3R; push_cast; norm_num
  rw [hl]
  unfold qr
  rw [div_pow]
  have h31 : (0 : ℝ) < 31 ^ i := by positivity
  have hq : (qv i : ℝ) / 10 ^ 12 - ((1 + (rnum (i - 7) : ℝ) / 10 ^ 6) * ((qv (i - 1) : ℝ) / 10 ^ 12)
      + (1 + (rnum (i - 7) : ℝ) / 10 ^ 6 - 1) * ((qv i : ℝ) / 10 ^ 12 * (32 ^ i / 31 ^ i)))
      = ((qv i : ℝ) * 10 ^ 6 * 31 ^ i - ((10 ^ 6 + (rnum (i - 7) : ℝ)) * qv (i - 1) * 31 ^ i
          + rnum (i - 7) * qv i * 32 ^ i)) / (10 ^ 12 * 10 ^ 6 * 31 ^ i) := by
    field_simp
    ring
  have : 0 ≤ (qv i : ℝ) / 10 ^ 12 - ((1 + (rnum (i - 7) : ℝ) / 10 ^ 6) * ((qv (i - 1) : ℝ) / 10 ^ 12)
      + (1 + (rnum (i - 7) : ℝ) / 10 ^ 6 - 1) * ((qv i : ℝ) / 10 ^ 12 * (32 ^ i / 31 ^ i))) := by
    rw [hq]; apply div_nonneg (by linarith) (by positivity)
  linarith

def qCols : Bool :=
  (List.range 35).all fun k => (List.range 40).all fun m =>
    decide (L3T.fld (uT (k + 6)) (m + 441) ≤ qv (k + 6)) && decide (L3T.fld (lT (k + 6)) (m + 441) ≤ qv (k + 6))

theorem qCols_ok : qCols = true := by decide +kernel

/-- the real table `l3wL, l3wU` satisfies the side condition of the tail. -/
theorem l3t_cols : L3QCols l3wL l3wU := by
  intro i h6 h40 j hj1 hj2
  have h := qCols_ok
  unfold qCols at h
  rw [List.all_eq_true] at h
  have h2 := h (i - 6) (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 (j - 441) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  have e1 : i - 6 + 6 = i := by omega
  have e2 : j - 441 + 441 = j := by omega
  rw [e1, e2] at h3
  unfold l3wU l3wL qr
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h3.1) (by positivity)
  · rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3.2) (by positivity)

/-- ROW 6, `j > 480`: Legendre (`l3_base`, `N_6 = 20`, `2^8` divisors), `|D| ≤ 1024 e^{-y}/(b ρ_20) ≤ 2·10^-12 (31/32)^(j-480)`. -/
theorem l3t_row6 (Lt Ut : ℕ → ℕ → ℝ) (j : ℕ) (hj : 480 < j) : L3Inv (tL Lt) (tU Ut) 6 j := by
  intro M y hM1 hM2 hy1 hy2
  have hjR : (481 : ℝ) ≤ j := by exact_mod_cast hj
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM1
  have hM20 : M ≤ 20 := by
    have h := hM2
    rw [l3w_N6] at h
    exact_mod_cast h
  have hx4 : 4 ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have hq : (6065306597126335 : ℝ) / 10 ^ 16 ≤ 61 / 100 := by norm_num
  have hε := l3w_expq_pow j y (by linarith) (by omega)
  have hb := l3w_base_eps M (Real.exp y) (((6065306597126335 : ℝ) / 10 ^ 16) ^ (j - 1))
    (13862943606 / 10 ^ 10) (1658880 / 9699690) (by norm_num) l3w_log4 (by norm_num) hM0 hM20 hx4 hε
    (by rw [l3w_rho20])
  have hpow : ((6065306597126335 : ℝ) / 10 ^ 16) ^ (j - 1) ≤ (61 / 100) ^ 479 * (31 / 32 : ℝ) ^ (j - 480) := by
    rw [show j - 1 = 479 + (j - 480) by omega, pow_add]
    apply mul_le_mul (pow_le_pow_left₀ (by norm_num) hq 479)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
  have hnum : 1024 * ((61 / 100 : ℝ) ^ 479) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690)) ≤ 2 / 10 ^ 12 := by
    rw [show (61 / 100 : ℝ) ^ 479 = (61 / 100) ^ 239 * (61 / 100) ^ 240 by rw [← pow_add]]
    norm_num
  have hfin : |Dg M (Real.exp y)| ≤ qr 6 * tg j := by
    refine hb.trans ?_
    have h1 : 1024 * ((6065306597126335 : ℝ) / 10 ^ 16) ^ (j - 1) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690))
        ≤ 1024 * ((61 / 100) ^ 479 * (31 / 32 : ℝ) ^ (j - 480)) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    refine h1.trans ?_
    have h2 : 1024 * ((61 / 100 : ℝ) ^ 479 * (31 / 32 : ℝ) ^ (j - 480)) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690))
        = (1024 * ((61 / 100 : ℝ) ^ 479) / ((13862943606 / 10 ^ 10) * (1658880 / 9699690))) * (31 / 32 : ℝ) ^ (j - 480) := by
      field_simp
    rw [h2]
    have h3 : qr 6 = 2 / 10 ^ 12 := by
      unfold qr qv qT; norm_num
    rw [h3]
    unfold tg
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  have h4 := abs_le.1 hfin
  have e1 : tL Lt 6 j = -(qr 6 * tg j) := by unfold tL; simp only [if_neg (show ¬ j ≤ 480 by omega)]
  have e2 : tU Ut 6 j = qr 6 * tg j := by unfold tU; simp only [if_neg (show ¬ j ≤ 480 by omega)]
  rw [e1, e2]
  exact h4


/-- the sub-cell bounds `W = Q_i tg(j-i)` of the two sub-cells `j-i`, `j-i+1`. -/
theorem l3t_subb (Lt Ut : ℕ → ℕ → ℝ) (hQ : L3QCols Lt Ut) (i j : ℕ) (h6 : 6 ≤ i) (h40 : i ≤ 40)
    (hj : 480 < j) :
    (tU Ut i (j - i) ≤ qr i * tg (j - i) ∧ -(qr i * tg (j - i)) ≤ tL Lt i (j - i)) ∧
    (tU Ut i (j - i + 1) ≤ qr i * tg (j - i) ∧ -(qr i * tg (j - i)) ≤ tL Lt i (j - i + 1)) := by
  have hb1 := tab_bd Lt Ut hQ i h6 h40 (j - i) (by omega)
  have hb2 := tab_bd Lt Ut hQ i h6 h40 (j - i + 1) (by omega)
  have hq0 := qr_nonneg i
  have g1 : tg (j - i + 1) ≤ tg (j - i) := tg_anti (by omega)
  have h1 := mul_le_mul_of_nonneg_left g1 hq0
  exact ⟨hb1, hb2.1.trans h1, le_trans (neg_le_neg h1) hb2.2⟩

theorem l3t_key (i j : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) (hj : 480 < j) :
    (l3R i : ℝ) * (qr (i - 1) * tg j) + ((l3R i : ℝ) - 1) * (qr i * tg (j - i)) ≤ qr i * tg j := by
  have hq0 := qr_nonneg i
  have hA := l3t_arith i h7 h40
  have hgs := tg_sub i j hj (by omega)
  have hpos : (0 : ℝ) < (32 / 31 : ℝ) ^ i := by positivity
  have hinv : (31 / 32 : ℝ) ^ i * (32 / 31 : ℝ) ^ i = 1 := by
    rw [← mul_pow]; norm_num
  have hgs2 : tg (j - i) ≤ tg j * (32 / 31 : ℝ) ^ i := by
    have := mul_le_mul_of_nonneg_right hgs hpos.le
    calc tg (j - i) = tg (j - i) * ((31 / 32 : ℝ) ^ i * (32 / 31 : ℝ) ^ i) := by rw [hinv, mul_one]
      _ = tg (j - i) * (31 / 32 : ℝ) ^ i * (32 / 31 : ℝ) ^ i := by ring
      _ ≤ _ := this
  have hl : (l3R i : ℝ) = 1 + (rnum (i - 7) : ℝ) / 10 ^ 6 := by
    unfold l3R; push_cast; norm_num
  have hR1 : 0 ≤ (l3R i : ℝ) - 1 := by
    rw [hl]; have : (0 : ℝ) ≤ (rnum (i - 7) : ℝ) / 10 ^ 6 := by positivity
    linarith
  have hgp := tg_pos j
  have h1 : ((l3R i : ℝ) - 1) * (qr i * tg (j - i)) ≤ ((l3R i : ℝ) - 1) * (qr i * (tg j * (32 / 31 : ℝ) ^ i)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs2 hq0) hR1
  have h2 := mul_le_mul_of_nonneg_left hA hgp.le
  nlinarith [h1, h2]

theorem l3t_vals (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hj : 480 < j) :
    tU Ut (i - 1) j = qr (i - 1) * tg j ∧ tU Ut i j = qr i * tg j ∧ tL Lt i j = -(qr i * tg j) ∧
      tL Lt (i - 1) j = -(qr (i - 1) * tg j) := by
  have h : ¬ j ≤ 480 := by omega
  unfold tU tL
  simp only [if_neg h]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- one tail cell, from the two sub-cells, the previous row and the numeric facts. -/
theorem l3t_cell (Lt Ut : ℕ → ℕ → ℝ) (i j : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) (hj : 480 < j)
    (hRi : s42rho (l3N (i - 1)) ≤ (l3R i : ℝ) * s42rho (l3N i))
    (hs1 : L3Inv (tL Lt) (tU Ut) i (j - i)) (hs2 : L3Inv (tL Lt) (tU Ut) i (j - i + 1))
    (hb1 : tU Ut i (j - i) ≤ qr i * tg (j - i) ∧ -(qr i * tg (j - i)) ≤ tL Lt i (j - i))
    (hb2 : tU Ut i (j - i + 1) ≤ qr i * tg (j - i) ∧ -(qr i * tg (j - i)) ≤ tL Lt i (j - i + 1))
    (hprev : L3Inv (tL Lt) (tU Ut) (i - 1) j) : L3Inv (tL Lt) (tU Ut) i j := by
  have hq0 := qr_nonneg i
  have hgi := tg_pos (j - i)
  have hgp := tg_pos j
  have hW : 0 ≤ qr i * tg (j - i) := mul_nonneg hq0 hgi.le
  have key := l3t_key i j h7 h40 hj
  obtain ⟨hUj, hUi, hLi, hLj⟩ := l3t_vals Lt Ut i j (by omega) hj
  have hup := l3_cell_up (tL Lt) (tU Ut) i j (by omega) (by omega) (l3R i : ℝ) (qr i * tg (j - i))
    (qr i * tg (j - i)) hRi hW hs1 hs2 hb1.2 hb2.2 hb1.1 hb2.1 hprev
    (by rw [hUi]; exact mul_nonneg hq0 hgp.le)
    (by rw [hUj, hUi]; nlinarith [key])
  have hwin : (i : ℝ) / 2 + Real.log 4 ≤ ((j : ℝ) - 1) / 2 := by
    have hl4 := l3w_log4_le
    have h1 : (i : ℝ) ≤ 40 := by exact_mod_cast h40
    have h2 : (481 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hlow := l3_cell_low (tL Lt) (tU Ut) i j (by omega) (by omega) (l3R i : ℝ) (qr i * tg (j - i))
    (qr i * tg (j - i)) hRi hW hs1 hs2 hb1.2 hb2.2 hb1.1 hb2.1 hprev hwin
    (by rw [hLi]; exact neg_nonpos.2 (mul_nonneg hq0 hgp.le))
    (by rw [hLj, hLi]; nlinarith [key])
  intro M y hM1 hM2 hy1 hy2
  exact ⟨hlow M y hM1 hM2 hy1 hy2, hup M y hM1 hM2 hy1 hy2⟩

/-- **the row step for the columns `j > 480`** (strong induction on `j`; `j ≤ 480` is the table premise). -/
theorem l3t_step (Lt Ut : ℕ → ℕ → ℝ) (hT : L3TabG Lt Ut) (hQ : L3QCols Lt Ut) (hR : L3RatioPremise)
    (i : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) (hprev : ∀ j, L3Inv (tL Lt) (tU Ut) (i - 1) j) :
    ∀ j, L3Inv (tL Lt) (tU Ut) i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    rcases le_or_gt j 480 with hj | hj
    · exact (tab_inv_le Lt Ut i j hj).2 (hT i (by omega) h40 j hj)
    · obtain ⟨hb1, hb2⟩ := l3t_subb Lt Ut hQ i j (by omega) h40 hj
      exact l3t_cell Lt Ut i j h7 h40 hj (hR i h7 h40) (IH (j - i) (by omega)) (IH (j - i + 1) (by omega))
        hb1 hb2 (hprev j)

/-- **MAIN (tail):** under the table premise (`j ≤ 480`), the ratio premise and the column condition, the extended
tables `tL Lt`, `tU Ut` (± `Q_i (31/32)^(j-480)` beyond `480`) satisfy `L3Inv` in ALL columns, rows `6 .. 40`. -/
theorem l3t_main (Lt Ut : ℕ → ℕ → ℝ) (hT : L3TabG Lt Ut) (hQ : L3QCols Lt Ut) (hR : L3RatioPremise) :
    ∀ i : ℕ, 6 ≤ i → i ≤ 40 → ∀ j : ℕ, L3Inv (tL Lt) (tU Ut) i j := by
  intro i h6
  induction i, h6 using Nat.le_induction with
  | base =>
    intro _ j
    rcases le_or_gt j 480 with hj | hj
    · exact (tab_inv_le Lt Ut 6 j hj).2 (hT 6 le_rfl (by norm_num) j hj)
    · exact l3t_row6 Lt Ut j hj
  | succ n hn ih =>
    intro h40
    exact l3t_step Lt Ut hT hQ hR (n + 1) (by omega) h40 (ih (by omega))

/-- the table `l3wL, l3wU` of L3Wire/L3Join, all columns. -/
theorem l3t_main_tab (hT : L3TabPremise) (hR : L3RatioPremise) :
    ∀ i : ℕ, 6 ≤ i → i ≤ 40 → ∀ j : ℕ, L3Inv (tL l3wL) (tU l3wU) i j :=
  l3t_main l3wL l3wU hT l3t_cols hR

/-- **the continuous tail bound**: `y > 240`, `M ∈ [N_{i-1}, N_i]`:  `|D_M(e^y)| ≤ Q_i · 10^-12 · e^{-(y-240)/16}`. -/
theorem l3t_tail (Lt Ut : ℕ → ℕ → ℝ) (hT : L3TabG Lt Ut) (hQ : L3QCols Lt Ut) (hR : L3RatioPremise)
    (i : ℕ) (h6 : 6 ≤ i) (h40 : i ≤ 40) (M y : ℝ) (hM1 : (l3N (i - 1) : ℝ) ≤ M) (hM2 : M ≤ (l3N i : ℝ))
    (hy : 240 < y) : |Dg M (Real.exp y)| ≤ qr i * Real.exp (-((y - 240) / 16)) := by
  have hy0 : 0 ≤ 2 * y := by linarith
  set j := ⌈2 * y⌉₊ with hjdef
  have hj1 : (2 * y) ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < 2 * y + 1 := Nat.ceil_lt_add_one hy0
  have hj : 480 < j := by
    have : ((480 : ℕ) : ℝ) < 2 * y := by push_cast; linarith
    exact Nat.lt_ceil.2 this
  have hinv := l3t_main Lt Ut hT hQ hR i h6 h40 j M y hM1 hM2 (by linarith) (by linarith)
  have e1 : tL Lt i j = -(qr i * tg j) := by unfold tL; simp only [if_neg (show ¬ j ≤ 480 by omega)]
  have e2 : tU Ut i j = qr i * tg j := by unfold tU; simp only [if_neg (show ¬ j ≤ 480 by omega)]
  rw [e1, e2] at hinv
  have hq0 := qr_nonneg i
  have hg : tg j ≤ Real.exp (-((y - 240) / 16)) := by
    unfold tg
    have h1 : (31 / 32 : ℝ) ≤ Real.exp (-(1 / 32)) := by
      have := Real.add_one_le_exp (-(1 / 32 : ℝ)); linarith
    calc (31 / 32 : ℝ) ^ (j - 480) ≤ Real.exp (-(1 / 32)) ^ (j - 480) :=
          pow_le_pow_left₀ (by norm_num) h1 _
      _ = Real.exp (((j - 480 : ℕ) : ℝ) * (-(1 / 32))) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-((y - 240) / 16)) := by
          apply Real.exp_le_exp.2
          rw [Nat.cast_sub hj.le]
          push_cast
          linarith
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left hg hq0
    linarith [hinv.1]
  · have h := mul_le_mul_of_nonneg_left hg hq0
    linarith [hinv.2]

end
end L3Tail



/-- row 40, the continuous column tail (premise-free): `l3t_tail` at `i = 40` with the tables of L3Join. -/
theorem l3t_tail_row40 (M y : ℝ) (hM1 : (l3N (40 - 1) : ℝ) ≤ M) (hM2 : M ≤ (l3N 40 : ℝ)) (hy : 240 < y) :
    |Dg M (Real.exp y)| ≤ qr 40 * Real.exp (-((y - 240) / 16)) :=
  l3t_tail l3wL l3wU (fun i h6 h40 => l3_inv_rows6_40 i h6 h40) l3t_cols L3P.l3_ratio_premise 40 (by norm_num) le_rfl M y hM1 hM2 hy

end JoinP

