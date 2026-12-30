module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import parts.R5T1Frame

@[expose] public section

/-!
# R5T1Sharp
Sharp-tail lemmas of table 1 (root names): the declarations that RelaxedCovSmall and RelaxedCovRest had in common (text identical, checked by script).
-/

open Finset

/-- Abel step: `g` has partial sums `S x = ∑_{j<x} g (j+1)` in `[-m, M]`; then the weighted tail
`∑_{a < j ≤ b} g j / j ≥ -(S a + m)/(a+1) ≥ -(M+m)/(a+1)`. -/
theorem abel_lower (g : ℕ → ℚ) (m : ℚ) (hm : ∀ x, -m ≤ ∑ j ∈ range x, g (j + 1)) (a : ℕ) :
    ∀ b, a ≤ b → ((∑ j ∈ range b, g (j + 1)) + m) / (b + 1) - ((∑ j ∈ range a, g (j + 1)) + m) / (a + 1)
      ≤ ∑ j ∈ Ioc a b, g j / j := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, Finset.sum_range_succ]
    have h1 := hm (b + 1)
    rw [Finset.sum_range_succ] at h1
    have hb : (0 : ℚ) < b + 1 := by positivity
    have hb2 : (0 : ℚ) < b + 1 + 1 := by positivity
    set S := ∑ j ∈ range b, g (j + 1)
    have h2 : (S + m + g (b + 1)) / ((b + 1 : ℕ) + 1) ≤ (S + m + g (b + 1)) / (b + 1) := by
      push_cast
      apply div_le_div_of_nonneg_left (by linarith) hb (by linarith)
    have h3 : g (↑(b + 1) : ℕ) / ((b + 1 : ℕ) : ℚ) = g (b + 1) / (b + 1) := by push_cast; rfl
    push_cast at h2 h3 ⊢
    have h4 : (S + m) / (b + 1) + g (b + 1) / (b + 1) = (S + m + g (b + 1)) / (b + 1) := by ring
    have h5 : S + g (b + 1) + m = S + m + g (b + 1) := by ring
    rw [h5]
    linarith

theorem abel_tail (g : ℕ → ℚ) (m M : ℚ) (hm : ∀ x, -m ≤ ∑ j ∈ range x, g (j + 1))
    (hM : ∀ x, ∑ j ∈ range x, g (j + 1) ≤ M) (a b : ℕ) (hab : a ≤ b) :
    -(M + m) / (a + 1) ≤ ∑ j ∈ Ioc a b, g j / j := by
  have h := abel_lower g m hm a b hab
  have h1 := hm b
  have h2 := hM a
  have ha : (0 : ℚ) < a + 1 := by positivity
  have hb : (0 : ℚ) < b + 1 := by positivity
  have h3 : 0 ≤ ((∑ j ∈ range b, g (j + 1)) + m) / (b + 1) := div_nonneg (by linarith) hb.le
  have h4 : ((∑ j ∈ range a, g (j + 1)) + m) / (a + 1) ≤ (M + m) / (a + 1) :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  have : -(M + m) / (a + 1) = -((M + m) / (a + 1)) := by ring
  linarith

/-- harmonic sums dominate logs -/
theorem harm_log (a : ℕ) : ∀ c, a ≤ c →
    Real.log ((c : ℝ) + 1) - Real.log ((a : ℝ) + 1) ≤ ∑ j ∈ Ioc a c, (1 : ℝ) / j := by
  intro c hac
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Finset.sum_Ioc_succ_top hac]
    have hc : (0 : ℝ) < c + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (c + 1 + 1) / (c + 1) by positivity)
    have h2 : Real.log ((c + 1 + 1) / (c + 1)) = Real.log ((c : ℝ) + 1 + 1) - Real.log ((c : ℝ) + 1) :=
      Real.log_div (by positivity) (by positivity)
    have h3 : ((c : ℝ) + 1 + 1) / (c + 1) - 1 = 1 / ((c + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    push_cast at h3 ⊢
    linarith

/-- rational lower bound for `log (1 + 1/s)` (three terms of the series). -/
def Lam (s : ℕ) : ℚ := 2 / (2 * s + 1) + 2 / (3 * (2 * s + 1) ^ 3) + 2 / (5 * (2 * s + 1) ^ 5)

theorem Lam_le (s : ℕ) (hs : 1 ≤ s) : ((Lam s : ℚ) : ℝ) ≤ Real.log (((s : ℝ) + 1)) - Real.log s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h := Real.hasSum_log_one_add_inv hs'
  have hl : Real.log (1 + (s : ℝ)⁻¹) = Real.log ((s : ℝ) + 1) - Real.log s := by
    rw [show (1 + (s : ℝ)⁻¹) = ((s : ℝ) + 1) / s by field_simp, Real.log_div (by positivity) (by positivity)]
  rw [hl] at h
  have hnn : ∀ k ∉ Finset.range 3, 0 ≤ (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (s : ℝ) + 1)) ^ (2 * k + 1) := by
    intro k _; positivity
  have := sum_le_hasSum (Finset.range 3) hnn h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  unfold Lam
  push_cast
  norm_num at this ⊢
  have e : ∀ k : ℕ, True := fun _ => trivial
  convert this using 1
  field_simp

theorem Lam_sum (b0 : ℕ) (hb0 : 1 ≤ b0) : ∀ b1, b0 ≤ b1 →
    (((∑ s ∈ Ico b0 b1, Lam s : ℚ)) : ℝ) ≤ Real.log b1 - Real.log b0 := by
  intro b1 h
  induction b1, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ico_succ_top hb]
    have := Lam_le b (by omega)
    push_cast at ih this ⊢
    linarith

theorem log_floor_bound (t b0 b1 : ℕ) (h0 : 0 < b0) (h1 : 0 < b1) (ht : 0 < t) :
    Real.log b1 - Real.log b0 - (b1 : ℝ) / t ≤
      Real.log (((t / b0 : ℕ) : ℝ) + 1) - Real.log (((t / b1 : ℕ) : ℝ) + 1) := by
  have hb0 : (0 : ℝ) < b0 := by exact_mod_cast h0
  have hb1 : (0 : ℝ) < b1 := by exact_mod_cast h1
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hX : (t : ℝ) / b0 ≤ ((t / b0 : ℕ) : ℝ) + 1 := by
    have := Nat.lt_div_mul_add (a := t) h0
    have h : (t : ℝ) < ((t / b0 : ℕ) : ℝ) * b0 + b0 := by exact_mod_cast this
    rw [div_le_iff₀ hb0]; nlinarith
  have hY : ((t / b1 : ℕ) : ℝ) + 1 ≤ ((t : ℝ) + b1) / b1 := by
    have h : ((t / b1 : ℕ) : ℝ) * b1 ≤ t := by exact_mod_cast Nat.div_mul_le_self t b1
    rw [le_div_iff₀ hb1]; nlinarith
  have hYpos : (0 : ℝ) < ((t / b1 : ℕ) : ℝ) + 1 := by positivity
  have e1 := Real.log_le_log (by positivity) hX
  have e2 := Real.log_le_log hYpos hY
  rw [Real.log_div htr.ne' hb0.ne'] at e1
  rw [Real.log_div (by positivity) hb1.ne'] at e2
  have e3 : Real.log ((t : ℝ) + b1) = Real.log t + Real.log (1 + (b1 : ℝ) / t) := by
    rw [← Real.log_mul htr.ne' (by positivity)]
    congr 1; field_simp
  have e4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (b1 : ℝ) / t by positivity)
  linarith

theorem block (f : ℕ → ℚ) (μ m M : ℚ) (hμ : 0 ≤ μ)
    (hm : ∀ x, -m ≤ ∑ j ∈ range x, (f (j + 1) - μ))
    (hM : ∀ x, ∑ j ∈ range x, (f (j + 1) - μ) ≤ M) (t b0 b1 : ℕ)
    (h0 : 0 < b0) (h01 : b0 ≤ b1) (ht : 0 < t) :
    (μ : ℝ) * (Real.log b1 - Real.log b0) - (((μ + M + m) * b1 / t : ℚ) : ℝ) ≤
      (((∑ j ∈ Ioc (t / b1) (t / b0), f j / j : ℚ)) : ℝ) := by
  have h1 : 0 < b1 := by omega
  set a := t / b1 with ha
  set c := t / b0 with hc
  have hac : a ≤ c := Nat.div_le_div_left h01 h0
  have hsplit : ∑ j ∈ Ioc a c, f j / j = ∑ j ∈ Ioc a c, (f j - μ) / j + μ * ∑ j ∈ Ioc a c, (1 : ℚ) / j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hT := abel_tail (fun j => f j - μ) m M hm hM a c hac
  have hMm : 0 ≤ M + m := by
    have := hm 0; have := hM 0; simp at *; linarith
  have hH := harm_log a c hac
  have hlog := log_floor_bound t b0 b1 h0 h1 ht
  have hH' : (((∑ j ∈ Ioc a c, (1 : ℚ) / j : ℚ)) : ℝ) = ∑ j ∈ Ioc a c, (1 : ℝ) / j := by push_cast; rfl
  have haa : (1 : ℚ) / (a + 1) ≤ b1 / t := by
    have htq : (0 : ℚ) < t := by exact_mod_cast ht
    have hb1q : (0 : ℚ) < b1 := by exact_mod_cast h1
    have : (t : ℚ) < ((a : ℚ) + 1) * b1 := by
      have := Nat.lt_div_mul_add (a := t) h1
      have h : (t : ℚ) < (a : ℚ) * b1 + b1 := by exact_mod_cast this
      nlinarith
    rw [div_le_div_iff₀ (by positivity) htq]; nlinarith
  have hT' : -(M + m) * (b1 / t : ℚ) ≤ ∑ j ∈ Ioc a c, (f j - μ) / j := by
    have : -(M + m) * (b1 / t : ℚ) ≤ -(M + m) / (a + 1) := by
      rw [neg_mul, neg_div]
      have : (M + m) / (a + 1) ≤ (M + m) * (b1 / t) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left haa hMm
      linarith
    exact this.trans hT
  have hT'' : ((-(M + m) * (b1 / t : ℚ) : ℚ) : ℝ) ≤ ((∑ j ∈ Ioc a c, (f j - μ) / j : ℚ) : ℝ) := by
    exact_mod_cast hT'
  rw [hsplit]
  push_cast at hT'' ⊢
  have hμr : (0 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hbt : ((b1 : ℝ)) / t = ((b1 : ℝ) / t) := rfl
  have := mul_le_mul_of_nonneg_left (show Real.log b1 - Real.log b0 - (b1 : ℝ) / t ≤ ∑ j ∈ Ioc a c, (1 : ℝ) / j by
    have := hH; linarith) hμr
  have e : ((μ : ℝ) + M + m) * b1 / t = μ * ((b1 : ℝ) / t) + (M + m) * ((b1 : ℝ) / t) := by ring
  nlinarith [this, hT'', e]

/-- the row-1-style sum `F_d(t) = ∑_{j ≤ t/q} W(gcd(j d, P), ⌊t/j⌋) / (den * j)` (numerator table `W`). -/
def Fq (W : ℕ → ℕ → ℕ) (q P den d t : ℕ) : ℚ :=
  ∑ j ∈ range (t / q), (W (Nat.gcd ((j + 1) * d) P) (t / (j + 1)) : ℚ) / ((den : ℚ) * ((j + 1 : ℕ) : ℚ))

/-- mean over `j mod P` of `W(gcd(j d, P), b) / den`. -/
def mu (W : ℕ → ℕ → ℕ) (P p den d b : ℕ) : ℚ :=
  (∑ j ∈ range p, (W (Nat.gcd ((j + 1) * d) P) b : ℚ)) / ((p : ℚ) * den)

theorem mu_nonneg (W : ℕ → ℕ → ℕ) (P p den d b : ℕ) : 0 ≤ mu W P p den d b := by
  unfold mu; positivity

theorem periodic_sum (g : ℕ → ℚ) (P : ℕ) (hper : ∀ j, g (j + P) = g j)
    (h0 : ∑ j ∈ range P, g j = 0) : ∀ x, ∑ j ∈ range (x + P), g j = ∑ j ∈ range x, g j := by
  intro x
  induction x with
  | zero => simpa using h0
  | succ x ih =>
    rw [show x + 1 + P = (x + P) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih, hper]

theorem periodic_bound (g : ℕ → ℚ) (P : ℕ) (hP : 0 < P) (hper : ∀ j, g (j + P) = g j)
    (h0 : ∑ j ∈ range P, g j = 0) (lo hi : ℚ)
    (hb : ∀ x, x < P → lo ≤ ∑ j ∈ range x, g j ∧ ∑ j ∈ range x, g j ≤ hi) :
    ∀ x, lo ≤ ∑ j ∈ range x, g j ∧ ∑ j ∈ range x, g j ≤ hi := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x < P
    · exact hb x hx
    · have := ih (x - P) (by omega)
      rwa [← periodic_sum g P hper h0 (x - P), show x - P + P = x by omega] at this

/-- sum over `Ioc 0 N` is the sum over `range N` shifted. -/
theorem sum_Ioc_zero (u : ℕ → ℚ) (N : ℕ) : ∑ j ∈ Ioc 0 N, u j = ∑ j ∈ range N, u (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Finset.sum_range_succ, ih]

/-- cutting `Ioc 0 (c 0)` at the antitone points `c 1, ..., c K`. -/
theorem cut_sum (u : ℕ → ℚ) (c : ℕ → ℕ) (K : ℕ) (hc : ∀ i, i < K → c (i + 1) ≤ c i) :
    ∑ j ∈ Ioc 0 (c 0), u j = ∑ j ∈ Ioc 0 (c K), u j + ∑ i ∈ range K, ∑ j ∈ Ioc (c (i + 1)) (c i), u j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [ih (fun i hi => hc i (by omega)), Finset.sum_range_succ]
    have h := Finset.sum_Ioc_consecutive u (Nat.zero_le (c (K + 1))) (hc K (by omega))
    rw [← h]; ring

theorem tail_lower (W : ℕ → ℕ → ℕ) (q P p den d : ℕ) (hq : 0 < q) (hP : 0 < P) (hp0 : 0 < p) (hp : P ∣ p * d) (hden : 0 < den)
    (K : ℕ) (b : ℕ → ℕ) (hb0 : b 0 = q) (hbm : ∀ i, i < K → 0 < b i ∧ b i < b (i + 1))
    (hhi : ∀ j s, b K ≤ s → W (Nat.gcd (j * d) P) s = 0)
    (hconst : ∀ i, i < K → ∀ j s, b i ≤ s → s < b (i + 1) →
      W (Nat.gcd (j * d) P) s = W (Nat.gcd (j * d) P) (b i))
    (m M : ℕ → ℚ)
    (hS : ∀ i, i < K → ∀ x, x < p →
      -m i ≤ ∑ j ∈ range x, ((W (Nat.gcd ((j + 1) * d) P) (b i) : ℚ) / den - mu W P p den d (b i)) ∧
      ∑ j ∈ range x, ((W (Nat.gcd ((j + 1) * d) P) (b i) : ℚ) / den - mu W P p den d (b i)) ≤ M i)
    (t : ℕ) (ht : 0 < t) :
    ∑ i ∈ range K, (mu W P p den d (b i) : ℝ) * (Real.log (b (i + 1)) - Real.log (b i))
      - (((∑ i ∈ range K, (mu W P p den d (b i) + M i + m i) * b (i + 1) : ℚ) : ℝ)) / t
      ≤ ((Fq W q P den d t : ℚ) : ℝ) := by
  -- the decomposition into groups
  set c : ℕ → ℕ := fun i => t / b i with hcdef
  have hbpos : ∀ i, i ≤ K → 0 < b i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; omega
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have := hbm k (by omega); omega
  have hcm : ∀ i, i < K → c (i + 1) ≤ c i := fun i hi =>
    Nat.div_le_div_left (hbm i hi).2.le (hbm i hi).1
  set u : ℕ → ℚ := fun j => (W (Nat.gcd (j * d) P) (t / j) : ℚ) / ((den : ℚ) * (j : ℚ)) with hu
  have hF : Fq W q P den d t = ∑ j ∈ Ioc 0 (c 0), u j := by
    rw [sum_Ioc_zero]
    simp only [Fq, hcdef, hb0]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hu]
  have hcut := cut_sum u c K hcm
  have hzero : ∑ j ∈ Ioc 0 (c K), u j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have : b K ≤ t / j := by
      have h2 : j * b K ≤ t := (Nat.le_div_iff_mul_le (hbpos K le_rfl)).1 hj.2
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith [mul_comm j (b K)]
    simp only [hu]; rw [hhi j _ this]; simp
  -- each group
  have hgrp : ∀ i, i < K →
      (mu W P p den d (b i) : ℝ) * (Real.log (b (i + 1)) - Real.log (b i))
        - (((mu W P p den d (b i) + M i + m i) * b (i + 1) / t : ℚ) : ℝ)
        ≤ ((∑ j ∈ Ioc (c (i + 1)) (c i), u j : ℚ) : ℝ) := by
    intro i hi
    have hb := hbm i hi
    set f : ℕ → ℚ := fun j => (W (Nat.gcd (j * d) P) (b i) : ℚ) / den with hf
    have hper : ∀ j, (f (j + 1 + p) - mu W P p den d (b i)) = (f (j + 1) - mu W P p den d (b i)) := by
      intro j
      simp only [hf]
      congr 3
      obtain ⟨c, hc⟩ := hp
      rw [show (j + 1 + p) * d = (j + 1) * d + c * P by rw [add_mul, hc]; ring, Nat.gcd_add_mul_right_left]
    set μ := mu W P p den d (b i) with hμdef
    have hg0 : ∑ j ∈ range p, (f (j + 1) - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hPq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
      have hdq : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
      simp only [hf, hμdef, mu]
      rw [← Finset.sum_div]
      field_simp
      ring
    have hper' : ∀ j, (fun j => f (j + 1) - μ) (j + p) = (fun j => f (j + 1) - μ) j := by
      intro j
      simp only []
      rw [show j + p + 1 = j + 1 + p by ring]
      exact hper j
    have hbd := periodic_bound (fun j => f (j + 1) - μ) p hp0 hper' hg0 (-m i) (M i) (by
      intro x hx
      have := hS i hi x hx
      simpa [hf, hμdef] using this)
    have hbl := block f μ (m i) (M i) (mu_nonneg W P p den d _)
      (fun x => by have := (hbd x).1; simpa using this)
      (fun x => (hbd x).2) t (b i) (b (i + 1)) hb.1 hb.2.le ht
    have hsame : ∑ j ∈ Ioc (c (i + 1)) (c i), u j = ∑ j ∈ Ioc (t / b (i + 1)) (t / b i), f j / j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_Ioc] at hj
      have hjpos : 0 < j := by omega
      have h1 : b i ≤ t / j := by
        have h2 : j * b i ≤ t := (Nat.le_div_iff_mul_le hb.1).1 hj.2
        rw [Nat.le_div_iff_mul_le hjpos]; linarith [mul_comm j (b i)]
      have h2 : t / j < b (i + 1) := by
        have h3 : t < j * b (i + 1) := (Nat.div_lt_iff_lt_mul (by omega)).1 hj.1
        rw [Nat.div_lt_iff_lt_mul hjpos]; linarith [mul_comm j (b (i + 1))]
      simp only [hu, hf]
      rw [hconst i hi j _ h1 h2]
      have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hjpos.ne'
      have hdq : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
      field_simp
    rw [hsame]
    have := hbl
    simpa [hμdef] using this
  have hF' : ((Fq W q P den d t : ℚ) : ℝ) = ∑ i ∈ range K, ((∑ j ∈ Ioc (c (i + 1)) (c i), u j : ℚ) : ℝ) := by
    rw [hF, hcut, hzero, zero_add]; push_cast; rfl
  rw [hF']
  have hE : (((∑ i ∈ range K, (mu W P p den d (b i) + M i + m i) * b (i + 1) : ℚ) : ℝ)) / t =
      ∑ i ∈ range K, (((mu W P p den d (b i) + M i + m i) * b (i + 1) / t : ℚ) : ℝ) := by
    push_cast; rw [Finset.sum_div]
  rw [hE, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i hi => hgrp i (Finset.mem_range.1 hi))

noncomputable def sR (f : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec 0 (fun k ih => ih + f k) n

noncomputable def sQ (f : ℕ → ℚ) (n : ℕ) : ℚ := Nat.rec 0 (fun k ih => ih + f k) n

theorem sR_eq (f : ℕ → ℤ) (n : ℕ) : sR f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sR]
  | succ n ih =>
    have : sR f (n + 1) = sR f n + f n := rfl
    rw [this, ih, Finset.sum_range_succ]

theorem sQ_eq (f : ℕ → ℚ) (n : ℕ) : sQ f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [sQ]
  | succ n ih =>
    have : sQ f (n + 1) = sQ f n + f n := rfl
    rw [this, ih, Finset.sum_range_succ]

/-- running sums of `term` with the bound check `lo ≤ S x ≤ hi` for all `x ≤ n`. -/
noncomputable def runChk (term : ℕ → ℤ) (lo hi : ℤ) (n : ℕ) : ℤ × Bool :=
  Nat.rec (0, decide (lo ≤ 0 ∧ 0 ≤ hi))
    (fun k r => (r.1 + term k, r.2 && decide (lo ≤ r.1 + term k ∧ r.1 + term k ≤ hi))) n

theorem runChk_spec (term : ℕ → ℤ) (lo hi : ℤ) : ∀ n,
    (runChk term lo hi n).1 = ∑ j ∈ range n, term j ∧
    ((runChk term lo hi n).2 = true → ∀ x, x ≤ n → lo ≤ ∑ j ∈ range x, term j ∧ ∑ j ∈ range x, term j ≤ hi) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [runChk], ?_⟩
    intro h x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [runChk, Bool.decide_iff] at h
    simpa using h
  | succ n ih =>
    have hrec : runChk term lo hi (n + 1) = ((runChk term lo hi n).1 + term n,
        (runChk term lo hi n).2 && decide (lo ≤ (runChk term lo hi n).1 + term n ∧
          (runChk term lo hi n).1 + term n ≤ hi)) := rfl
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by rw [hrec, Finset.sum_range_succ]; simp only [ih1], ?_⟩
    intro h x hx
    rw [hrec] at h
    simp only [Bool.and_eq_true, Bool.decide_iff] at h
    by_cases hxn : x = n + 1
    · subst hxn
      rw [Finset.sum_range_succ, ← ih1]
      exact h.2
    · exact ih2 h.1 x (by omega)

noncomputable def totZ (W : ℕ → ℕ → ℕ) (P p d b : ℕ) : ℤ := sR (fun k => (W (Nat.gcd ((k + 1) * d) P) b : ℤ)) p

noncomputable def devTerm (W : ℕ → ℕ → ℕ) (P p d b : ℕ) (k : ℕ) : ℤ :=
  (p : ℤ) * (W (Nat.gcd ((k + 1) * d) P) b : ℤ) - totZ W P p d b

theorem mu_eq (W : ℕ → ℕ → ℕ) (P p den d b : ℕ) :
    mu W P p den d b = (totZ W P p d b : ℚ) / ((p : ℚ) * den) := by
  unfold mu totZ
  rw [sR_eq]; push_cast; rfl

theorem dev_sum (W : ℕ → ℕ → ℕ) (P p den d b : ℕ) (hP : 0 < p) (hden : 0 < den) (x : ℕ) :
    ∑ j ∈ range x, ((W (Nat.gcd ((j + 1) * d) P) b : ℚ) / den - mu W P p den d b) =
      ((∑ j ∈ range x, devTerm W P p d b j : ℤ) : ℚ) / ((p : ℚ) * den) := by
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hPq : (p : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hdq : (den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  rw [mu_eq]
  unfold devTerm
  push_cast
  field_simp

/-- number `∑_{k<n} Lam (b0 + k)`. -/
noncomputable def lamS (b0 n : ℕ) : ℚ := Nat.rec 0 (fun k ih => ih + Lam (b0 + k)) n

theorem lamS_eq (b0 n : ℕ) : lamS b0 n = ∑ s ∈ Ico b0 (b0 + n), Lam s := by
  induction n with
  | zero => simp [lamS]
  | succ n ih =>
    have : lamS b0 (n + 1) = lamS b0 n + Lam (b0 + n) := rfl
    rw [this, ih, show b0 + (n + 1) = (b0 + n) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]

/-- the limit value (rational lower bound) of the data. -/
noncomputable def LqF (W : ℕ → ℕ → ℕ) (P p den d K : ℕ) (bl : List ℕ) : ℚ :=
  sQ (fun i => mu W P p den d (bl.getD i 0) * lamS (bl.getD i 0) (bl.getD (i + 1) 0 - bl.getD i 0)) K

/-- the error constant `E_d`. -/
noncomputable def EqF (W : ℕ → ℕ → ℕ) (P p den d K : ℕ) (bl : List ℕ) (mI MI : List ℤ) : ℚ :=
  sQ (fun i => (mu W P p den d (bl.getD i 0) + (MI.getD i 0 : ℚ) / ((p : ℚ) * den)
    + (mI.getD i 0 : ℚ) / ((p : ℚ) * den)) * (bl.getD (i + 1) 0 : ℕ)) K

theorem tail_cor (W : ℕ → ℕ → ℕ) (q P p den d K : ℕ) (hq : 0 < q) (hP : 0 < P) (hp0 : 0 < p) (hp : P ∣ p * d) (hden : 0 < den)
    (bl : List ℕ) (mI MI : List ℤ)
    (h0 : bl.getD 0 0 = q) (hm : ∀ i, i < K → 0 < bl.getD i 0 ∧ bl.getD i 0 < bl.getD (i + 1) 0)
    (hhi : ∀ j s, bl.getD K 0 ≤ s → W (Nat.gcd (j * d) P) s = 0)
    (hconst : ∀ i, i < K → ∀ j s, bl.getD i 0 ≤ s → s < bl.getD (i + 1) 0 →
      W (Nat.gcd (j * d) P) s = W (Nat.gcd (j * d) P) (bl.getD i 0))
    (hchk : ∀ i, i < K →
      (runChk (devTerm W P p d (bl.getD i 0)) (-(mI.getD i 0)) (MI.getD i 0) p).2 = true)
    (t : ℕ) (ht : 0 < t) :
    LqF W P p den d K bl - EqF W P p den d K bl mI MI / t ≤ Fq W q P den d t := by
  have key := tail_lower W q P p den d hq hP hp0 hp hden K (fun i => bl.getD i 0) h0 hm hhi hconst
    (fun i => (mI.getD i 0 : ℚ) / ((p : ℚ) * den)) (fun i => (MI.getD i 0 : ℚ) / ((p : ℚ) * den))
    (by
      intro i hi x hx
      rw [dev_sum W P p den d _ hp0 hden x]
      have hs := (runChk_spec (devTerm W P p d (bl.getD i 0)) (-(mI.getD i 0)) (MI.getD i 0) p).2 (hchk i hi) x hx.le
      have hPd : (0 : ℚ) < (p : ℚ) * den := by positivity
      have h1 : (-(mI.getD i 0 : ℚ)) ≤ ((∑ j ∈ range x, devTerm W P p d (bl.getD i 0) j : ℤ) : ℚ) := by
        exact_mod_cast hs.1
      have h2 : ((∑ j ∈ range x, devTerm W P p d (bl.getD i 0) j : ℤ) : ℚ) ≤ (MI.getD i 0 : ℚ) := by
        exact_mod_cast hs.2
      constructor
      · calc -((mI.getD i 0 : ℚ) / ((p : ℚ) * den)) = (-(mI.getD i 0 : ℚ)) / ((p : ℚ) * den) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right h1 hPd.le
      · exact div_le_div_of_nonneg_right h2 hPd.le)
    t ht
  have hL : ((LqF W P p den d K bl : ℚ) : ℝ) ≤ ∑ i ∈ range K, (mu W P p den d (bl.getD i 0) : ℝ) *
      (Real.log (bl.getD (i + 1) 0 : ℕ) - Real.log (bl.getD i 0 : ℕ)) := by
    rw [LqF, sQ_eq]; push_cast
    apply Finset.sum_le_sum
    intro i hi
    have hi' := hm i (Finset.mem_range.1 hi)
    have hmu : (0 : ℝ) ≤ (mu W P p den d (bl.getD i 0) : ℝ) := by exact_mod_cast mu_nonneg W P p den d _
    apply mul_le_mul_of_nonneg_left _ hmu
    have := Lam_sum (bl.getD i 0) hi'.1 (bl.getD (i + 1) 0) hi'.2.le
    rw [lamS_eq, show bl.getD i 0 + (bl.getD (i + 1) 0 - bl.getD i 0) = bl.getD (i + 1) 0 by omega]
    exact this
  have hE : ((EqF W P p den d K bl mI MI : ℚ) : ℝ) = (((∑ i ∈ range K, (mu W P p den d (bl.getD i 0) +
      (MI.getD i 0 : ℚ) / ((p : ℚ) * den) + (mI.getD i 0 : ℚ) / ((p : ℚ) * den)) * (bl.getD (i + 1) 0 : ℕ) : ℚ)) : ℝ) := by
    rw [EqF, sQ_eq]
  have hfin : (((LqF W P p den d K bl - EqF W P p den d K bl mI MI / t : ℚ)) : ℝ) ≤ ((Fq W q P den d t : ℚ) : ℝ) := by
    push_cast
    rw [hE]
    linarith
  exact_mod_cast hfin

theorem Fn_eq_Fq (d t : ℕ) : Fn Wp d t = Fq Wp 6 420 100000 d t := by
  simp [Fn, Fq]

theorem tail_final (d K : ℕ) (bl : List ℕ) (mI MI : List ℤ) (Rn Rd N : ℕ)
    (hd : d ∣ 420) (p : ℕ) (hpd : p * d = 420) (h0 : bl.getD 0 0 = 6)
    (hm : ∀ i, i < K → 0 < bl.getD i 0 ∧ bl.getD i 0 < bl.getD (i + 1) 0)
    (hK : bl.getD K 0 = 60) (hb : ∀ i, i < K → bl.getD (i + 1) 0 ≤ 60)
    (hc : ∀ i, i < K → ∀ k, k < bl.getD (i + 1) 0 - bl.getD i 0 → ∀ g ∈ divs420, d ∣ g →
      Wp g (bl.getD i 0 + k) = Wp g (bl.getD i 0))
    (hchk : ∀ i, i < K →
      (runChk (devTerm Wp 420 p d (bl.getD i 0)) (-(mI.getD i 0)) (MI.getD i 0) p).2 = true)
    (hN : 0 < N)
    (hLE : (Rn : ℚ) / Rd + EqF Wp 420 p 100000 d K bl mI MI / N ≤ LqF Wp 420 p 100000 d K bl)
    (hE0 : 0 ≤ EqF Wp 420 p 100000 d K bl mI MI) :
    ∀ t, N ≤ t → (Rn : ℚ) / Rd ≤ Fn Wp d t := by
  intro t ht
  have htpos : 0 < t := by omega
  have hhi : ∀ j s, bl.getD K 0 ≤ s → Wp (Nat.gcd (j * d) 420) s = 0 := by
    intro j s hs
    rw [hK] at hs
    exact Wp_hi' _ (Nat.gcd_dvd_right _ _) s hs
  have hconst : ∀ i, i < K → ∀ j s, bl.getD i 0 ≤ s → s < bl.getD (i + 1) 0 →
      Wp (Nat.gcd (j * d) 420) s = Wp (Nat.gcd (j * d) 420) (bl.getD i 0) := by
    intro i hi j s h1 h2
    have := hc i hi (s - bl.getD i 0) (by omega) _ (mem_divs _ (Nat.gcd_dvd_right _ _)) (Nat.dvd_gcd (Dvd.intro_left j rfl) hd)
    rw [show bl.getD i 0 + (s - bl.getD i 0) = s by omega] at this
    exact this
  have hpP : 420 ∣ p * d := by rw [hpd]
  have hp0 : 0 < p := by rcases Nat.eq_zero_or_pos p with h | h; · subst h; simp at hpd
                         · exact h
  have key := tail_cor Wp 6 420 p 100000 d K (by norm_num) (by norm_num) hp0 hpP (by norm_num) bl mI MI h0 hm hhi
    hconst hchk t htpos
  rw [← Fn_eq_Fq] at key
  have h3 : EqF Wp 420 p 100000 d K bl mI MI / t ≤ EqF Wp 420 p 100000 d K bl mI MI / N :=
    div_le_div_of_nonneg_left hE0 (by exact_mod_cast hN) (by exact_mod_cast ht)
  linarith
