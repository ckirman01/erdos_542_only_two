import parts.R5WinFrame

/-!
# R5WinStart (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinStart`)
Source: parts/startsharp/StartSharp.lean (ThetaSharp part is in R5WinFrame).  Imports (R5): R5WinFrame.  Exports: StartSharp.start_sharp_U (= PStartU; `StartSharp.w2Free` has the text of the root w2Free of W2Close2), StartSharp.start_sharp, StartSharp.start_sharp_hstart.
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 7.98 s, 4706284 KB peak RSS, exit 0
-/


open Finset Real Chebyshev MeasureTheory
open scoped Nat

namespace StartSharp

/-- Partial summation with a lower bound valid on the whole interval:
`∑_{y<q≤z} log q / q ≥ a - b + a log (z / y)` when `a t ≤ θ t` on `[y,z]` and `θ y ≤ b y`
(adapted from `ThetaBounds.sum_log_div_ge`, which needs a gap `[y, b y / a]`). -/
theorem sum_log_div_ge' {a b y z : ℝ} (hy : 0 < y) (hyz : y ≤ z)
    (hlow : ∀ t ∈ Set.Icc y z, a * t ≤ θ t) (hup : θ y ≤ b * y) :
    a - b + a * Real.log (z / y) ≤
      ∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, Real.log q / q := by
  have hz : 0 < z := hy.trans_le hyz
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
  have inv2 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc y z) := by
    rw [Set.uIcc_of_le hyz]
    exact (continuousOn_id.pow 2).inv₀ fun t ht => pow_ne_zero 2 (hy.trans_le ht.1).ne'
  have inv1 : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc y z) := by
    rw [Set.uIcc_of_le hyz]
    exact continuousOn_id.inv₀ fun t ht => (hy.trans_le ht.1).ne'
  have gi : IntervalIntegrable g volume y z :=
    theta_mono.intervalIntegrable.mul_continuousOn inv2
  have J : a * Real.log (z / y) ≤ ∫ t in y..z, g t := by
    have i1 : IntervalIntegrable (fun t : ℝ => a * t⁻¹) volume y z :=
      inv1.intervalIntegrable.const_mul _
    have e : ∫ t in y..z, a * t⁻¹ = a * Real.log (z / y) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy hz]
    rw [← e]
    refine intervalIntegral.integral_mono_on hyz i1 gi fun t ht => ?_
    have htp : 0 < t := hy.trans_le ht.1
    have h1 := hlow t ht
    have h2 : a * t⁻¹ = (a * t) * (t ^ 2)⁻¹ := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hz1 := hlow z ⟨hyz, le_rfl⟩
  have hz2 := mul_le_mul_of_nonneg_left hz1 (inv_nonneg.2 hz.le)
  have hz3 := mul_le_mul_of_nonneg_left hup (inv_nonneg.2 hy.le)
  have ez : z⁻¹ * (a * z) = a := by field_simp
  have ey : y⁻¹ * (b * y) = b := by field_simp
  simp only [hf]
  rw [sub_neg_eq_add]
  linarith

/-- The sharp start: `k = 134/100`. -/
theorem start_sharp (n : ℕ) (hn : 2 ^ 96 ≤ n) :
    ((134 : ℝ) / 100) / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter (fun q => q.Prime), (1 : ℝ) / q := by
  have hnR : (2 : ℝ) ^ 96 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hln : 96 * Real.log 2 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) hnR
    rwa [Real.log_pow] at this
  clear hnR hn
  set y : ℝ := (n : ℝ) / 8 with hy
  set z : ℝ := (n : ℝ) / 2 with hz
  have hy0 : 0 < y := by positivity
  have hyz : y ≤ z := by rw [hy, hz]; linarith
  have hzy : z / y = 4 := by rw [hy, hz]; field_simp; norm_num
  have hLy : 93 * Real.log 2 ≤ Real.log y := by
    have : Real.log y = Real.log n - 3 * Real.log 2 := by
      rw [hy, Real.log_div hn0.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hLy60 : (60 : ℝ) ≤ Real.log y := by linarith
  have hyexp : Real.exp 60 ≤ y := (Real.le_log_iff_exp_le hy0).1 hLy60
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  -- the constants
  set a : ℝ := 1 - 1 / (2 * Real.log y) with ha
  have hy750 : (750000 : ℝ) ≤ y := by
    refine le_trans ?_ hyexp
    have h1 : (60 : ℝ) ≤ 60 := le_rfl
    have : (27182818283 / 10000000000 : ℝ) ^ 60 ≤ Real.exp 60 := by
      have := ThetaSharp.exp_lb 60 (y := 0) le_rfl
      norm_num at this ⊢; linarith
    refine le_trans ?_ this
    norm_num
  have hlow : ∀ t ∈ Set.Icc y z, a * t ≤ θ t := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have h1 := ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld (x := t) (by linarith [ht.1])
    refine le_trans ?_ h1
    have hlt : Real.log y ≤ Real.log t := Real.log_le_log hy0 ht.1
    have hLpos : 0 < Real.log y := by linarith
    have : 1 / (2 * Real.log t) ≤ 1 / (2 * Real.log y) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [ha]
    nlinarith
  have hup : θ y ≤ (1 + 471 / 20000) * y := ThetaSharp.thetaU_60 y hyexp
  have key := sum_log_div_ge' hy0 hyz hlow hup
  rw [hzy, hl4] at key
  have hLpos : 0 < Real.log y := by linarith
  have ha1 : (99224 : ℝ) / 100000 ≤ a := by
    have : 1 / (2 * Real.log y) ≤ 1 / (2 * (93 * 0.6931471803)) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [ha]
    norm_num at this ⊢
    linarith
  have hlog4 : (1386294 : ℝ) / 1000000 ≤ Real.log 4 := by
    rw [hl4]; linarith
  rw [← hl4] at key
  have hK : (134 : ℝ) / 100 ≤ a - (1 + 471 / 20000) + a * Real.log 4 := by
    nlinarith
  -- floors
  have hlq : 0 < Real.log z := Real.log_pos (by linarith)
  have hsum : ∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, Real.log q / q ≤
      Real.log z * ∑ q ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ with q.Prime, (1 : ℝ) / q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [mem_filter, mem_Ioc] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.2.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hq0 ((Nat.le_floor_iff (by linarith)).1 hq.1.2)) hq0.le
  have hzn : Real.log z ≤ Real.log n := Real.log_le_log (by linarith) (by rw [hz]; linarith)
  have hlnpos : 0 < Real.log n := by linarith
  have e1 : ⌊y⌋₊ = n / 8 := by rw [hy, Nat.floor_div_ofNat, Nat.floor_natCast]
  have e2 : ⌊z⌋₊ = n / 2 := by rw [hz, Nat.floor_div_ofNat, Nat.floor_natCast]
  rw [e1, e2] at hsum key
  rw [div_le_iff₀ hlnpos]
  have hS : 0 ≤ ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter (fun q => q.Prime), (1 : ℝ) / q :=
    sum_nonneg fun _ _ => by positivity
  nlinarith [mul_le_mul_of_nonneg_right hzn hS]

/-! ## Consequences, in the forms of `WayTwoStart.lean` (lemmas copied from there) -/

/-- The free points: `m ∈ [1,n]`, `n < 8m`, `2m ≤ n`, coprime to `P`, a multiple of no member except itself. -/
def w2Free (n P : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n < 8 * m ∧ 2 * m ≤ n ∧ Nat.Coprime m P ∧ ∀ a ∈ A, a ∣ m → a = m)

theorem w2_prime_mem_free (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A) (m : ℕ) (hm : m.Prime)
    (h8 : n < 8 * m) (h2 : 2 * m ≤ n) (hP : ¬ m ∣ P) : m ∈ w2Free n P A := by
  unfold w2Free
  rw [Finset.mem_filter, Finset.mem_Icc]
  have := hm.pos
  refine ⟨⟨by omega, by omega⟩, h8, h2, (Nat.Prime.coprime_iff_not_dvd hm).2 hP, ?_⟩
  intro a ha hd
  rcases (Nat.dvd_prime hm).1 hd with h | h
  · exact absurd (h ▸ ha) h1
  · exact h

/-- (a) The prime window gives a lower bound for `U`. -/
theorem w2_U_ge (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 64 ≤ n) (k : ℝ)
    (hwin : k / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter (fun q => q.Prime), (1 : ℝ) / q) :
    k / Real.log n ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m := by
  refine le_trans hwin (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => by positivity))
  intro q hq
  rw [Finset.mem_filter, Finset.mem_Ioc] at hq
  obtain ⟨⟨hlo, hhi⟩, hqp⟩ := hq
  have h8 : n < 8 * q := by omega
  have h2 : 2 * q ≤ n := by omega
  have h7 : 7 < q := by omega
  refine w2_prime_mem_free n P A h1 q hqp h8 h2 (fun hd => ?_)
  have := hP7 q hqp hd
  omega

/-- (b) The hypothesis `hstart` of `w2_close`. -/
theorem w2_hstart (n : ℕ) (n0 U k c I C0 : ℝ) (hn0 : 8 < n0) (hn : n0 ≤ n)
    (hU : k / Real.log n ≤ U) (hk : 0 < k) (hc : 0 < c) (hI1 : I < 1)
    (hnum : (1 + C0) * (c * (1 - I)) ≤ k * (1 - Real.log 8 / Real.log n0)) :
    1 + C0 ≤ Real.log ((n : ℝ) / 8) * U / (c * (1 - I)) := by
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  have hnR : (8 : ℝ) < n := lt_of_lt_of_le hn0 hn
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl0 : 0 < Real.log n0 := Real.log_pos (by linarith)
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hmono : Real.log n0 ≤ Real.log n := Real.log_le_log (by linarith) hn
  have h8n : Real.log 8 ≤ Real.log n := Real.log_le_log (by norm_num) hnR.le
  rw [le_div_iff₀ hcI, Real.log_div (by linarith) (by norm_num)]
  refine le_trans hnum ?_
  have h1 : k * (1 - Real.log 8 / Real.log n0) ≤ k * (1 - Real.log 8 / Real.log n) := by
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have := div_le_div_of_nonneg_left hl8.le hl0 hmono
    linarith
  have h2 : k * (1 - Real.log 8 / Real.log n) =
      (Real.log n - Real.log 8) * (k / Real.log n) := by
    field_simp
  have h3 : (Real.log n - Real.log 8) * (k / Real.log n) ≤ (Real.log n - Real.log 8) * U :=
    mul_le_mul_of_nonneg_left hU (by linarith)
  linarith

/-- `hU`-form: `k/log n ≤ U`, `k = 134/100`. -/
theorem start_sharp_U (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 2 ^ 96 ≤ n) :
    ((134 : ℝ) / 100) / Real.log n ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m :=
  w2_U_ge n P A h1 hP7 (le_trans (by norm_num) hn) _ (start_sharp n hn)

/-- `hstart` of `w2_close` with `c = .77616`, `I = .64`, `C0 = 3.64 = 91/25`, for all `n ≥ 2^96`. -/
theorem start_sharp_hstart (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 2 ^ 96 ≤ n)
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m) :
    1 + (91 / 25 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77616 / 100000) * (1 - 64 / 100)) := by
  refine w2_hstart n (2 ^ 96) U (134 / 100) _ _ _ (by norm_num)
    (by exact_mod_cast hn) (hUdef ▸ start_sharp_U n P A h1 hP7 hn) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have e : Real.log 8 / Real.log ((2 : ℝ) ^ 96) = 1 / 32 := by
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    push_cast
    field_simp
    norm_num
  rw [e]
  norm_num

end StartSharp


