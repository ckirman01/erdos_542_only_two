import parts.R5WinSteps

/-!
# R5WinLow (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinLow`)
Source: parts/w20low/W20LowHD2.lean.  Imports (R5): R5WinSteps.  Exports: w20low_hD2 (statement text = old).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 41.42 s, 5042908 KB peak RSS, exit 0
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

/-! ## The two premises as theorems of the library (from parts/LibFacts.lean, t2) -/

section Proved
open Filter
open scoped Topology

namespace LibBridge

/-- `hrho_lo`, no hypotheses. -/
theorem hrho_lo : ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t :=
  WayTwoRho.hrho_lo e2 mertens

/-- `hrho_hi`, no hypotheses. -/
theorem hrho_hi : ∀ t : ℝ, (20 : ℝ) ≤ t → Real.log 4 * w2rho t ≤ (78 / 100 : ℝ) / t :=
  WayTwoRho.hrho_hi e2 mertens

end LibBridge
end Proved

-- ===== text of parts/LibFacts.lean (t2), lines 28-272 =====
section LibFactsCopy
open Filter
open scoped Topology

namespace LibFacts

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

/-! ## The hypotheses of run 3, as theorems -/

/-- `E2Bound` of run 3 (MertensE1.lean l. 269, WayTwoMertensBridge.lean l. 260), literally the statement of
`PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le`. -/
def E2Bound : Prop :=
  ∀ {y : ℝ}, 10 ≤ y →
    |PaperLib.ArithmeticFunction.vonMangoldtErrorTwo PaperLib.ArithmeticFunction.vonMangoldtLogConst y| ≤
      3 / 10000 + (22 / 100 : ℝ) / Real.sqrt y + 1 / (8 * y ^ 3)

theorem e2Bound : E2Bound := fun {_} hy =>
  PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le hy

/-- `MertensLimit` of run 3 (MertensPowers.lean l. 332, WayTwoMertensBridge.lean l. 1152). -/
def MertensLimit : Prop :=
  Tendsto (fun x : ℝ ↦
      (∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log x)
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

theorem mertensLimit : MertensLimit := by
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

/-- hL of the second way (WayTwoPrimeWindow.lean l. 372). -/
theorem thetaL : ∀ x : ℝ, 750000 ≤ x → x * (1 - 1 / (2 * Real.log x)) ≤ Chebyshev.theta x :=
  fun _ hx => ExplicitPrimeAbundancy.theta_ge_rosser_schoenfeld hx

/-- hU of the second way (WayTwoPrimeWindow.lean l. 373). -/
theorem thetaU : ∀ x : ℝ, Real.exp (93 / 5) ≤ x → Chebyshev.theta x ≤ 10272 / 10000 * x := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have := theta_le_psi_bound hx0 (psi_step_c psiMaster hx)
  norm_num at this ⊢; linarith

end LibFacts
end LibFactsCopy

-- ===== text of parts/WayTwoWindowPrime.lean (t58), lines 45-568; its w2rho def (identical text) is the one above =====
section WindowPrimeCopy
open Finset

-- ===== definitions copied verbatim from parts/WayTwoClose.lean =====

/-- (2) upper bound for `H` on the prime layer `t ≤ z ≤ 2t`; `s = max t (z - log 4)`. -/
theorem wp_H_upper {t z A1 A2 y0 : ℝ} (ht : 0 < t) (htz : t ≤ z) (hz2 : z ≤ 2 * t)
    (hy0 : y0 ≤ Real.exp t)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    H (Real.exp t) (Real.exp z) ≤
      (A2 * (z - max t (z - Real.log 4)) + (A2 - A1)) / max t (z - Real.log 4) := by
  have hs0 : 0 < max t (z - Real.log 4) := lt_of_lt_of_le ht (le_max_left _ _)
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsz : max t (z - Real.log 4) ≤ z := max_le htz (by linarith)
  have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2 * u := by
    intro u hu _
    exact hth u (hy0.trans ((Real.exp_le_exp.2 (le_max_left _ _)).trans hu))
  rw [wp_H_prime_only (T := Real.exp t) (Real.one_le_exp ht.le) (Real.exp_pos z).le
    (wp_exp_sq hz2)]
  refine WayTwoPrimeWindow.wp_Hprimes_sub hs0 hsz hθ _ ?_
  intro m hm
  simp only [Finset.mem_filter] at hm
  obtain ⟨hmI, hp, h4, hT⟩ := hm
  exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 (Finset.mem_Icc.1 hmI).2, hT⟩

/-- (2) lower bound. -/
theorem wp_H_lower {t z A1 A2 y0 : ℝ} (ht : 0 < t) (htz : t ≤ z) (hz2 : z ≤ 2 * t)
    (hy0 : y0 ≤ Real.exp t)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    (A1 * (z - max t (z - Real.log 4)) - (A2 - A1)) / z ≤ H (Real.exp t) (Real.exp z) := by
  have hs0 : 0 < max t (z - Real.log 4) := lt_of_lt_of_le ht (le_max_left _ _)
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsz : max t (z - Real.log 4) ≤ z := max_le htz (by linarith)
  have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
      A1 * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2 * u := by
    intro u hu _
    exact hth u (hy0.trans ((Real.exp_le_exp.2 (le_max_left _ _)).trans hu))
  rw [wp_H_prime_only (T := Real.exp t) (Real.one_le_exp ht.le) (Real.exp_pos z).le
    (wp_exp_sq hz2)]
  refine WayTwoPrimeWindow.wp_Hprimes_sup hs0 hsz hθ _ ?_
  intro p hp h4 hle hT
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp.two_le, (Nat.le_floor_iff (Real.exp_pos z).le).2 hle⟩, hp, h4, hT⟩

/-- (3a) the upper window on `hD`: `D(r t, t)` for `1 ≤ r ≤ 2`, `b = log 4 < t`; exact form. -/
theorem wp_window_upper_exact {t r A1 A2 y0 c : ℝ} (ht : Real.log 4 < t) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (hy0 : y0 ≤ Real.exp t) (hA2 : 0 ≤ A2) (hc : 0 < c)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ t * (A2 * Real.log 4 + (A2 - A1)) / (c * (r * t - Real.log 4)) - 1 := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hrt : t ≤ r * t := by nlinarith
  have hd : 0 < r * t - Real.log 4 := by nlinarith
  have hH := wp_H_upper (A1 := A1) (A2 := A2) (y0 := y0) ht0 hrt (by nlinarith) hy0 hth
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg hth
  set s := max t (r * t - Real.log 4) with hs
  have hsd : r * t - Real.log 4 ≤ s := le_max_right _ _
  have hzs : r * t - s ≤ Real.log 4 := by linarith
  have hzs0 : 0 ≤ r * t - s := by linarith [(max_le hrt (by linarith) : s ≤ r * t)]
  have hs0 : 0 < s := lt_of_lt_of_le hd hsd
  have hnum0 : 0 ≤ A2 * (r * t - s) + (A2 - A1) := by positivity
  have hnum : A2 * (r * t - s) + (A2 - A1) ≤ A2 * Real.log 4 + (A2 - A1) := by
    nlinarith
  have h1 : H (Real.exp t) (Real.exp (r * t)) ≤
      (A2 * Real.log 4 + (A2 - A1)) / (r * t - Real.log 4) := by
    refine hH.trans ?_
    calc (A2 * (r * t - s) + (A2 - A1)) / s
        ≤ (A2 * Real.log 4 + (A2 - A1)) / s := div_le_div_of_nonneg_right hnum hs0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hd hsd
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp (r * t)) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp (r * t)) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho_lo
  have h3 : H (Real.exp t) (Real.exp (r * t)) / (c / t) =
      t * H (Real.exp t) (Real.exp (r * t)) / c := by field_simp
  have h4 : t * H (Real.exp t) (Real.exp (r * t)) / c ≤
      t * ((A2 * Real.log 4 + (A2 - A1)) / (r * t - Real.log 4)) / c := by
    apply div_le_div_of_nonneg_right _ hc.le
    exact mul_le_mul_of_nonneg_left h1 ht0.le
  have h5 : t * ((A2 * Real.log 4 + (A2 - A1)) / (r * t - Real.log 4)) / c =
      t * (A2 * Real.log 4 + (A2 - A1)) / (c * (r * t - Real.log 4)) := by
    field_simp
  unfold w2D
  linarith

/-- (3a') the same, as `main/r - 1 + error`, main `= A2 log 4 / (c r)`, error exactly
`(r t δ + A2 b^2) / (c r (r t - b))`, `δ = A2 - A1`, `b = log 4`. -/
theorem wp_window_upper {t r A1 A2 y0 c : ℝ} (ht : Real.log 4 < t) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (hy0 : y0 ≤ Real.exp t) (hA2 : 0 ≤ A2) (hc : 0 < c)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ A2 * Real.log 4 / (c * r) - 1 +
      (r * t * (A2 - A1) + A2 * Real.log 4 ^ 2) / (c * r * (r * t - Real.log 4)) := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hd : 0 < r * t - Real.log 4 := by nlinarith
  have := wp_window_upper_exact ht hr1 hr2 hy0 hA2 hc hth hrho_lo
  have e : t * (A2 * Real.log 4 + (A2 - A1)) / (c * (r * t - Real.log 4)) =
      A2 * Real.log 4 / (c * r) +
      (r * t * (A2 - A1) + A2 * Real.log 4 ^ 2) / (c * r * (r * t - Real.log 4)) := by
    have hd' : r * t - Real.log 4 ≠ 0 := hd.ne'
    have hd'' : t * r - Real.log 4 ≠ 0 := by rw [mul_comm]; exact hd'
    field_simp
    ring
  linarith

/-- (3a'') simplified error for `2 log 4 ≤ t`:
`D(r t, t) ≤ A2 log 4/(c r) - 1 + 2 (A2-A1)/(c r) + 2 A2 (log 4)^2/(c r^2 t)`. -/
theorem wp_window_upper_simple {t r A1 A2 y0 c : ℝ} (ht : 2 * Real.log 4 ≤ t) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (hy0 : y0 ≤ Real.exp t) (hA2 : 0 ≤ A2) (hc : 0 < c)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hrho_lo : c / t ≤ Real.log 4 * w2rho t) :
    w2D (r * t) t ≤ A2 * Real.log 4 / (c * r) - 1 + 2 * (A2 - A1) / (c * r) +
      2 * A2 * Real.log 4 ^ 2 / (c * r ^ 2 * t) := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hd : 0 < r * t - Real.log 4 := by nlinarith
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg hth
  have h := wp_window_upper (by linarith) hr1 hr2 hy0 hA2 hc hth hrho_lo
  have hN : 0 ≤ r * t * (A2 - A1) + A2 * Real.log 4 ^ 2 := by positivity
  have hrt2 : r * t / 2 ≤ r * t - Real.log 4 := by nlinarith
  have hE : (r * t * (A2 - A1) + A2 * Real.log 4 ^ 2) / (c * r * (r * t - Real.log 4)) ≤
      (r * t * (A2 - A1) + A2 * Real.log 4 ^ 2) / (c * r * (r * t / 2)) := by
    apply div_le_div_of_nonneg_left hN (by positivity)
    exact mul_le_mul_of_nonneg_left hrt2 (by positivity)
  have hE2 : (r * t * (A2 - A1) + A2 * Real.log 4 ^ 2) / (c * r * (r * t / 2)) =
      2 * (A2 - A1) / (c * r) + 2 * A2 * Real.log 4 ^ 2 / (c * r ^ 2 * t) := by
    field_simp
  linarith

/-- (3b) the lower window on `hD2`: `D(r t + log 4, t)` for `1 ≤ r`, `r t + log 4 ≤ 2 t`;
exact form with `L = A1 log 4 - (A2 - A1)` (any sign): `D ≥ t L / (c' (r t + b)) - 1`. -/
theorem wp_window_lower_exact {t r A1 A2 y0 c' : ℝ} (ht : 0 < t) (hr1 : 1 ≤ r)
    (hr2 : r * t + Real.log 4 ≤ 2 * t) (hy0 : y0 ≤ Real.exp t) (hc : 0 < c')
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hrho_hi : Real.log 4 * w2rho t ≤ c' / t) :
    t * (A1 * Real.log 4 - (A2 - A1)) / (c' * (r * t + Real.log 4)) - 1 ≤
      w2D (r * t + Real.log 4) t := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hrt : t ≤ r * t := by nlinarith
  have hz0 : 0 < r * t + Real.log 4 := by linarith
  have hH := wp_H_lower (A1 := A1) (A2 := A2) (y0 := y0) ht (by linarith) hr2 hy0 hth
  have hmax : max t (r * t + Real.log 4 - Real.log 4) = r * t := by
    rw [add_sub_cancel_right]; exact max_eq_right hrt
  rw [hmax] at hH
  rw [show r * t + Real.log 4 - r * t = Real.log 4 by ring] at hH
  have hbr : 0 < Real.log 4 * w2rho t := mul_pos hb (w2rho_pos t)
  have h2 : H (Real.exp t) (Real.exp (r * t + Real.log 4)) / (c' / t) ≤
      H (Real.exp t) (Real.exp (r * t + Real.log 4)) / (Real.log 4 * w2rho t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hbr hrho_hi
  have h3 : H (Real.exp t) (Real.exp (r * t + Real.log 4)) / (c' / t) =
      t * H (Real.exp t) (Real.exp (r * t + Real.log 4)) / c' := by field_simp
  have h4 : t * ((A1 * Real.log 4 - (A2 - A1)) / (r * t + Real.log 4)) / c' ≤
      t * H (Real.exp t) (Real.exp (r * t + Real.log 4)) / c' := by
    apply div_le_div_of_nonneg_right _ hc.le
    exact mul_le_mul_of_nonneg_left hH ht.le
  have h5 : t * ((A1 * Real.log 4 - (A2 - A1)) / (r * t + Real.log 4)) / c' =
      t * (A1 * Real.log 4 - (A2 - A1)) / (c' * (r * t + Real.log 4)) := by
    field_simp
  unfold w2D
  linarith

/-- (3b') `main/r - 1 - error`, main `= L/(c' r)`, `L = A1 log 4 - (A2 - A1)`; for `0 ≤ L`:
`D(r t + b, t) ≥ L/(c' r) - 1 - L b/(c' r^2 t)`. -/
theorem wp_window_lower {t r A1 A2 y0 c' : ℝ} (ht : 0 < t) (hr1 : 1 ≤ r)
    (hr2 : r * t + Real.log 4 ≤ 2 * t) (hy0 : y0 ≤ Real.exp t) (hc : 0 < c')
    (hL : 0 ≤ A1 * Real.log 4 - (A2 - A1))
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hrho_hi : Real.log 4 * w2rho t ≤ c' / t) :
    (A1 * Real.log 4 - (A2 - A1)) / (c' * r) - 1 -
        (A1 * Real.log 4 - (A2 - A1)) * Real.log 4 / (c' * r ^ 2 * t) ≤
      w2D (r * t + Real.log 4) t := by
  have hb : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hr0 : 0 < r := by linarith
  have h := wp_window_lower_exact (A1 := A1) (A2 := A2) ht hr1 hr2 hy0 hc hth hrho_hi
  set L := A1 * Real.log 4 - (A2 - A1) with hLdef
  have e : t * L / (c' * (r * t + Real.log 4)) =
      L / (c' * r) - L * Real.log 4 / (c' * r * (r * t + Real.log 4)) := by
    field_simp
    ring
  have hle : L * Real.log 4 / (c' * r * (r * t + Real.log 4)) ≤
      L * Real.log 4 / (c' * r ^ 2 * t) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : c' * r ^ 2 * t = c' * r * (r * t) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  linarith
end WindowPrimeCopy

/-! ## The join (new, t10) -/

section WindowJoin
open Real

theorem wj_log4_bounds : (1386 / 1000 : ℝ) < Real.log 4 ∧ Real.log 4 < 1387 / 1000 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  rw [h]; constructor <;> linarith

theorem wj_exp20 : (750000 : ℝ) ≤ Real.exp 20 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have : Real.exp 20 = Real.exp 1 ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1.le 20
  norm_num at this ⊢; linarith

/-- the theta hypothesis `hth` of `wp_window_*`, discharged by `LibFacts.thetaL` / `LibFacts.thetaU`:
`A1 = 39/40`, `A2 = 10272/10000`, `y0 = exp 20`. -/
theorem wj_hth : ∀ y : ℝ, Real.exp 20 ≤ y →
    (39 / 40 : ℝ) * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ (10272 / 10000 : ℝ) * y := by
  intro y hy
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have h750 : (750000 : ℝ) ≤ y := wj_exp20.trans hy
  constructor
  · refine le_trans ?_ (LibFacts.thetaL y h750)
    have hl : (20 : ℝ) ≤ Real.log y := by
      rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hy
    have : 1 / (2 * Real.log y) ≤ 1 / 40 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    nlinarith
  · exact LibFacts.thetaU y (le_trans (Real.exp_le_exp.2 (by norm_num)) hy)

/-- UPPER WINDOW, no premise on `rho`, `theta`: `t ≥ 20`, `1 ≤ r ≤ 2`;
`A1 = 39/40, A2 = 10272/10000, c = 77616/100000`. Conclusion of `wp_window_upper`. -/
theorem wj_window_upper {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    w2D (r * t) t ≤ (10272 / 10000 : ℝ) * Real.log 4 / ((77616 / 100000 : ℝ) * r) - 1 +
      (r * t * ((10272 / 10000 : ℝ) - 39 / 40) + (10272 / 10000 : ℝ) * Real.log 4 ^ 2) /
        ((77616 / 100000 : ℝ) * r * (r * t - Real.log 4)) := by
  have hb := wj_log4_bounds
  exact wp_window_upper (A1 := 39 / 40) (A2 := 10272 / 10000) (y0 := Real.exp 20)
    (c := 77616 / 100000) (by linarith [hb.2]) hr1 hr2 (Real.exp_le_exp.2 ht) (by norm_num)
    (by norm_num) wj_hth (LibBridge.hrho_lo t ht)

/-- UPPER WINDOW, simplified error. Conclusion of `wp_window_upper_simple`. -/
theorem wj_window_upper_simple {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    w2D (r * t) t ≤ (10272 / 10000 : ℝ) * Real.log 4 / ((77616 / 100000 : ℝ) * r) - 1 +
      2 * ((10272 / 10000 : ℝ) - 39 / 40) / ((77616 / 100000 : ℝ) * r) +
      2 * (10272 / 10000 : ℝ) * Real.log 4 ^ 2 / ((77616 / 100000 : ℝ) * r ^ 2 * t) := by
  have hb := wj_log4_bounds
  exact wp_window_upper_simple (A1 := 39 / 40) (A2 := 10272 / 10000) (y0 := Real.exp 20)
    (c := 77616 / 100000) (by linarith [hb.2]) hr1 hr2 (Real.exp_le_exp.2 ht) (by norm_num)
    (by norm_num) wj_hth (LibBridge.hrho_lo t ht)

/-- LOWER WINDOW, no premise on `rho`, `theta`, `L`: `t ≥ 20`, `1 ≤ r`, `r t + log 4 ≤ 2 t`;
`A1 = 39/40, A2 = 10272/10000, c' = 78/100`, `L = A1 log 4 - (A2 - A1)`. Conclusion of `wp_window_lower`. -/
theorem wj_window_lower {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r)
    (hr2 : r * t + Real.log 4 ≤ 2 * t) :
    ((39 / 40 : ℝ) * Real.log 4 - ((10272 / 10000 : ℝ) - 39 / 40)) / ((78 / 100 : ℝ) * r) - 1 -
        ((39 / 40 : ℝ) * Real.log 4 - ((10272 / 10000 : ℝ) - 39 / 40)) * Real.log 4 /
          ((78 / 100 : ℝ) * r ^ 2 * t) ≤
      w2D (r * t + Real.log 4) t := by
  have hb := wj_log4_bounds
  exact wp_window_lower (A1 := 39 / 40) (A2 := 10272 / 10000) (y0 := Real.exp 20)
    (c' := 78 / 100) (by linarith) hr1 hr2 (Real.exp_le_exp.2 ht) (by norm_num)
    (by nlinarith [hb.1]) wj_hth (LibBridge.hrho_hi t ht)

end WindowJoin
open Finset
-- ===== from parts/t96/WindowLow2Full.lean (t96): Buchstab decomposition =====
-- ===== from t96: Abel summation with smooth weights, wl_prime_log =====

namespace WayTwoPrimeWindow
open Chebyshev

/-- NEW (t96): the prime window in LOG form.  For `0 < a ≤ m` and theta bounds on `[exp a, exp m]`:
`A1 log(m/a) - (A2 - A1)/a ≤ ∑_{exp a < p ≤ exp m} 1/p`  (Abel summation with weight `1/(u log u)`). -/
theorem wl_prime_log {a m A1 A2 : ℝ} (ha : 0 < a) (ham : a ≤ m)
    (hθ : ∀ u : ℝ, Real.exp a ≤ u → u ≤ Real.exp m → A1 * u ≤ θ u ∧ θ u ≤ A2 * u) :
    A1 * Real.log (m / a) - (A2 - A1) / a ≤ ∑ p ∈ pw (Real.exp a) (Real.exp m), (1 : ℝ) / p := by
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
  let F : ℝ → ℝ := fun v => 1 / (v * Real.log v)
  let F' : ℝ → ℝ := fun u => -(Real.log u + 1) / (u * Real.log u) ^ 2
  let G : ℝ → ℝ := fun v => Real.log (Real.log v)
  have hF : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), HasDerivAt F (F' u) u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have hl : 0 < Real.log u := by linarith
    have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log h0.ne'
    have hg : HasDerivAt (fun v : ℝ => v * Real.log v) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id' u).mul hlog
    have hne : u * Real.log u ≠ 0 := by positivity
    refine ((hasDerivAt_const u (1 : ℝ)).div hg hne).congr_deriv ?_
    simp only [F']
    field_simp
    ring
  have hG : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), HasDerivAt G (F u) u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have hl : 0 < Real.log u := by linarith
    have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log h0.ne'
    refine (hlog.log hl.ne').congr_deriv ?_
    simp only [F]
    field_simp
  have hF'c : ContinuousOn F' (Set.Icc (Real.exp a) (Real.exp m)) := by
    have hlog : ContinuousOn Real.log (Set.Icc (Real.exp a) (Real.exp m)) :=
      Real.continuousOn_log.mono (fun u hu => (ne_of_gt (hmem u hu).1))
    have hid : ContinuousOn (fun u : ℝ => u) (Set.Icc (Real.exp a) (Real.exp m)) := continuousOn_id
    apply ContinuousOn.div
    · exact (hlog.add continuousOn_const).neg
    · exact (hid.mul hlog).pow 2
    · intro u hu
      obtain ⟨h0, h1, h2⟩ := hmem u hu
      have hl : 0 < Real.log u := by linarith
      exact pow_ne_zero 2 (mul_pos h0 hl).ne'
  have hF0 : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), 0 ≤ F u := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have : 0 < Real.log u := by linarith
    simp only [F]
    positivity
  have hF'0 : ∀ u ∈ Set.Icc (Real.exp a) (Real.exp m), F' u ≤ 0 := by
    intro u hu
    obtain ⟨h0, h1, h2⟩ := hmem u hu
    have : 0 < Real.log u := by linarith
    simp only [F']
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith
  obtain ⟨_, hlo⟩ := wh_sum_bounds (A1 := A1) (A2 := A2) F F' G hx hxy hF hF'c hG hF0 hF'0 hθ
  have hsum : ∑ p ∈ pw (Real.exp a) (Real.exp m), (1 : ℝ) / p =
      ∑ p ∈ pw (Real.exp a) (Real.exp m), Real.log p * F p := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_pw hx.le hp
    have hp1 : 1 < (p : ℝ) := lt_of_le_of_lt (Real.one_le_exp ha.le) h1
    have hp0 : 0 < (p : ℝ) := by linarith
    have hl : 0 < Real.log p := Real.log_pos hp1
    simp only [F]
    field_simp
  have hxF : Real.exp a * F (Real.exp a) = 1 / a := by
    simp only [F, Real.log_exp]
    have : (Real.exp a) ≠ 0 := hx.ne'
    field_simp
  have hGG : G (Real.exp m) - G (Real.exp a) = Real.log (m / a) := by
    simp only [G, Real.log_exp]
    have h1 : 0 < m := by linarith
    rw [Real.log_div h1.ne' ha.ne']
  rw [hxF, hGG] at hlo
  rw [hsum]
  have : (A2 - A1) / a = (A2 - A1) * (1 / a) := by ring
  linarith

end WayTwoPrimeWindow

section WayTwoWindowLow2
open Finset WayTwoPrimeWindow

noncomputable section
open Classical

theorem wl_log4_gt : (1.38629 : ℝ) < Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [h]; linarith

/-- lower bound for `H (exp t) (exp z)`, `2 t + log 4 ≤ z`:  prime layer in log form with the pair `(A1P, A2P)`
(valid on `[exp (z - log 4), exp z]`), plus `max 0` of the two-prime layer with the pair `(A1, A2)`
(valid from `exp t`); `c0 = A1 log 4 - (A2 - A1)`, `m = (z - log 4)/2`. -/
def wlBlo (A1P A2P A1 A2 t z : ℝ) : ℝ :=
  A1P * Real.log (z / (z - Real.log 4)) - (A2P - A1P) / (z - Real.log 4) +
    max 0 (A1 * ((A1 * Real.log 4 - (A2 - A1)) / z) *
        Real.log ((z - Real.log 4) / 2 * (z - t) / ((z - (z - Real.log 4) / 2) * t)) -
      (A2 - A1) * ((A1 * Real.log 4 - (A2 - A1)) / (t * (z - t))))

theorem wl_H_lower {t z A1 A2 y0 A1P A2P yP : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t + Real.log 4 ≤ z)
    (hc0 : 0 ≤ A1 * Real.log 4 - (A2 - A1)) (hy0 : y0 ≤ Real.exp t)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hyP : yP ≤ Real.exp (z - Real.log 4))
    (hthP : ∀ y : ℝ, yP ≤ y → A1P * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2P * y) :
    wlBlo A1P A2P A1 A2 t z ≤ H (Real.exp t) (Real.exp z) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  rw [wb_decomp _ _ (by linarith) (Real.exp_pos z).le]
  unfold wlBlo
  have hmax : max t (z - Real.log 4) = z - Real.log 4 := max_eq_right (by linarith)
  have hS1 : A1P * Real.log (z / (z - Real.log 4)) - (A2P - A1P) / (z - Real.log 4) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p := by
    have hθP : ∀ u : ℝ, Real.exp (z - Real.log 4) ≤ u → u ≤ Real.exp z →
        A1P * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2P * u := by
      intro u hu _
      exact hthP u (hyP.trans hu)
    refine le_trans (wl_prime_log (a := z - Real.log 4) (m := z) (by linarith) (by linarith) hθP) ?_
    have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos _).le hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hE : Real.exp t ≤ Real.exp (z - Real.log 4) := Real.exp_le_exp.2 (by linarith)
      refine ⟨⟨hpp.two_le, (Nat.le_floor_iff (Real.exp_pos z).le).2 h2⟩, hpp, by linarith, ?_⟩
      rw [e4] at h1
      linarith
    · intro i _ _
      positivity
  have hexpz : Real.exp z = Real.exp ((z - Real.log 4) / 2) * Real.exp ((z - Real.log 4) / 2) *
      4 := by
    rw [← Real.exp_add, show (z - Real.log 4) / 2 + (z - Real.log 4) / 2 = z - Real.log 4 by ring,
      Real.exp_sub, Real.exp_log (by norm_num)]
    ring
  have hS2 : ∑ p ∈ pw (Real.exp t) (Real.exp ((z - Real.log 4) / 2)),
        (1 / (p : ℝ)) * ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    calc _ ≤ ∑ p ∈ pw (Real.exp t) (Real.exp ((z - Real.log 4) / 2)),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos t).le hp
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
          have hlp : Real.log p ≤ (z - Real.log 4) / 2 := by
            have := Real.log_le_log hp0 h2
            rwa [Real.log_exp] at this
          set y := Real.exp z / p with hy
          have hy0' : 0 < y := by positivity
          have hpy : (p : ℝ) ≤ y / 4 := by
            rw [hy, div_div, le_div_iff₀ (by positivity)]
            nlinarith [Real.exp_pos ((z - Real.log 4) / 2)]
          have hx1 : 1 < y / 4 := by
            have : (1 : ℝ) < p := by
              have := Real.one_le_exp (show 0 ≤ t by linarith)
              linarith
            linarith
          have hlogy : Real.log (4 * (y / 4)) = z - Real.log p := by
            rw [show 4 * (y / 4) = y by ring, hy, Real.log_div (Real.exp_pos z).ne' hp0.ne',
              Real.log_exp]
          have h := wp_inv_lower_k (A1 := A1) (A2 := A2) hx1 (by norm_num : (1 : ℝ) < 4)
            (fun u hu _ => hth u (hy0.trans (by
              have : Real.exp t ≤ (p : ℝ) := h1.le
              linarith)))
          rw [hlogy] at h
          have hH : ∑ q ∈ pw (y / 4) (4 * (y / 4)), (1 : ℝ) / q ≤ H ((p : ℝ) - 1 / 2) y := by
            unfold H
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              obtain ⟨hq1, hq2, hqp⟩ := mem_pw (by positivity) hq
              rw [show 4 * (y / 4) = y by ring] at hq2
              simp only [Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨hqp.two_le, (Nat.le_floor_iff hy0'.le).2 hq2⟩, by linarith, ?_⟩
              intro r hr hrq
              have : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).1 hrq
              subst this
              linarith
            · intro i _ _; positivity
          have hfin : (A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p) ≤ H ((p : ℝ) - 1 / 2) y := by
            refine le_trans ?_ hH
            simpa using h
          exact mul_le_mul_of_nonneg_left hfin (by positivity)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos t).le hp
            have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
            have hE : Real.exp ((z - Real.log 4) / 2) ≤ Real.exp z :=
              Real.exp_le_exp.2 (by linarith)
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨hpp.two_le, (Nat.le_floor_iff (Real.exp_pos z).le).2 (h2.trans hE)⟩, hpp, h1, ?_⟩
            nlinarith [Real.exp_pos ((z - Real.log 4) / 2)]
          · intro i _ _
            have := H_nonneg ((i : ℝ) - 1 / 2) (Real.exp z / i)
            positivity
  have hL := (wh_layer (a := t) (m := (z - Real.log 4) / 2) (w := z)
    (c0 := A1 * Real.log 4 - (A2 - A1)) (A1 := A1) (A2 := A2) (by linarith) (by linarith)
    (by linarith) hc0 (by intro s hs1 hs2; nlinarith)
    (fun u hu1 hu2 => hth u (hy0.trans hu1))).2
  have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    apply Finset.sum_nonneg
    intro i _
    have := H_nonneg ((i : ℝ) - 1 / 2) (Real.exp z / i)
    positivity
  have hmx := max_le hnn (le_trans hL hS2)
  linarith

end
end WayTwoWindowLow2
-- ===== from t96: lower layers =====
section WayTwoWindowLow2b
open Finset WayTwoPrimeWindow

noncomputable section
open Classical

theorem wl_D_lower {t z A1 A2 y0 A1P A2P yP c' : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t + Real.log 4 ≤ z)
    (hc0 : 0 ≤ A1 * Real.log 4 - (A2 - A1)) (hy0 : y0 ≤ Real.exp t)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hyP : yP ≤ Real.exp (z - Real.log 4))
    (hthP : ∀ y : ℝ, yP ≤ y → A1P * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2P * y)
    (hc : 0 < c') (hrho_hi : Real.log 4 * w2rho t ≤ c' / t) :
    t * wlBlo A1P A2P A1 A2 t z / c' - 1 ≤ w2D z t := by
  have ht0 : 0 < t := by linarith
  have hH := wl_H_lower ht hz2 hc0 hy0 hth hyP hthP
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log 4 * w2rho t := mul_pos hb0 (w2rho_pos t)
  have h2 : H (Real.exp t) (Real.exp z) / (c' / t) ≤
      H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hpos hrho_hi
  have h3 : H (Real.exp t) (Real.exp z) / (c' / t) = t * H (Real.exp t) (Real.exp z) / c' := by
    field_simp
  have h4 : t * wlBlo A1P A2P A1 A2 t z / c' ≤ t * H (Real.exp t) (Real.exp z) / c' :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH ht0.le) hc.le
  unfold w2D
  linarith

/-- `hD2` of `w2_close` (verbatim conclusion) for `2 < r ≤ rmax`, from the numeric premise `hf` on the closed form
`wlBlo` (a plain real inequality in `t, r`) and the theta premises. -/
theorem wl_hD2 {A1P A2P yP A1 A2 y0 c' t0 C0 rmax : ℝ} (f : ℝ → ℝ) (ht0 : 3 ≤ t0)
    (hc0 : 0 ≤ A1 * Real.log 4 - (A2 - A1)) (hy0 : y0 ≤ Real.exp t0)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hyP : yP ≤ Real.exp (2 * t0))
    (hthP : ∀ y : ℝ, yP ≤ y → A1P * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2P * y)
    (hc : 0 < c') (hbr : ∀ t, t0 ≤ t → Real.log 4 * w2rho t ≤ c' / t)
    (hf : ∀ t, t0 ≤ t → ∀ r, 2 < r → r ≤ rmax →
      -C0 * f r ≤ t * wlBlo A1P A2P A1 A2 t (r * t + Real.log 4) / c' - 1) :
    ∀ t, t0 ≤ t → ∀ r, 2 < r → r ≤ rmax → -C0 * f r ≤ w2D (r * t + Real.log 4) t := by
  intro t ht r hr2 hr3
  have ht3 : 3 ≤ t := by linarith
  have hy : y0 ≤ Real.exp t := hy0.trans (Real.exp_le_exp.2 ht)
  have hyP' : yP ≤ Real.exp (r * t + Real.log 4 - Real.log 4) := by
    refine hyP.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  exact (hf t ht r hr2 hr3).trans (wl_D_lower ht3 (by nlinarith) hc0 hy hth hyP' hthP hc (hbr t ht))

end
section WayTwoWindowLow2Num
noncomputable section
/-- `2 (y-1)/(y+1) ≤ log y` for `y ≥ 1`. -/
theorem wl_log_lb {y : ℝ} (hy : 1 ≤ y) : 2 * (y - 1) / (y + 1) ≤ Real.log y := by
  have h0 : 0 ≤ y - 1 := by linarith
  have hs := Real.hasSum_log_one_add h0
  have := sum_le_hasSum (Finset.range 1) (fun i _ => by
    have : 0 ≤ (y - 1) / (y - 1 + 2) := div_nonneg h0 (by linarith)
    positivity) hs
  simp only [Finset.sum_range_one] at this
  rw [show 1 + (y - 1) = y by ring] at this
  have e : 2 * (y - 1) / (y + 1) = (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * ((y - 1) / (y - 1 + 2)) ^ (2 * 0 + 1) := by
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, pow_one]
    rw [show y - 1 + 2 = y + 1 by ring]
    ring
  linarith

/-- piece A: the prime layer. -/
theorem wl_A {t r b bl A1P : ℝ} (ht : 20 ≤ t) (hr : 0 < r) (hbl0 : 0 < bl) (hbl : bl ≤ b) (hA : 0 ≤ A1P) :
    A1P * (2 * bl / (2 * r + bl / 20)) ≤ t * (A1P * Real.log ((r * t + b) / (r * t))) := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  have hrt : 0 < r * t := by positivity
  have hy : 1 ≤ (r * t + b) / (r * t) := by
    rw [le_div_iff₀ hrt]; linarith
  have h1 := wl_log_lb hy
  have e : 2 * ((r * t + b) / (r * t) - 1) / ((r * t + b) / (r * t) + 1) = 2 * b / (2 * r * t + b) := by
    field_simp
    ring
  rw [e] at h1
  have h2 : 2 * bl / (2 * r + bl / 20) ≤ t * (2 * b / (2 * r * t + b)) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr ht0, mul_nonneg (mul_pos hr ht0).le (sub_nonneg.2 hbl),
      mul_nonneg (mul_pos hbl0 hb0).le (sub_nonneg.2 ht)]
  calc A1P * (2 * bl / (2 * r + bl / 20)) ≤ A1P * (t * (2 * b / (2 * r * t + b))) :=
        mul_le_mul_of_nonneg_left h2 hA
    _ ≤ A1P * (t * Real.log ((r * t + b) / (r * t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ht0.le) hA
    _ = _ := by ring

-- ===== New in t25 =====
open Classical

/-! ## New in t25 (w20low): prime-only lower bound, three-term log bound, leaves -/

/-- three-term Mercator lower bound for `log`. -/
def w20Ser (y : ℝ) : ℝ :=
  2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5)

theorem w20Ser_le_log {y : ℝ} (hy : 1 ≤ y) : w20Ser y ≤ Real.log y := by
  have h0 : 0 ≤ y - 1 := by linarith
  have hs := Real.hasSum_log_one_add h0
  have := sum_le_hasSum (Finset.range 3) (fun i _ => by
    have : 0 ≤ (y - 1) / (y - 1 + 2) := div_nonneg h0 (by linarith)
    positivity) hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  rw [show 1 + (y - 1) = y by ring, show y - 1 + 2 = y + 1 by ring] at this
  unfold w20Ser
  norm_num at this ⊢
  linarith

theorem w20_H_prime_lower {t z A1P A2P yP : ℝ} (ht : 3 ≤ t) (hz : t + Real.log 4 ≤ z)
    (hyP : yP ≤ Real.exp (z - Real.log 4))
    (hthP : ∀ y : ℝ, yP ≤ y → A1P * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2P * y) :
    A1P * Real.log (z / (z - Real.log 4)) - (A2P - A1P) / (z - Real.log 4) ≤
      H (Real.exp t) (Real.exp z) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [wb_decomp _ _ (Real.exp_pos t).le (Real.exp_pos z).le]
  have hS1 : A1P * Real.log (z / (z - Real.log 4)) - (A2P - A1P) / (z - Real.log 4) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p := by
    have hθP : ∀ u : ℝ, Real.exp (z - Real.log 4) ≤ u → u ≤ Real.exp z →
        A1P * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2P * u := by
      intro u hu _
      exact hthP u (hyP.trans hu)
    refine le_trans (wl_prime_log (a := z - Real.log 4) (m := z) (by linarith) (by linarith) hθP) ?_
    have e4 : Real.exp (z - Real.log 4) = Real.exp z / 4 := by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos _).le hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hE : Real.exp t ≤ Real.exp (z - Real.log 4) := Real.exp_le_exp.2 (by linarith)
      refine ⟨⟨hpp.two_le, (Nat.le_floor_iff (Real.exp_pos z).le).2 h2⟩, hpp, by linarith, ?_⟩
      rw [e4] at h1
      linarith
    · intro i _ _
      positivity
  have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    apply Finset.sum_nonneg
    intro i _
    have := H_nonneg ((i : ℝ) - 1 / 2) (Real.exp z / i)
    positivity
  linarith

/-- from a lower bound of `H` to one of `D` (`b rho_t ≤ .78 / t`). -/
theorem w20_D_of_H {t z Hl : ℝ} (ht : 20 ≤ t) (hH : Hl ≤ H (Real.exp t) (Real.exp z)) :
    t * Hl / (78 / 100) - 1 ≤ w2D z t := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log 4 * w2rho t := mul_pos hb0 (w2rho_pos t)
  have hbr := LibBridge.hrho_hi t ht
  have h2 : H (Real.exp t) (Real.exp z) / (78 / 100 / t) ≤
      H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hpos hbr
  have h3 : H (Real.exp t) (Real.exp z) / (78 / 100 / t) = t * H (Real.exp t) (Real.exp z) / (78 / 100) := by
    field_simp
  have h4 : t * Hl / (78 / 100) ≤ t * H (Real.exp t) (Real.exp z) / (78 / 100) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH ht0.le) (by norm_num)
  unfold w2D
  linarith

/-- theta pair on `y ≥ exp k`, `k ≥ 20`: lower `1 - 1/(2k)`, upper `10272/10000`. -/
theorem w20_pair {k A : ℝ} (hk : 20 ≤ k) (hA : A * (2 * k) ≤ 2 * k - 1) :
    ∀ y : ℝ, Real.exp k ≤ y → A * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ 10272 / 10000 * y := by
  intro y hy
  have hy20 : Real.exp 20 ≤ y := le_trans (Real.exp_le_exp.2 hk) hy
  have hy0 : 750000 ≤ y := wj_exp20.trans hy20
  have hyp : 0 < y := by linarith
  have hk0 : 0 < k := by linarith
  have hly : k ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le hyp]; exact hy
  constructor
  · have h1 : 1 / (2 * Real.log y) ≤ 1 / (2 * k) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : A ≤ 1 - 1 / (2 * k) := by
      have : A = 1 - (1 - A) := by ring
      have h3 : 1 / (2 * k) ≤ 1 - A := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have := LibFacts.thetaL y hy0
    nlinarith
  · exact LibFacts.thetaU y (le_trans (Real.exp_le_exp.2 (by linarith)) hy)

/-- LEAF, prime layer only (`1 ≤ a ≤ r ≤ b'`, any `r ≥ 1`): pair `(A1P, 10272/10000)` valid from `exp (20 a)`. -/
theorem w20_D_prime {t r a b' x A1P : ℝ} (ht : 20 ≤ t) (ha : 1 ≤ a) (har : a ≤ r) (hrb : r ≤ b')
    (hA0 : 0 ≤ A1P) (hA1 : A1P * (2 * (20 * a)) ≤ 2 * (20 * a) - 1)
    (hx : 78 / 100 * (1 - x) ≤ A1P * (2 * (138629 / 100000) / (2 * b' + (138629 / 100000) / 20)) -
      (10272 / 10000 - A1P) / a) :
    -x ≤ w2D (r * t + Real.log 4) t := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by linarith
  have hl1 : (138629 / 100000 : ℝ) < Real.log 4 := by have := wl_log4_gt; norm_num at this ⊢; linarith
  have hat : 20 * a ≤ r * t := by nlinarith
  have hthP := w20_pair (k := 20 * a) (A := A1P) (by linarith) hA1
  have hyP : Real.exp (20 * a) ≤ Real.exp (r * t + Real.log 4 - Real.log 4) := by
    apply Real.exp_le_exp.2; linarith
  have hH := w20_H_prime_lower (t := t) (z := r * t + Real.log 4) (A1P := A1P) (A2P := 10272 / 10000)
    (yP := Real.exp (20 * a)) (by linarith) (by nlinarith) hyP hthP
  have hz : r * t + Real.log 4 - Real.log 4 = r * t := by ring
  rw [hz] at hH
  have hD := w20_D_of_H ht hH
  have hA := wl_A (t := t) (r := r) (b := Real.log 4) (bl := 138629 / 100000) (A1P := A1P) ht hr0
    (by norm_num) hl1.le hA0
  have hdiv : t * ((10272 / 10000 - A1P : ℝ) / (r * t)) = (10272 / 10000 - A1P) / r := by
    field_simp
  have hd0 : 0 ≤ (10272 / 10000 : ℝ) - A1P := by
    have : A1P * (2 * (20 * a)) < 2 * (20 * a) := by linarith
    have h2 : 0 < 2 * (20 * a) := by linarith
    have : A1P < 1 := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have h1 : 2 * (138629 / 100000 : ℝ) / (2 * b' + (138629 / 100000) / 20) ≤
      2 * (138629 / 100000) / (2 * r + (138629 / 100000) / 20) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : (10272 / 10000 - A1P : ℝ) / r ≤ (10272 / 10000 - A1P) / a :=
    div_le_div_of_nonneg_left hd0 ha0 har
  have h3 := mul_le_mul_of_nonneg_left h1 hA0
  rw [mul_sub, hdiv] at hD
  have hP : A1P * (2 * (138629 / 100000) / (2 * b' + (138629 / 100000) / 20)) - (10272 / 10000 - A1P) / a ≤
      t * (A1P * Real.log ((r * t + Real.log 4) / (r * t))) - (10272 / 10000 - A1P) / r := by
    linarith
  have h4 := le_trans hx hP
  have h5 : 1 - x ≤ (t * (A1P * Real.log ((r * t + Real.log 4) / (r * t))) - (10272 / 10000 - A1P) / r) /
      (78 / 100) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

/-- the inner (two-prime) layer, after multiplication by `t`. -/
theorem w20_inner {t r b a b' bl bu A1 A2 L : ℝ} (ht : 20 ≤ t) (ha : 2 < a) (har : a ≤ r) (hrb : r ≤ b')
    (hbl0 : 0 < bl) (hbl : bl ≤ b) (hbu : b ≤ bu) (hA1 : 0 < A1) (hd : 0 ≤ A2 - A1)
    (hc0 : 0 < A1 * bl - (A2 - A1)) (hL0 : 0 ≤ L)
    (hYa : 0 < a - 1 - bu * (b' - 2) / (20 * b'))
    (hL : L ≤ Real.log (a - 1 - bu * (b' - 2) / (20 * b'))) :
    A1 * (A1 * bl - (A2 - A1)) * L / (b' + bu / 20) -
        (A2 - A1) * (A1 * bu - (A2 - A1)) / ((a - 1) * 20 + bl) ≤
      t * (A1 * ((A1 * b - (A2 - A1)) / (r * t + b)) *
        Real.log (r * t / 2 * (r * t + b - t) / ((r * t + b - r * t / 2) * t)) -
        (A2 - A1) * ((A1 * b - (A2 - A1)) / (t * (r * t + b - t)))) := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  have hr0 : 0 < r := by linarith
  have hr2 : 2 < r := by linarith
  have hb'0 : 0 < b' := by linarith
  have hbu0 : 0 < bu := by linarith
  have hrt2 : 2 * t ≤ r * t := by nlinarith
  have hrt0 : 0 < r * t := by positivity
  set d := A2 - A1 with hdd
  set c0 := A1 * b - d with hc0d
  have hc0b : A1 * bl - d ≤ c0 := by
    have := mul_le_mul_of_nonneg_left hbl hA1.le
    simp only [hc0d]; linarith
  have hc0u : c0 ≤ A1 * bu - d := by
    have := mul_le_mul_of_nonneg_left hbu hA1.le
    simp only [hc0d]; linarith
  have hc0p : 0 < c0 := by linarith
  have hz : 0 < r * t + b := by positivity
  have hD2 : 0 < (r * t + 2 * b) := by positivity
  have hzt : 0 < r * t + b - t := by linarith
  have hY : r * t / 2 * (r * t + b - t) / ((r * t + b - r * t / 2) * t) =
      r * ((r - 1) * t + b) / (r * t + 2 * b) := by
    have h3 : (r * t + b - r * t / 2) * t ≠ 0 := by
      have : 0 < r * t + b - r * t / 2 := by linarith
      positivity
    rw [div_eq_div_iff h3 hD2.ne']
    ring
  have hY2 : r * ((r - 1) * t + b) / (r * t + 2 * b) = r - 1 - b * (r - 2) / (r * t + 2 * b) := by
    field_simp
    ring
  have hq : b * (r - 2) / (r * t + 2 * b) ≤ bu * (b' - 2) / (20 * b') := by
    rw [div_le_div_iff₀ hD2 (by positivity)]
    have e1 : b * (r - 2) * (20 * b') ≤ bu * (b' - 2) * (r * 20) := by
      have h1 : b * (r - 2) * (20 * b') ≤ bu * (r - 2) * (20 * b') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbu (by linarith)) (by positivity)
      have h2 : bu * (r - 2) * (20 * b') ≤ bu * (b' - 2) * (r * 20) := by
        have hbu0 : 0 < bu := by linarith
        have : (r - 2) * b' ≤ (b' - 2) * r := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this hbu0.le]
      linarith
    have e2 : bu * (b' - 2) * (r * 20) ≤ bu * (b' - 2) * (r * t + 2 * b) := by
      have hbu0 : 0 < bu := by linarith
      apply mul_le_mul_of_nonneg_left _ (by nlinarith)
      nlinarith
    linarith
  have hYle : a - 1 - bu * (b' - 2) / (20 * b') ≤ r * ((r - 1) * t + b) / (r * t + 2 * b) := by
    rw [hY2]; linarith
  have hlogY : L ≤ Real.log (r * ((r - 1) * t + b) / (r * t + 2 * b)) :=
    hL.trans (Real.log_le_log hYa hYle)
  rw [hY]
  -- main term
  have ht1 : 1 / (b' + bu / 20) ≤ t / (r * t + b) := by
    rw [div_le_div_iff₀ (by positivity) hz]
    have : b ≤ bu / 20 * t := by nlinarith
    nlinarith
  have hM1 : A1 * (A1 * bl - d) * L / (b' + bu / 20) ≤
      t * (A1 * (c0 / (r * t + b)) * Real.log (r * ((r - 1) * t + b) / (r * t + 2 * b))) := by
    have e : t * (A1 * (c0 / (r * t + b)) * Real.log (r * ((r - 1) * t + b) / (r * t + 2 * b))) =
        A1 * c0 * (t / (r * t + b)) * Real.log (r * ((r - 1) * t + b) / (r * t + 2 * b)) := by
      field_simp
    rw [e]
    have e2 : A1 * (A1 * bl - d) * L / (b' + bu / 20) = A1 * (A1 * bl - d) * (1 / (b' + bu / 20)) * L := by
      ring
    rw [e2]
    have hLg : 0 ≤ Real.log (r * ((r - 1) * t + b) / (r * t + 2 * b)) := hL0.trans hlogY
    have hA : A1 * (A1 * bl - d) ≤ A1 * c0 := mul_le_mul_of_nonneg_left hc0b hA1.le
    have hA0 : 0 ≤ A1 * (A1 * bl - d) := mul_nonneg hA1.le hc0.le
    have hp : 0 ≤ 1 / (b' + bu / 20) := by positivity
    calc A1 * (A1 * bl - d) * (1 / (b' + bu / 20)) * L
        ≤ A1 * c0 * (t / (r * t + b)) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA ht1 hp (by positivity)) hL0
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogY (by positivity)
  -- error term
  have hE : t * (d * (c0 / (t * (r * t + b - t)))) = d * c0 / (r * t + b - t) := by
    field_simp
  have hE1 : d * c0 / (r * t + b - t) ≤ d * (A1 * bu - d) / ((a - 1) * 20 + bl) := by
    have h1 : d * c0 ≤ d * (A1 * bu - d) := mul_le_mul_of_nonneg_left hc0u hd
    have h2 : (a - 1) * 20 + bl ≤ r * t + b - t := by
      have h5 : (a - 1) * 20 ≤ (r - 1) * t := by nlinarith
      linarith
    have hp : 0 < (a - 1) * 20 + bl := by linarith
    calc d * c0 / (r * t + b - t) ≤ d * (A1 * bu - d) / (r * t + b - t) :=
          div_le_div_of_nonneg_right h1 hzt.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hd (by linarith)) hp h2
  rw [mul_sub t]
  linarith

theorem w20Ser_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ w20Ser y := by
  have h0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  unfold w20Ser
  positivity

theorem w20_K3 {t r a b' A1P L : ℝ} (ht : 20 ≤ t) (ha : 2 < a) (har : a ≤ r) (hrb : r ≤ b')
    (hA0 : 0 ≤ A1P) (hd0 : 0 ≤ (10272 / 10000 : ℝ) - A1P) (hL0 : 0 ≤ L)
    (hYa : 0 < a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))
    (hL : L ≤ Real.log (a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))) :
    A1P * (2 * (138629 / 100000) / (2 * b' + (138629 / 100000) / 20)) - (10272 / 10000 - A1P) / a +
      (39 / 40 * (39 / 40 * (138629 / 100000) - (10272 / 10000 - 39 / 40)) * L / (b' + (13863 / 10000) / 20) -
        (10272 / 10000 - 39 / 40) * (39 / 40 * (13863 / 10000) - (10272 / 10000 - 39 / 40)) /
          ((a - 1) * 20 + 138629 / 100000)) ≤
      t * wlBlo A1P (10272 / 10000) (39 / 40) (10272 / 10000) t (r * t + Real.log 4) := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < r := by linarith
  have hl1 : (138629 / 100000 : ℝ) < Real.log 4 := by have := wl_log4_gt; norm_num at this ⊢; linarith
  have hl2 : Real.log 4 < (13863 / 10000 : ℝ) := by have := wh_log4_lt; norm_num at this ⊢; linarith
  have hz : r * t + Real.log 4 - Real.log 4 = r * t := by ring
  have hA := wl_A (t := t) (r := r) (b := Real.log 4) (bl := 138629 / 100000) (A1P := A1P) ht hr0
    (by norm_num) hl1.le hA0
  have hinner := w20_inner (t := t) (r := r) (b := Real.log 4) (a := a) (b' := b') (bl := 138629 / 100000)
    (bu := 13863 / 10000) (A1 := 39 / 40) (A2 := 10272 / 10000) (L := L) ht ha har hrb (by norm_num)
    hl1.le hl2.le (by norm_num) (by norm_num) (by norm_num) hL0 hYa hL
  unfold wlBlo
  simp only [hz]
  have hdiv : t * ((10272 / 10000 - A1P : ℝ) / (r * t)) = (10272 / 10000 - A1P) / r := by
    field_simp
  rw [mul_add t, mul_sub t, hdiv]
  have h1 : 2 * (138629 / 100000 : ℝ) / (2 * b' + (138629 / 100000) / 20) ≤
      2 * (138629 / 100000) / (2 * r + (138629 / 100000) / 20) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : (10272 / 10000 - A1P : ℝ) / r ≤ (10272 / 10000 - A1P) / a :=
    div_le_div_of_nonneg_left hd0 ha0 har
  have h3 := mul_le_mul_of_nonneg_left h1 hA0
  have hmx := le_max_right (0 : ℝ) (39 / 40 * (((39 / 40 : ℝ) * Real.log 4 - (10272 / 10000 - 39 / 40)) / (r * t + Real.log 4)) *
        Real.log (r * t / 2 * (r * t + Real.log 4 - t) / ((r * t + Real.log 4 - r * t / 2) * t)) -
      (10272 / 10000 - 39 / 40) * (((39 / 40 : ℝ) * Real.log 4 - (10272 / 10000 - 39 / 40)) / (t * (r * t + Real.log 4 - t))))
  have hmx2 := mul_le_mul_of_nonneg_left hmx ht0.le
  linarith

theorem w20_leaf3 {t r a b' x A1P : ℝ} (ht : 20 ≤ t) (ha : 2 < a) (har : a ≤ r) (hrb : r ≤ b')
    (hA0 : 0 ≤ A1P) (hA1 : A1P * (2 * (20 * a)) ≤ 2 * (20 * a) - 1)
    (hY1 : 1 ≤ a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))
    (hx : 78 / 100 * (1 - x) ≤
      A1P * (2 * (138629 / 100000) / (2 * b' + (138629 / 100000) / 20)) - (10272 / 10000 - A1P) / a +
      (39 / 40 * (39 / 40 * (138629 / 100000) - (10272 / 10000 - 39 / 40)) *
          w20Ser (a - 1 - 13863 / 10000 * (b' - 2) / (20 * b')) / (b' + (13863 / 10000) / 20) -
        (10272 / 10000 - 39 / 40) * (39 / 40 * (13863 / 10000) - (10272 / 10000 - 39 / 40)) /
          ((a - 1) * 20 + 138629 / 100000))) :
    -x ≤ w2D (r * t + Real.log 4) t := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hl1 : (138629 / 100000 : ℝ) < Real.log 4 := by have := wl_log4_gt; norm_num at this ⊢; linarith
  have hd0 : 0 ≤ (10272 / 10000 : ℝ) - A1P := by
    have : A1P < 1 := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have hK := w20_K3 (t := t) (r := r) (a := a) (b' := b') (A1P := A1P)
    (L := w20Ser (a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))) ht ha har hrb hA0 hd0
    (w20Ser_nonneg hY1) (by linarith) (w20Ser_le_log hY1)
  have hat : 20 * a ≤ r * t := by nlinarith
  have hthP := w20_pair (k := 20 * a) (A := A1P) (by linarith) hA1
  have hyP : Real.exp (20 * a) ≤ Real.exp (r * t + Real.log 4 - Real.log 4) := by
    apply Real.exp_le_exp.2; linarith
  have hD := wl_D_lower (t := t) (z := r * t + Real.log 4) (A1 := 39 / 40) (A2 := 10272 / 10000)
    (y0 := Real.exp 20) (A1P := A1P) (A2P := 10272 / 10000) (yP := Real.exp (20 * a)) (c' := 78 / 100)
    (by linarith) (by nlinarith) (by norm_num; linarith) (Real.exp_le_exp.2 ht) wj_hth hyP hthP
    (by norm_num) (LibBridge.hrho_hi t ht)
  have h5 : 1 - x ≤ t * wlBlo A1P (10272 / 10000) (39 / 40) (10272 / 10000) t (r * t + Real.log 4) /
      (78 / 100) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

theorem w20X_nonneg (r : ℝ) : 0 ≤ w20X r := by
  unfold w20X
  repeat' apply ite_nonneg
  all_goals norm_num

theorem w20_n0 {t r : ℝ} (ht : 20 ≤ t) (hl : (1 : ℝ) ≤ r) (hr : r ≤ (3/2 : ℝ)) :
    -(0 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (1 : ℝ)) (b' := (3/2 : ℝ)) (x := (0 : ℝ)) (A1P := (39/40 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n1 {t r : ℝ} (ht : 20 ≤ t) (hl : (3/2 : ℝ) ≤ r) (hr : r ≤ (8/5 : ℝ)) :
    -(0 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (3/2 : ℝ)) (b' := (8/5 : ℝ)) (x := (0 : ℝ)) (A1P := (9833/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n2 {t r : ℝ} (ht : 20 ≤ t) (hl : (8/5 : ℝ) ≤ r) (hr : r ≤ (17/10 : ℝ)) :
    -(259/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (8/5 : ℝ)) (b' := (17/10 : ℝ)) (x := (259/10000 : ℝ)) (A1P := (9843/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n3 {t r : ℝ} (ht : 20 ≤ t) (hl : (17/10 : ℝ) ≤ r) (hr : r ≤ (9/5 : ℝ)) :
    -(773/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (17/10 : ℝ)) (b' := (9/5 : ℝ)) (x := (773/10000 : ℝ)) (A1P := (2463/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n4 {t r : ℝ} (ht : 20 ≤ t) (hl : (9/5 : ℝ) ≤ r) (hr : r ≤ (37/20 : ℝ)) :
    -(497/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (9/5 : ℝ)) (b' := (37/20 : ℝ)) (x := (497/5000 : ℝ)) (A1P := (9861/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n5 {t r : ℝ} (ht : 20 ≤ t) (hl : (37/20 : ℝ) ≤ r) (hr : r ≤ (19/10 : ℝ)) :
    -(611/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (37/20 : ℝ)) (b' := (19/10 : ℝ)) (x := (611/5000 : ℝ)) (A1P := (1233/1250 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n6 {t r : ℝ} (ht : 20 ≤ t) (hl : (19/10 : ℝ) ≤ r) (hr : r ≤ (39/20 : ℝ)) :
    -(359/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (19/10 : ℝ)) (b' := (39/20 : ℝ)) (x := (359/2500 : ℝ)) (A1P := (2467/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n7 {t r : ℝ} (ht : 20 ≤ t) (hl : (39/20 : ℝ) ≤ r) (hr : r ≤ (2 : ℝ)) :
    -(821/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (39/20 : ℝ)) (b' := (2 : ℝ)) (x := (821/5000 : ℝ)) (A1P := (9871/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n8 {t r : ℝ} (ht : 20 ≤ t) (hl : (2 : ℝ) ≤ r) (hr : r ≤ (201/100 : ℝ)) :
    -(1671/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_D_prime (a := (2 : ℝ)) (b' := (201/100 : ℝ)) (x := (1671/10000 : ℝ)) (A1P := (79/80 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num)

theorem w20_n9 {t r : ℝ} (ht : 20 ≤ t) (hl : (201/100 : ℝ) ≤ r) (hr : r ≤ (51/25 : ℝ)) :
    -(221/1250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (201/100 : ℝ)) (b' := (51/25 : ℝ)) (x := (221/1250 : ℝ)) (A1P := (79/80 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n10 {t r : ℝ} (ht : 20 ≤ t) (hl : (51/25 : ℝ) ≤ r) (hr : r ≤ (207/100 : ℝ)) :
    -(1667/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (51/25 : ℝ)) (b' := (207/100 : ℝ)) (x := (1667/10000 : ℝ)) (A1P := (9877/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n11 {t r : ℝ} (ht : 20 ≤ t) (hl : (207/100 : ℝ) ≤ r) (hr : r ≤ (21/10 : ℝ)) :
    -(1573/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (207/100 : ℝ)) (b' := (21/10 : ℝ)) (x := (1573/10000 : ℝ)) (A1P := (9879/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n12 {t r : ℝ} (ht : 20 ≤ t) (hl : (21/10 : ℝ) ≤ r) (hr : r ≤ (213/100 : ℝ)) :
    -(149/1000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (21/10 : ℝ)) (b' := (213/100 : ℝ)) (x := (149/1000 : ℝ)) (A1P := (247/250 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n13 {t r : ℝ} (ht : 20 ≤ t) (hl : (213/100 : ℝ) ≤ r) (hr : r ≤ (54/25 : ℝ)) :
    -(1411/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (213/100 : ℝ)) (b' := (54/25 : ℝ)) (x := (1411/10000 : ℝ)) (A1P := (4941/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n14 {t r : ℝ} (ht : 20 ≤ t) (hl : (54/25 : ℝ) ≤ r) (hr : r ≤ (219/100 : ℝ)) :
    -(67/500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (54/25 : ℝ)) (b' := (219/100 : ℝ)) (x := (67/500 : ℝ)) (A1P := (2471/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n15 {t r : ℝ} (ht : 20 ≤ t) (hl : (219/100 : ℝ) ≤ r) (hr : r ≤ (111/50 : ℝ)) :
    -(319/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (219/100 : ℝ)) (b' := (111/50 : ℝ)) (x := (319/2500 : ℝ)) (A1P := (1977/2000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n16 {t r : ℝ} (ht : 20 ≤ t) (hl : (111/50 : ℝ) ≤ r) (hr : r ≤ (9/4 : ℝ)) :
    -(1217/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (111/50 : ℝ)) (b' := (9/4 : ℝ)) (x := (1217/10000 : ℝ)) (A1P := (9887/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n17 {t r : ℝ} (ht : 20 ≤ t) (hl : (9/4 : ℝ) ≤ r) (hr : r ≤ (57/25 : ℝ)) :
    -(291/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (9/4 : ℝ)) (b' := (57/25 : ℝ)) (x := (291/2500 : ℝ)) (A1P := (618/625 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n18 {t r : ℝ} (ht : 20 ≤ t) (hl : (57/25 : ℝ) ≤ r) (hr : r ≤ (231/100 : ℝ)) :
    -(223/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (57/25 : ℝ)) (b' := (231/100 : ℝ)) (x := (223/2000 : ℝ)) (A1P := (989/1000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n19 {t r : ℝ} (ht : 20 ≤ t) (hl : (231/100 : ℝ) ≤ r) (hr : r ≤ (12/5 : ℝ)) :
    -(261/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (231/100 : ℝ)) (b' := (12/5 : ℝ)) (x := (261/2000 : ℝ)) (A1P := (9891/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n20 {t r : ℝ} (ht : 20 ≤ t) (hl : (12/5 : ℝ) ≤ r) (hr : r ≤ (5/2 : ℝ)) :
    -(1229/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (12/5 : ℝ)) (b' := (5/2 : ℝ)) (x := (1229/10000 : ℝ)) (A1P := (1979/2000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n21 {t r : ℝ} (ht : 20 ≤ t) (hl : (5/2 : ℝ) ≤ r) (hr : r ≤ (13/5 : ℝ)) :
    -(1139/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (5/2 : ℝ)) (b' := (13/5 : ℝ)) (x := (1139/10000 : ℝ)) (A1P := (99/100 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n22 {t r : ℝ} (ht : 20 ≤ t) (hl : (13/5 : ℝ) ≤ r) (hr : r ≤ (27/10 : ℝ)) :
    -(541/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (13/5 : ℝ)) (b' := (27/10 : ℝ)) (x := (541/5000 : ℝ)) (A1P := (9903/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n23 {t r : ℝ} (ht : 20 ≤ t) (hl : (27/10 : ℝ) ≤ r) (hr : r ≤ (14/5 : ℝ)) :
    -(1049/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (27/10 : ℝ)) (b' := (14/5 : ℝ)) (x := (1049/10000 : ℝ)) (A1P := (9907/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n24 {t r : ℝ} (ht : 20 ≤ t) (hl : (14/5 : ℝ) ≤ r) (hr : r ≤ (29/10 : ℝ)) :
    -(519/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (14/5 : ℝ)) (b' := (29/10 : ℝ)) (x := (519/5000 : ℝ)) (A1P := (991/1000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n25 {t r : ℝ} (ht : 20 ≤ t) (hl : (29/10 : ℝ) ≤ r) (hr : r ≤ (3 : ℝ)) :
    -(261/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (29/10 : ℝ)) (b' := (3 : ℝ)) (x := (261/2500 : ℝ)) (A1P := (9913/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n26 {t r : ℝ} (ht : 20 ≤ t) (hl : (3 : ℝ) ≤ r) (hr : r ≤ (76/25 : ℝ)) :
    -(221/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (3 : ℝ)) (b' := (76/25 : ℝ)) (x := (221/2500 : ℝ)) (A1P := (2479/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n27 {t r : ℝ} (ht : 20 ≤ t) (hl : (76/25 : ℝ) ≤ r) (hr : r ≤ (77/25 : ℝ)) :
    -(897/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (76/25 : ℝ)) (b' := (77/25 : ℝ)) (x := (897/10000 : ℝ)) (A1P := (9917/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n28 {t r : ℝ} (ht : 20 ≤ t) (hl : (77/25 : ℝ) ≤ r) (hr : r ≤ (78/25 : ℝ)) :
    -(913/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (77/25 : ℝ)) (b' := (78/25 : ℝ)) (x := (913/10000 : ℝ)) (A1P := (4959/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n29 {t r : ℝ} (ht : 20 ≤ t) (hl : (78/25 : ℝ) ≤ r) (hr : r ≤ (79/25 : ℝ)) :
    -(929/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (78/25 : ℝ)) (b' := (79/25 : ℝ)) (x := (929/10000 : ℝ)) (A1P := (9919/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n30 {t r : ℝ} (ht : 20 ≤ t) (hl : (79/25 : ℝ) ≤ r) (hr : r ≤ (16/5 : ℝ)) :
    -(237/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (79/25 : ℝ)) (b' := (16/5 : ℝ)) (x := (237/2500 : ℝ)) (A1P := (124/125 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n31 {t r : ℝ} (ht : 20 ≤ t) (hl : (16/5 : ℝ) ≤ r) (hr : r ≤ (81/25 : ℝ)) :
    -(967/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (16/5 : ℝ)) (b' := (81/25 : ℝ)) (x := (967/10000 : ℝ)) (A1P := (9921/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n32 {t r : ℝ} (ht : 20 ≤ t) (hl : (81/25 : ℝ) ≤ r) (hr : r ≤ (82/25 : ℝ)) :
    -(987/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (81/25 : ℝ)) (b' := (82/25 : ℝ)) (x := (987/10000 : ℝ)) (A1P := (4961/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n33 {t r : ℝ} (ht : 20 ≤ t) (hl : (82/25 : ℝ) ≤ r) (hr : r ≤ (83/25 : ℝ)) :
    -(1009/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (82/25 : ℝ)) (b' := (83/25 : ℝ)) (x := (1009/10000 : ℝ)) (A1P := (9923/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n34 {t r : ℝ} (ht : 20 ≤ t) (hl : (83/25 : ℝ) ≤ r) (hr : r ≤ (84/25 : ℝ)) :
    -(1031/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (83/25 : ℝ)) (b' := (84/25 : ℝ)) (x := (1031/10000 : ℝ)) (A1P := (2481/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n35 {t r : ℝ} (ht : 20 ≤ t) (hl : (84/25 : ℝ) ≤ r) (hr : r ≤ (17/5 : ℝ)) :
    -(527/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (84/25 : ℝ)) (b' := (17/5 : ℝ)) (x := (527/5000 : ℝ)) (A1P := (397/400 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n36 {t r : ℝ} (ht : 20 ≤ t) (hl : (17/5 : ℝ) ≤ r) (hr : r ≤ (86/25 : ℝ)) :
    -(539/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (17/5 : ℝ)) (b' := (86/25 : ℝ)) (x := (539/5000 : ℝ)) (A1P := (4963/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n37 {t r : ℝ} (ht : 20 ≤ t) (hl : (86/25 : ℝ) ≤ r) (hr : r ≤ (87/25 : ℝ)) :
    -(1103/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (86/25 : ℝ)) (b' := (87/25 : ℝ)) (x := (1103/10000 : ℝ)) (A1P := (9927/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n38 {t r : ℝ} (ht : 20 ≤ t) (hl : (87/25 : ℝ) ≤ r) (hr : r ≤ (88/25 : ℝ)) :
    -(1129/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (87/25 : ℝ)) (b' := (88/25 : ℝ)) (x := (1129/10000 : ℝ)) (A1P := (1241/1250 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n39 {t r : ℝ} (ht : 20 ≤ t) (hl : (88/25 : ℝ) ≤ r) (hr : r ≤ (89/25 : ℝ)) :
    -(289/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (88/25 : ℝ)) (b' := (89/25 : ℝ)) (x := (289/2500 : ℝ)) (A1P := (1241/1250 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n40 {t r : ℝ} (ht : 20 ≤ t) (hl : (89/25 : ℝ) ≤ r) (hr : r ≤ (18/5 : ℝ)) :
    -(591/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (89/25 : ℝ)) (b' := (18/5 : ℝ)) (x := (591/5000 : ℝ)) (A1P := (9929/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n41 {t r : ℝ} (ht : 20 ≤ t) (hl : (18/5 : ℝ) ≤ r) (hr : r ≤ (91/25 : ℝ)) :
    -(1209/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (18/5 : ℝ)) (b' := (91/25 : ℝ)) (x := (1209/10000 : ℝ)) (A1P := (993/1000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n42 {t r : ℝ} (ht : 20 ≤ t) (hl : (91/25 : ℝ) ≤ r) (hr : r ≤ (92/25 : ℝ)) :
    -(1237/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (91/25 : ℝ)) (b' := (92/25 : ℝ)) (x := (1237/10000 : ℝ)) (A1P := (9931/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n43 {t r : ℝ} (ht : 20 ≤ t) (hl : (92/25 : ℝ) ≤ r) (hr : r ≤ (93/25 : ℝ)) :
    -(253/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (92/25 : ℝ)) (b' := (93/25 : ℝ)) (x := (253/2000 : ℝ)) (A1P := (2483/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n44 {t r : ℝ} (ht : 20 ≤ t) (hl : (93/25 : ℝ) ≤ r) (hr : r ≤ (94/25 : ℝ)) :
    -(647/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (93/25 : ℝ)) (b' := (94/25 : ℝ)) (x := (647/5000 : ℝ)) (A1P := (2483/2500 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n45 {t r : ℝ} (ht : 20 ≤ t) (hl : (94/25 : ℝ) ≤ r) (hr : r ≤ (19/5 : ℝ)) :
    -(1323/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (94/25 : ℝ)) (b' := (19/5 : ℝ)) (x := (1323/10000 : ℝ)) (A1P := (9933/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n46 {t r : ℝ} (ht : 20 ≤ t) (hl : (19/5 : ℝ) ≤ r) (hr : r ≤ (96/25 : ℝ)) :
    -(169/1250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (19/5 : ℝ)) (b' := (96/25 : ℝ)) (x := (169/1250 : ℝ)) (A1P := (4967/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n47 {t r : ℝ} (ht : 20 ≤ t) (hl : (96/25 : ℝ) ≤ r) (hr : r ≤ (97/25 : ℝ)) :
    -(691/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (96/25 : ℝ)) (b' := (97/25 : ℝ)) (x := (691/5000 : ℝ)) (A1P := (4967/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n48 {t r : ℝ} (ht : 20 ≤ t) (hl : (97/25 : ℝ) ≤ r) (hr : r ≤ (98/25 : ℝ)) :
    -(1411/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (97/25 : ℝ)) (b' := (98/25 : ℝ)) (x := (1411/10000 : ℝ)) (A1P := (1987/2000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n49 {t r : ℝ} (ht : 20 ≤ t) (hl : (98/25 : ℝ) ≤ r) (hr : r ≤ (99/25 : ℝ)) :
    -(1441/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (98/25 : ℝ)) (b' := (99/25 : ℝ)) (x := (1441/10000 : ℝ)) (A1P := (621/625 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n50 {t r : ℝ} (ht : 20 ≤ t) (hl : (99/25 : ℝ) ≤ r) (hr : r ≤ (4 : ℝ)) :
    -(92/625 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (99/25 : ℝ)) (b' := (4 : ℝ)) (x := (92/625 : ℝ)) (A1P := (621/625 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n51 {t r : ℝ} (ht : 20 ≤ t) (hl : (4 : ℝ) ≤ r) (hr : r ≤ (101/25 : ℝ)) :
    -(751/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (4 : ℝ)) (b' := (101/25 : ℝ)) (x := (751/5000 : ℝ)) (A1P := (9937/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n52 {t r : ℝ} (ht : 20 ≤ t) (hl : (101/25 : ℝ) ≤ r) (hr : r ≤ (102/25 : ℝ)) :
    -(383/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (101/25 : ℝ)) (b' := (102/25 : ℝ)) (x := (383/2500 : ℝ)) (A1P := (4969/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n53 {t r : ℝ} (ht : 20 ≤ t) (hl : (102/25 : ℝ) ≤ r) (hr : r ≤ (103/25 : ℝ)) :
    -(1563/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (102/25 : ℝ)) (b' := (103/25 : ℝ)) (x := (1563/10000 : ℝ)) (A1P := (4969/5000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n54 {t r : ℝ} (ht : 20 ≤ t) (hl : (103/25 : ℝ) ≤ r) (hr : r ≤ (104/25 : ℝ)) :
    -(797/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (103/25 : ℝ)) (b' := (104/25 : ℝ)) (x := (797/5000 : ℝ)) (A1P := (9939/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

theorem w20_n55 {t r : ℝ} (ht : 20 ≤ t) (hl : (104/25 : ℝ) ≤ r) (hr : r ≤ (21/5 : ℝ)) :
    -(13/80 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  exact w20_leaf3 (a := (104/25 : ℝ)) (b' := (21/5 : ℝ)) (x := (13/80 : ℝ)) (A1P := (9939/10000 : ℝ)) ht (by norm_num) hl hr (by norm_num) (by norm_num) (by norm_num) (by norm_num [w20Ser])

/-- THE LOWER WINDOW: for `t ≥ 20`, `1 ≤ r ≤ 21/5`: `-X r ≤ D(r t + log 4, t)`.  No hypotheses beyond the bounds. -/
theorem w20low_hD2 {t r : ℝ} (ht : 20 ≤ t) (hr1 : 1 ≤ r) (hr2 : r ≤ 21 / 5) :
    -w20X r ≤ w2D (r * t + Real.log 4) t := by
  unfold w20X
  by_cases h0 : r ≤ (3/2 : ℝ)
  · rw [if_pos h0]
    exact w20_n0 ht hr1 h0
  rw [if_neg h0]
  by_cases h1 : r ≤ (8/5 : ℝ)
  · rw [if_pos h1]
    exact w20_n1 ht (not_le.1 h0).le h1
  rw [if_neg h1]
  by_cases h2 : r ≤ (17/10 : ℝ)
  · rw [if_pos h2]
    exact w20_n2 ht (not_le.1 h1).le h2
  rw [if_neg h2]
  by_cases h3 : r ≤ (9/5 : ℝ)
  · rw [if_pos h3]
    exact w20_n3 ht (not_le.1 h2).le h3
  rw [if_neg h3]
  by_cases h4 : r ≤ (37/20 : ℝ)
  · rw [if_pos h4]
    exact w20_n4 ht (not_le.1 h3).le h4
  rw [if_neg h4]
  by_cases h5 : r ≤ (19/10 : ℝ)
  · rw [if_pos h5]
    exact w20_n5 ht (not_le.1 h4).le h5
  rw [if_neg h5]
  by_cases h6 : r ≤ (39/20 : ℝ)
  · rw [if_pos h6]
    exact w20_n6 ht (not_le.1 h5).le h6
  rw [if_neg h6]
  by_cases h7 : r ≤ (2 : ℝ)
  · rw [if_pos h7]
    exact w20_n7 ht (not_le.1 h6).le h7
  rw [if_neg h7]
  by_cases h8 : r ≤ (201/100 : ℝ)
  · rw [if_pos h8]
    exact w20_n8 ht (not_le.1 h7).le h8
  rw [if_neg h8]
  by_cases h9 : r ≤ (51/25 : ℝ)
  · rw [if_pos h9]
    exact w20_n9 ht (not_le.1 h8).le h9
  rw [if_neg h9]
  by_cases h10 : r ≤ (207/100 : ℝ)
  · rw [if_pos h10]
    exact w20_n10 ht (not_le.1 h9).le h10
  rw [if_neg h10]
  by_cases h11 : r ≤ (21/10 : ℝ)
  · rw [if_pos h11]
    exact w20_n11 ht (not_le.1 h10).le h11
  rw [if_neg h11]
  by_cases h12 : r ≤ (213/100 : ℝ)
  · rw [if_pos h12]
    exact w20_n12 ht (not_le.1 h11).le h12
  rw [if_neg h12]
  by_cases h13 : r ≤ (54/25 : ℝ)
  · rw [if_pos h13]
    exact w20_n13 ht (not_le.1 h12).le h13
  rw [if_neg h13]
  by_cases h14 : r ≤ (219/100 : ℝ)
  · rw [if_pos h14]
    exact w20_n14 ht (not_le.1 h13).le h14
  rw [if_neg h14]
  by_cases h15 : r ≤ (111/50 : ℝ)
  · rw [if_pos h15]
    exact w20_n15 ht (not_le.1 h14).le h15
  rw [if_neg h15]
  by_cases h16 : r ≤ (9/4 : ℝ)
  · rw [if_pos h16]
    exact w20_n16 ht (not_le.1 h15).le h16
  rw [if_neg h16]
  by_cases h17 : r ≤ (57/25 : ℝ)
  · rw [if_pos h17]
    exact w20_n17 ht (not_le.1 h16).le h17
  rw [if_neg h17]
  by_cases h18 : r ≤ (231/100 : ℝ)
  · rw [if_pos h18]
    exact w20_n18 ht (not_le.1 h17).le h18
  rw [if_neg h18]
  by_cases h19 : r ≤ (12/5 : ℝ)
  · rw [if_pos h19]
    exact w20_n19 ht (not_le.1 h18).le h19
  rw [if_neg h19]
  by_cases h20 : r ≤ (5/2 : ℝ)
  · rw [if_pos h20]
    exact w20_n20 ht (not_le.1 h19).le h20
  rw [if_neg h20]
  by_cases h21 : r ≤ (13/5 : ℝ)
  · rw [if_pos h21]
    exact w20_n21 ht (not_le.1 h20).le h21
  rw [if_neg h21]
  by_cases h22 : r ≤ (27/10 : ℝ)
  · rw [if_pos h22]
    exact w20_n22 ht (not_le.1 h21).le h22
  rw [if_neg h22]
  by_cases h23 : r ≤ (14/5 : ℝ)
  · rw [if_pos h23]
    exact w20_n23 ht (not_le.1 h22).le h23
  rw [if_neg h23]
  by_cases h24 : r ≤ (29/10 : ℝ)
  · rw [if_pos h24]
    exact w20_n24 ht (not_le.1 h23).le h24
  rw [if_neg h24]
  by_cases h25 : r ≤ (3 : ℝ)
  · rw [if_pos h25]
    exact w20_n25 ht (not_le.1 h24).le h25
  rw [if_neg h25]
  by_cases h26 : r ≤ (76/25 : ℝ)
  · rw [if_pos h26]
    exact w20_n26 ht (not_le.1 h25).le h26
  rw [if_neg h26]
  by_cases h27 : r ≤ (77/25 : ℝ)
  · rw [if_pos h27]
    exact w20_n27 ht (not_le.1 h26).le h27
  rw [if_neg h27]
  by_cases h28 : r ≤ (78/25 : ℝ)
  · rw [if_pos h28]
    exact w20_n28 ht (not_le.1 h27).le h28
  rw [if_neg h28]
  by_cases h29 : r ≤ (79/25 : ℝ)
  · rw [if_pos h29]
    exact w20_n29 ht (not_le.1 h28).le h29
  rw [if_neg h29]
  by_cases h30 : r ≤ (16/5 : ℝ)
  · rw [if_pos h30]
    exact w20_n30 ht (not_le.1 h29).le h30
  rw [if_neg h30]
  by_cases h31 : r ≤ (81/25 : ℝ)
  · rw [if_pos h31]
    exact w20_n31 ht (not_le.1 h30).le h31
  rw [if_neg h31]
  by_cases h32 : r ≤ (82/25 : ℝ)
  · rw [if_pos h32]
    exact w20_n32 ht (not_le.1 h31).le h32
  rw [if_neg h32]
  by_cases h33 : r ≤ (83/25 : ℝ)
  · rw [if_pos h33]
    exact w20_n33 ht (not_le.1 h32).le h33
  rw [if_neg h33]
  by_cases h34 : r ≤ (84/25 : ℝ)
  · rw [if_pos h34]
    exact w20_n34 ht (not_le.1 h33).le h34
  rw [if_neg h34]
  by_cases h35 : r ≤ (17/5 : ℝ)
  · rw [if_pos h35]
    exact w20_n35 ht (not_le.1 h34).le h35
  rw [if_neg h35]
  by_cases h36 : r ≤ (86/25 : ℝ)
  · rw [if_pos h36]
    exact w20_n36 ht (not_le.1 h35).le h36
  rw [if_neg h36]
  by_cases h37 : r ≤ (87/25 : ℝ)
  · rw [if_pos h37]
    exact w20_n37 ht (not_le.1 h36).le h37
  rw [if_neg h37]
  by_cases h38 : r ≤ (88/25 : ℝ)
  · rw [if_pos h38]
    exact w20_n38 ht (not_le.1 h37).le h38
  rw [if_neg h38]
  by_cases h39 : r ≤ (89/25 : ℝ)
  · rw [if_pos h39]
    exact w20_n39 ht (not_le.1 h38).le h39
  rw [if_neg h39]
  by_cases h40 : r ≤ (18/5 : ℝ)
  · rw [if_pos h40]
    exact w20_n40 ht (not_le.1 h39).le h40
  rw [if_neg h40]
  by_cases h41 : r ≤ (91/25 : ℝ)
  · rw [if_pos h41]
    exact w20_n41 ht (not_le.1 h40).le h41
  rw [if_neg h41]
  by_cases h42 : r ≤ (92/25 : ℝ)
  · rw [if_pos h42]
    exact w20_n42 ht (not_le.1 h41).le h42
  rw [if_neg h42]
  by_cases h43 : r ≤ (93/25 : ℝ)
  · rw [if_pos h43]
    exact w20_n43 ht (not_le.1 h42).le h43
  rw [if_neg h43]
  by_cases h44 : r ≤ (94/25 : ℝ)
  · rw [if_pos h44]
    exact w20_n44 ht (not_le.1 h43).le h44
  rw [if_neg h44]
  by_cases h45 : r ≤ (19/5 : ℝ)
  · rw [if_pos h45]
    exact w20_n45 ht (not_le.1 h44).le h45
  rw [if_neg h45]
  by_cases h46 : r ≤ (96/25 : ℝ)
  · rw [if_pos h46]
    exact w20_n46 ht (not_le.1 h45).le h46
  rw [if_neg h46]
  by_cases h47 : r ≤ (97/25 : ℝ)
  · rw [if_pos h47]
    exact w20_n47 ht (not_le.1 h46).le h47
  rw [if_neg h47]
  by_cases h48 : r ≤ (98/25 : ℝ)
  · rw [if_pos h48]
    exact w20_n48 ht (not_le.1 h47).le h48
  rw [if_neg h48]
  by_cases h49 : r ≤ (99/25 : ℝ)
  · rw [if_pos h49]
    exact w20_n49 ht (not_le.1 h48).le h49
  rw [if_neg h49]
  by_cases h50 : r ≤ (4 : ℝ)
  · rw [if_pos h50]
    exact w20_n50 ht (not_le.1 h49).le h50
  rw [if_neg h50]
  by_cases h51 : r ≤ (101/25 : ℝ)
  · rw [if_pos h51]
    exact w20_n51 ht (not_le.1 h50).le h51
  rw [if_neg h51]
  by_cases h52 : r ≤ (102/25 : ℝ)
  · rw [if_pos h52]
    exact w20_n52 ht (not_le.1 h51).le h52
  rw [if_neg h52]
  by_cases h53 : r ≤ (103/25 : ℝ)
  · rw [if_pos h53]
    exact w20_n53 ht (not_le.1 h52).le h53
  rw [if_neg h53]
  by_cases h54 : r ≤ (104/25 : ℝ)
  · rw [if_pos h54]
    exact w20_n54 ht (not_le.1 h53).le h54
  rw [if_neg h54]
  by_cases h55 : r ≤ (21/5 : ℝ)
  · rw [if_pos h55]
    exact w20_n55 ht (not_le.1 h54).le h55
  rw [if_neg h55]
  exact absurd hr2 (not_le.2 (not_le.1 h55))

end
end WayTwoWindowLow2Num
end WayTwoWindowLow2b


