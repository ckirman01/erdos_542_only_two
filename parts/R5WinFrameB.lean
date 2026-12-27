import parts.R5WinFrame

/-!
# R5WinFrameB (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinFrameB`)
Source: parts/abel3all/W20Abel3AllG.lean, the declarations shared only by W20Abel3AllG / W20Abel4HD (layer 3 of (3,4], Abel3.sbp_*, w3_*) and by W20Abel3AllG / W20AbelHD (log-form first layer: L1, whBup3L, midValA).  Imports (R5): R5WinFrame.  Exports: none (frame).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 31.06 s, 5019372 KB peak RSS, exit 0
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

open Finset Chebyshev
open Finset Chebyshev

-- ===== copied from parts/WayTwoWindowPrime.lean (t58) =====

-- ===== NEW (task t17): the window bound with the variable lower pair, t0 = 20 =====

-- ===== the step function of parts/WayTwoCompare.lean (text copied verbatim) =====

-- ===== NEW part 4: the rational checks and the assembly =====

-- ===== NEW (t21): hD0 =====

/-! ## The premises from the library -/

-- ===== copied from parts/t97/WayTwoWindowThree.lean (t6), then new =====

/-! ## upper bound for log by the artanh series -/

-- ===== NEW (t22): numerics of the mid window, `2 ≤ r ≤ 3` =====

section T24
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

/-- exact three-layer decomposition for `x ≤ T^4`. -/
theorem wb_three_layer (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T ^ 4) :
    H T x = (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * ((∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ x / p < 4 * (q : ℝ)), (1 : ℝ) / q) +
         ∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ x / p), (1 : ℝ) / q *
            ∑ s ∈ (Finset.Icc 2 ⌊x / p / q⌋₊).filter
              (fun s : ℕ => s.Prime ∧ q ≤ s ∧ x / p / q < 4 * (s : ℝ)), (1 : ℝ) / s) := by
  rw [wb_decomp T x (by linarith) hx]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨hp2, _⟩, hpp, hTp, _⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hxp : 0 ≤ x / p := div_nonneg hx hp0.le
  congr 1
  rw [wb_decomp _ _ (by have : (2:ℝ) ≤ p := by exact_mod_cast hp2
                        linarith) hxp]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Finset.mem_filter]
    simp only [wb_half]
  · have hset : (Finset.Icc 2 ⌊x / p⌋₊).filter
        (fun q : ℕ => q.Prime ∧ ((p : ℝ) - 1 / 2) < (q : ℝ) ∧ (q : ℝ) * q ≤ x / p) =
        (Finset.Icc 2 ⌊x / p⌋₊).filter
        (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ x / p) := by
      ext q
      simp only [Finset.mem_filter]
      simp only [wb_half]
    rw [hset]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq2, _⟩, hqp, hpq, hqq⟩ := hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hxq : 0 ≤ x / p / q := div_nonneg hxp hq0.le
    congr 1
    rw [wb_decomp _ _ (by have : (2:ℝ) ≤ q := by exact_mod_cast hq2
                          linarith) hxq]
    have hemp : (Finset.Icc 2 ⌊x / p / q⌋₊).filter
        (fun s : ℕ => s.Prime ∧ ((q : ℝ) - 1 / 2) < (s : ℝ) ∧ (s : ℝ) * s ≤ x / p / q) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      rintro s _ ⟨_, hs, hss⟩
      have hqs : q ≤ s := (wb_half q s).1 hs
      have hpR : (p : ℝ) ≤ q := by exact_mod_cast hpq
      have hqR : (q : ℝ) ≤ s := by exact_mod_cast hqs
      have hT0 : 0 < T := by linarith
      have h4 : T ^ 4 < (p : ℝ) ^ 4 := pow_lt_pow_left₀ hTp hT0.le (by norm_num)
      have h5 : (p : ℝ) * q * s * s ≤ x := by
        have : (p : ℝ) * q * (s * s) ≤ (p : ℝ) * q * (x / p / q) :=
          mul_le_mul_of_nonneg_left hss (by positivity)
        have e : (p : ℝ) * q * (x / p / q) = x := by field_simp
        nlinarith
      have hs0 : (0 : ℝ) < s := by linarith
      have h6 : (p : ℝ) ^ 4 ≤ (p : ℝ) * q * s * s := by
        have h1 : (p : ℝ) * p ≤ q * s := mul_le_mul hpR (by linarith) hp0.le hq0.le
        have h2 : (p : ℝ) * p ≤ p * s := by nlinarith
        nlinarith [mul_le_mul h1 (le_refl _) hp0.le (by positivity : (0:ℝ) ≤ q * s)]
      linarith
    rw [hemp, Finset.sum_empty, add_zero]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter]
    simp only [wb_half]

/-- partition of a prime window: `g ≤ M i` on piece `i` -/
theorem w3_partition (u : ℕ → ℝ) (hu : Monotone u) (g M : ℕ → ℝ) (N : ℕ)
    (hM : ∀ i < N, ∀ p ∈ pw (Real.exp (u i)) (Real.exp (u (i + 1))), g p ≤ M i) :
    ∑ p ∈ pw (Real.exp (u 0)) (Real.exp (u N)), (1 : ℝ) / p * g p ≤
      ∑ i ∈ Finset.range N, M i * ∑ p ∈ pw (Real.exp (u i)) (Real.exp (u (i + 1))), (1 : ℝ) / p := by
  induction N with
  | zero => simp [w3_pw_self]
  | succ N ih =>
    rw [w3_pw_split (Real.exp_le_exp.2 (hu (Nat.zero_le N))) (Real.exp_le_exp.2 (hu (Nat.le_succ N))),
      Finset.sum_range_succ]
    have h1 := ih (fun i hi => hM i (by omega))
    have h2 : ∑ p ∈ pw (Real.exp (u N)) (Real.exp (u (N + 1))), (1 : ℝ) / p * g p ≤
        M N * ∑ p ∈ pw (Real.exp (u N)) (Real.exp (u (N + 1))), (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by
        have := (mem_pw (Real.exp_pos _).le hp).1
        exact lt_trans (Real.exp_pos _) this
      have := hM N (Nat.lt_succ_self N) p hp
      rw [mul_comm (M N)]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith

/-- the argument of the logarithm of `wh_layer` at `a = u`, `w = z - b - u`, `m = (z - u)/2`
 is between `1` and `Qup`. -/
theorem w3_Q_bounds {z b lo hi u : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ u) (huh : u ≤ hi)
    (hhz : 3 * hi ≤ z) (hzb : 3 * b < z) :
    1 ≤ (z - u) / 2 * (z - b - u - u) / ((z - b - u - (z - u) / 2) * u) ∧
    (z - u) / 2 * (z - b - u - u) / ((z - b - u - (z - u) / 2) * u) ≤
      (z - hi) / (z - hi - 2 * b) * ((z - b - 2 * lo) / lo) := by
  have hu0 : 0 < u := by linarith
  have h1 : 0 < z - hi - 2 * b := by linarith
  have h2 : 0 < z - b - u - u := by linarith
  have h3 : 0 < z - b - u - (z - u) / 2 := by linarith
  have h4 : 0 < z - u - 2 * b := by linarith
  have hQ : (z - u) / 2 * (z - b - u - u) / ((z - b - u - (z - u) / 2) * u) =
      (z - u) / (z - u - 2 * b) * ((z - b - 2 * u) / u) := by
    have e : z - b - u - (z - u) / 2 = (z - u - 2 * b) / 2 := by ring
    rw [e]
    field_simp
    ring
  rw [hQ]
  have h3u : 3 * u ≤ z := by linarith
  have hzu : 0 < z - u := by linarith
  constructor
  · rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h3u) (by linarith : (0:ℝ) ≤ z - b - u)]
  · apply mul_le_mul
    · rw [div_le_div_iff₀ h4 h1]
      nlinarith
    · rw [div_le_div_iff₀ hu0 hlo]
      nlinarith
    · apply div_nonneg _ hu0.le
      linarith
    · exact (div_pos (by linarith : 0 < z - hi) h1).le

theorem w3_mono {z b c0 d A2 lo hi u : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ u) (huh : u ≤ hi)
    (hhz : 3 * hi ≤ z) (hzb : 3 * b < z) (hc0 : 0 ≤ c0) (hd : 0 ≤ d) (hA2 : 0 ≤ A2) :
    d * (c0 / (u * (z - b - u - u))) +
      A2 * (c0 / (z - b - u)) * Real.log ((z - u) / 2 * (z - b - u - u) /
        ((z - b - u - (z - u) / 2) * u)) ≤
    d * (c0 / (lo * (z - b - 2 * hi))) +
      A2 * (c0 / (z - b - hi)) * Real.log ((z - hi) / (z - hi - 2 * b) * ((z - b - 2 * lo) / lo)) := by
  obtain ⟨hQ1, hQ2⟩ := w3_Q_bounds hb hlo hlu huh hhz hzb
  have hu0 : 0 < u := by linarith
  have h2 : 0 < z - b - 2 * hi := by linarith
  have h5 : 0 < z - b - hi := by linarith
  have h5' : z - b - hi ≤ z - b - u := by linarith
  have hl1 : 0 ≤ Real.log ((z - u) / 2 * (z - b - u - u) / ((z - b - u - (z - u) / 2) * u)) :=
    Real.log_nonneg hQ1
  have hl2 : Real.log ((z - u) / 2 * (z - b - u - u) / ((z - b - u - (z - u) / 2) * u)) ≤
      Real.log ((z - hi) / (z - hi - 2 * b) * ((z - b - 2 * lo) / lo)) :=
    Real.log_le_log (by linarith) hQ2
  have hA : 0 ≤ A2 * c0 := mul_nonneg hA2 hc0
  have hfirst : c0 / (u * (z - b - u - u)) ≤ c0 / (lo * (z - b - 2 * hi)) := by
    apply div_le_div_of_nonneg_left hc0 (by positivity)
    have : lo * (z - b - 2 * hi) ≤ u * (z - b - u - u) := by nlinarith
    exact this
  have hsecond : c0 / (z - b - u) ≤ c0 / (z - b - hi) :=
    div_le_div_of_nonneg_left hc0 h5 h5'
  have h6 : A2 * (c0 / (z - b - u)) ≤ A2 * (c0 / (z - b - hi)) :=
    mul_le_mul_of_nonneg_left hsecond hA2
  have h7 : 0 ≤ A2 * (c0 / (z - b - u)) := by
    apply mul_nonneg hA2; apply div_nonneg hc0; linarith
  have := mul_le_mul h6 hl2 hl1 (le_trans h7 h6)
  have h8 := mul_le_mul_of_nonneg_left hfirst hd
  linarith

/-- the s-sum (the third prime) of the three-layer sum. -/
theorem w3_ssum3 {t z A1 A2 y0 : ℝ} (ht : 3 ≤ t) (hy0 : y0 ≤ Real.exp (z / 3) / 4)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (p q : ℕ) (hp : Real.exp t < p) (hpq : p ≤ q) (hqq : (q : ℝ) * q ≤ Real.exp z / p) :
    ∑ s ∈ (Finset.Icc 2 ⌊Real.exp z / p / q⌋₊).filter
      (fun s : ℕ => s.Prime ∧ q ≤ s ∧ Real.exp z / p / q < 4 * (s : ℝ)), (1 : ℝ) / s ≤
      whC0 A1 A2 / (z - Real.log 4 - Real.log p - Real.log q) := by
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hp
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le hp0 hpqR
  set y := Real.exp z / p / q with hy
  have hy0' : 0 < y := by positivity
  have hqy : (q : ℝ) ≤ y := by
    rw [hy, le_div_iff₀ hq0, le_div_iff₀ hp0]
    rw [le_div_iff₀ hp0] at hqq
    nlinarith
  have hty : Real.exp t ≤ y := by
    have : (p : ℝ) ≤ y := le_trans hpqR hqy
    linarith
  have hyz : Real.exp (z / 3) ≤ y := by
    by_contra hlt
    push Not at hlt
    have hpy : (p : ℝ) ≤ y := le_trans hpqR hqy
    have e3 : Real.exp z = Real.exp (z / 3) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hpqy : (p : ℝ) * q * y = Real.exp z := by
      rw [hy]; field_simp
    have h1 : y ^ 3 < Real.exp (z / 3) ^ 3 := pow_lt_pow_left₀ hlt hy0'.le (by norm_num)
    have h2 : (p : ℝ) * q * y ≤ y * y * y := by
      have := mul_le_mul hpy hqy hq0.le hy0'.le
      nlinarith
    nlinarith
  have hy4 : y0 ≤ y / 4 := by
    have : Real.exp (z / 3) / 4 ≤ y / 4 := by linarith
    linarith
  have h4 : (4 : ℝ) < Real.exp t := by
    have := Real.exp_lt_exp.2 (show Real.log 4 < t by
      have := wh_log4_lt; linarith)
    rwa [Real.exp_log (by norm_num)] at this
  have hx1 : 1 < y / 4 := by linarith
  have hlogy : Real.log (y / 4) = z - Real.log 4 - Real.log p - Real.log q := by
    rw [Real.log_div hy0'.ne' (by norm_num), hy, Real.log_div (by positivity) hq0.ne',
      Real.log_div (Real.exp_pos z).ne' hp0.ne', Real.log_exp]
    ring
  have h := wp_inv_upper_k (A1 := A1) (A2 := A2) hx1 (by norm_num : (1 : ℝ) < 4)
    (fun u hu _ => hth u (hy4.trans hu))
  rw [show 4 * (y / 4) = y by ring, hlogy] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs2, hsy⟩, hsp, _, hs4⟩ := hs
    unfold pw
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hsp⟩
    · rw [Nat.floor_lt (by positivity)]
      linarith
    · exact hsy
  · intro i _ _; positivity

/-- the bound for the inner double sum of one prime `p`, `exp lo < p ≤ exp hi` (outer pair `A1 A2`, constant `c0` of the third prime). -/
def w3Mfun3 (A1 A2 c0 z lo hi : ℝ) : ℝ :=
  Real.exp (-lo) * (c0 / (z - Real.log 4 - 2 * hi)) +
    ((A2 - A1) * (c0 / (lo * (z - Real.log 4 - 2 * hi))) +
      A2 * (c0 / (z - Real.log 4 - hi)) *
        Real.log ((z - hi) / (z - hi - 2 * Real.log 4) * ((z - Real.log 4 - 2 * lo) / lo)))

theorem w3_inner3 {t z A1 A2 A1s A2s y0 y0s lo hi : ℝ} (ht : 3 ≤ t) (htlo : t ≤ lo) (hhz : 3 * hi ≤ z)
    (hA2 : 0 ≤ A2) (hA2s : 0 ≤ A2s) (hy0 : y0 ≤ Real.exp t)
    (hth : ∀ y : ℝ, y0 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hy0s : y0s ≤ Real.exp (z / 3) / 4)
    (hths : ∀ y : ℝ, y0s ≤ y → A1s * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2s * y)
    (p : ℕ) (hpp : p.Prime) (hlo : Real.exp lo < p) (hhi : (p : ℝ) ≤ Real.exp hi) :
    ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ Real.exp z / p), (1 : ℝ) / q *
        ∑ s ∈ (Finset.Icc 2 ⌊Real.exp z / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ q ≤ s ∧ Real.exp z / p / q < 4 * (s : ℝ)), (1 : ℝ) / s ≤
      w3Mfun3 A1 A2 (whC0 A1s A2s) z lo hi := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg hth
  have hδs : 0 ≤ A2s - A1s := wp_delta_nonneg hths
  have hc0 : 0 ≤ whC0 A1s A2s := by unfold whC0; positivity
  have hlo0 : 0 < lo := by linarith
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos lo) hlo
  set u := Real.log p with hu
  have hexpu : Real.exp u = p := Real.exp_log hp0
  have hlu : lo < u := by
    have := Real.log_lt_log (Real.exp_pos lo) hlo
    rwa [Real.log_exp] at this
  have huh : u ≤ hi := by
    have := Real.log_le_log hp0 hhi
    rwa [Real.log_exp] at this
  have hz9 : 9 ≤ z := by linarith
  have hzb : 3 * Real.log 4 < z := by linarith
  have hy0u : y0 ≤ Real.exp u := by
    have h1 : Real.exp t ≤ Real.exp u := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_pos t
    linarith
  set m := (z - u) / 2 with hm
  have hu3 : 3 * u ≤ z := by linarith
  -- step A
  have hA : ∀ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ Real.exp z / p),
      (1 : ℝ) / q * ∑ s ∈ (Finset.Icc 2 ⌊Real.exp z / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ q ≤ s ∧ Real.exp z / p / q < 4 * (s : ℝ)), (1 : ℝ) / s ≤
        (1 / (q : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log q)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨_, hqp, hpq, hqq⟩ := hq
    have hp : Real.exp t < p := lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hlo
    have h := w3_ssum3 ht hy0s hths p q hp hpq hqq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hnn : ∀ q ∈ insert p (pw (Real.exp u) (Real.exp m)),
      0 ≤ (1 / (q : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log q)) := by
    intro q hq
    have hq0 : (0 : ℝ) < q ∧ Real.log q ≤ m := by
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · refine ⟨hp0, ?_⟩
        rw [← hu]; linarith
      · obtain ⟨h1, h2, _⟩ := mem_pw (Real.exp_pos u).le hq
        have : (0 : ℝ) < q := lt_trans (Real.exp_pos u) h1
        refine ⟨this, ?_⟩
        have := Real.log_le_log this h2
        rwa [Real.log_exp] at this
    have : 0 < z - Real.log 4 - u - Real.log q := by linarith [hq0.2]
    have := hq0.1
    positivity
  have hB : ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ Real.exp z / p),
      (1 / (q : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log q)) ≤
      (1 / (p : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log p)) +
      ∑ q ∈ pw (Real.exp u) (Real.exp m),
        (1 / (q : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log q)) := by
    have hnotin : p ∉ pw (Real.exp u) (Real.exp m) := by
      intro h
      have := (mem_pw (Real.exp_pos u).le h).1
      rw [hexpu] at this
      exact lt_irrefl _ this
    rw [← Finset.sum_insert (f := fun q : ℕ => (1 / (q : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log q))) hnotin]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun q hq _ => hnn q hq)
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq2, _⟩, hqp, hpq, hqq⟩ := hq
    rw [Finset.mem_insert]
    by_cases hqe : q = p
    · left; exact hqe
    · right
      have hpq' : p < q := lt_of_le_of_ne hpq (Ne.symm hqe)
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      unfold pw
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, hqp⟩
      · rw [Nat.floor_lt (Real.exp_pos u).le, hexpu]
        exact_mod_cast hpq'
      · apply Nat.le_floor
        have hexz : Real.exp z / p = Real.exp m * Real.exp m := by
          rw [← Real.exp_add, hm, show (z - u) / 2 + (z - u) / 2 = z - u by ring, Real.exp_sub, hexpu]
        rw [hexz] at hqq
        by_contra hlt
        push Not at hlt
        nlinarith [Real.exp_pos m]
  -- step C
  have hL := (wh_layer (a := u) (m := m) (w := z - Real.log 4 - u) (c0 := whC0 A1s A2s)
    (A1 := A1) (A2 := A2) (by linarith) (by rw [hm]; linarith) (by rw [hm]; linarith) hc0 (by
      intro s hs1 hs2
      have hs0 : 0 ≤ s := by linarith
      have hd : 1 ≤ z - Real.log 4 - u - s := by rw [hm] at hs2; linarith
      nlinarith) (fun v hv1 hv2 => hth v (hy0u.trans hv1))).1
  -- step D
  have hdiag : (1 / (p : ℝ)) * (whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log p)) ≤
      Real.exp (-lo) * (whC0 A1s A2s / (z - Real.log 4 - 2 * hi)) := by
    have h1 : 1 / (p : ℝ) ≤ Real.exp (-lo) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos lo) hlo.le
    have h2 : whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log p) ≤
        whC0 A1s A2s / (z - Real.log 4 - 2 * hi) := by
      apply div_le_div_of_nonneg_left hc0 (by linarith)
      rw [← hu]; linarith
    have h3 : 0 ≤ whC0 A1s A2s / ((z - Real.log 4 - u) - Real.log p) := by
      apply div_nonneg hc0; rw [← hu]; linarith
    exact mul_le_mul h1 h2 h3 (Real.exp_pos _).le
  have hmono := w3_mono (z := z) (b := Real.log 4) (c0 := whC0 A1s A2s) (d := A2 - A1) (A2 := A2)
    (lo := lo) (hi := hi) (u := u) hb0 hlo0 hlu.le huh hhz hzb hc0 hδ hA2
  have hm1 : m * (z - Real.log 4 - u - u) / ((z - Real.log 4 - u - m) * u) =
      (z - u) / 2 * (z - Real.log 4 - u - u) / ((z - Real.log 4 - u - (z - u) / 2) * u) := by
    rw [hm]
  refine le_trans (Finset.sum_le_sum hA) (le_trans hB ?_)
  unfold w3Mfun3
  rw [hm1] at hL
  linarith

/-- the nodes `u i = t + (z/3 - t) i / N` cutting the log-range `[t, z/3]` of the smallest prime. -/
def w3U (t z : ℝ) (N i : ℕ) : ℝ := t + (z / 3 - t) * ((i : ℝ) / N)

def w3Three3 (A1 A2 c0 t z : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, w3Mfun3 A1 A2 c0 z (w3U t z N i) (w3U t z N (i + 1)) *
    ((A2 * (w3U t z N (i + 1) - w3U t z N i) + (A2 - A1)) / w3U t z N i)

theorem w3Mfun3_nonneg {A1 A2 c0 z lo hi : ℝ} (hb : 0 < Real.log 4) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hhz : 3 * hi ≤ z) (hzb : 3 * Real.log 4 < z) (hc0 : 0 ≤ c0) (hd : 0 ≤ A2 - A1)
    (hA2 : 0 ≤ A2) : 0 ≤ w3Mfun3 A1 A2 c0 z lo hi := by
  obtain ⟨h1, h2⟩ := w3_Q_bounds (z := z) (b := Real.log 4) (lo := lo) (hi := hi) (u := lo) hb hlo le_rfl hlh hhz hzb
  have hl : 0 ≤ Real.log ((z - hi) / (z - hi - 2 * Real.log 4) * ((z - Real.log 4 - 2 * lo) / lo)) :=
    Real.log_nonneg (h1.trans h2)
  have h3 : 0 < z - Real.log 4 - 2 * hi := by linarith
  have h4 : 0 < z - Real.log 4 - hi := by linarith
  unfold w3Mfun3
  have : 0 ≤ A2 * (c0 / (z - Real.log 4 - hi)) := by positivity
  have h5 : 0 ≤ (A2 - A1) * (c0 / (lo * (z - Real.log 4 - 2 * hi))) := by positivity
  have h6 : 0 ≤ Real.exp (-lo) * (c0 / (z - Real.log 4 - 2 * hi)) := by positivity
  have := mul_nonneg this hl
  linarith
/-! ## new (t24): monotone cell bound for the log argument of the third layer -/

theorem q_t20 {ρ L m Mu r b t : ℝ} (ht : 20 ≤ t) (hb0 : 0 < b) (hρ : 0 < ρ) (hL0 : 0 < L)
    (hd20 : 0 < ρ * 20 - 2 * b) (hm0 : 0 ≤ r + Mu - 4 * L) (hρd : ρ = r - Mu) (hmd : m = r - 2 * L) :
    ρ * (m * t - b) / (L * (ρ * t - 2 * b)) ≤ ρ * (m * 20 - b) / (L * (ρ * 20 - 2 * b)) := by
  have hdt : 0 < ρ * t - 2 * b := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ t - 20 := by linarith
  have h2 : 0 ≤ ρ * L * (b * (t - 20) * (r + Mu - 4 * L)) := by positivity
  have e : ρ * (m * 20 - b) * (L * (ρ * t - 2 * b)) - ρ * (m * t - b) * (L * (ρ * 20 - 2 * b)) =
      ρ * L * (b * (t - 20) * (r + Mu - 4 * L)) := by rw [hmd, hρd]; ring
  linarith

theorem q_20 {ρ ρ1 L Lh r a' b bl bu k : ℝ} (hb0 : 0 < b) (hbl : bl ≤ b) (hbu : b ≤ bu)
    (hρ1 : 0 < ρ1) (hρρ1 : ρ1 ≤ ρ) (hL0 : 0 < L) (hLh : 0 < Lh) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hr : r ≤ a') (hL : L = 1 + (r / 3 - 1) * k) (hLh' : Lh = 1 + (a' / 3 - 1) * k)
    (hr3 : 3 ≤ r) (hden : 2 * bu < 20 * ρ1) (hb1 : b ≤ 7 / 5) :
    ((r - b / 20) / L - 2) / (1 - 2 * b / (20 * ρ)) ≤
      ((a' - bl / 20) / Lh - 2) / (1 - 2 * bu / (20 * ρ1)) := by
  have hρ : 0 < ρ := by linarith
  have hnum1 : (r - b / 20) / L ≤ (a' - bl / 20) / Lh := by
    rw [div_le_div_iff₀ hL0 hLh]
    have hκ : 0 ≤ (a' - r) * (1 - k + k * (b / 20) / 3) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ k * (b / 20) / 3 := by positivity
      linarith
    have e : (a' - b / 20) * L - (r - b / 20) * Lh =
        (a' - r) * (1 - k + k * (b / 20) / 3) := by rw [hL, hLh']; ring
    have h3 : (a' - b / 20) ≤ (a' - bl / 20) := by linarith
    have h4 : (a' - b / 20) * L ≤ (a' - bl / 20) * L := mul_le_mul_of_nonneg_right h3 hL0.le
    linarith
  have hLr : L ≤ r / 3 := by rw [hL]; nlinarith
  have hnum0 : 0 ≤ (r - b / 20) / L - 2 := by
    rw [sub_nonneg, le_div_iff₀ hL0]; nlinarith
  have hd1 : 0 < 1 - 2 * bu / (20 * ρ1) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hd2 : 1 - 2 * bu / (20 * ρ1) ≤ 1 - 2 * b / (20 * ρ) := by
    have : 2 * b / (20 * ρ) ≤ 2 * bu / (20 * ρ1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : 2 * b * (20 * ρ1) ≤ 2 * bu * (20 * ρ1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h6 : 2 * bu * (20 * ρ1) ≤ 2 * bu * (20 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    linarith
  exact div_le_div₀ (by linarith) (by linarith) hd1 hd2

theorem cell_Q {t r a a' k k' b bl bu : ℝ} (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a')
    (ha4 : a' ≤ 4) (hk0 : 0 ≤ k) (hkk : k ≤ k') (hk1 : k' ≤ 1)
    (hbl : bl ≤ b) (hbu : b ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10) :
    (r * t - t * (1 + (r / 3 - 1) * k')) / (r * t - t * (1 + (r / 3 - 1) * k') - 2 * b) *
      ((r * t - b - 2 * (t * (1 + (r / 3 - 1) * k))) / (t * (1 + (r / 3 - 1) * k))) ≤
    (((a' - bl / 20) / (1 + (a' / 3 - 1) * k) - 2) /
      (1 - 2 * bu / (20 * (a - 1 - (a / 3 - 1) * k')))) := by
  have hb0 : 0 < b := by linarith
  have hr3 : 3 ≤ r := by linarith
  have hr3' : 0 ≤ r / 3 - 1 := by linarith
  have ha3' : 0 ≤ a / 3 - 1 := by linarith
  have ha4' : 0 ≤ a' / 3 - 1 := by linarith
  have hrk : 0 ≤ (r / 3 - 1) * k := mul_nonneg hr3' hk0
  have hrk' : 0 ≤ (r / 3 - 1) * k' := mul_nonneg hr3' (by linarith)
  have hak' : (a / 3 - 1) * k' ≤ (a / 3 - 1) := by nlinarith
  have hLM : (r / 3 - 1) * k ≤ (r / 3 - 1) * k' := mul_le_mul_of_nonneg_left hkk hr3'
  have hMr : (r / 3 - 1) * k' ≤ (r / 3 - 1) := by nlinarith
  have hρ1' : 2 ≤ a - 1 - (a / 3 - 1) * k' := by nlinarith
  have hρρ1 : a - 1 - (a / 3 - 1) * k' ≤ r - (1 + (r / 3 - 1) * k') := by
    have : (a / 3 - 1) * k' ≤ (r / 3 - 1) * k' := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hL0 : 0 < 1 + (r / 3 - 1) * k := by linarith
  have hLh : 0 < 1 + (a' / 3 - 1) * k := by
    have := mul_nonneg ha4' hk0; linarith
  have hρ : 2 ≤ r - (1 + (r / 3 - 1) * k') := by linarith
  have hm0 : 0 ≤ r + (1 + (r / 3 - 1) * k') - 4 * (1 + (r / 3 - 1) * k) := by nlinarith
  have hmpos : 0 < r - 2 * (1 + (r / 3 - 1) * k) := by nlinarith
  have hd20 : 0 < (r - (1 + (r / 3 - 1) * k')) * 20 - 2 * b := by nlinarith
  set L := 1 + (r / 3 - 1) * k with hL
  set Mu := 1 + (r / 3 - 1) * k' with hMu
  set ρ := r - Mu with hρd
  have e1 : r * t - t * Mu = ρ * t := by rw [hρd]; ring
  rw [e1]
  have ht0 : 0 < t := by linarith
  have hdt : 0 < ρ * t - 2 * b := by nlinarith
  have hQ : ρ * t / (ρ * t - 2 * b) * ((r * t - b - 2 * (t * L)) / (t * L)) =
      ρ * ((r - 2 * L) * t - b) / (L * (ρ * t - 2 * b)) := by
    field_simp; ring
  rw [hQ]
  refine le_trans (q_t20 (m := r - 2 * L) (Mu := Mu) (r := r) ht hb0 (by linarith) hL0 hd20 hm0 hρd rfl) ?_
  have hQ20' : ρ * ((r - 2 * L) * 20 - b) / (L * (ρ * 20 - 2 * b)) =
      ((r - b / 20) / L - 2) / (1 - 2 * b / (20 * ρ)) := by
    have h2 : 1 - 2 * b / (20 * ρ) ≠ 0 := by
      have : 0 < 1 - 2 * b / (20 * ρ) := by
        rw [sub_pos, div_lt_one (by positivity)]; nlinarith
      exact this.ne'
    field_simp
    ring
  rw [hQ20']
  exact q_20 (ρ := ρ) (ρ1 := a - 1 - (a / 3 - 1) * k') (L := L) (Lh := 1 + (a' / 3 - 1) * k)
    hb0 hbl hbu (by linarith) hρρ1 hL0 hLh hk0 (by linarith) hra hL rfl hr3 (by nlinarith) (by linarith)

theorem te_bound {t : ℝ} (ht : 20 ≤ t) : t * Real.exp (-t) ≤ 3 / 10 ^ 6 := by
  have hpos : 0 < t := by linarith
  have h12 : t ^ 12 / (Nat.factorial 12 : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp (x := t) hpos.le 12
  have hf : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [hf] at h12
  have h20 : (20 : ℝ) ^ 11 ≤ t ^ 11 := pow_le_pow_left₀ (by norm_num) ht 11
  have e : t ^ 12 = t * t ^ 11 := by ring
  rw [e] at h12
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
  have h1 : t * 20 ^ 11 ≤ t * t ^ 11 := mul_le_mul_of_nonneg_left h20 hpos.le
  have h2 : t * t ^ 11 / 479001600 ≤ Real.exp t := h12
  have h3 : t * t ^ 11 ≤ 479001600 * Real.exp t := by
    rw [div_le_iff₀ (by norm_num)] at h2; linarith
  nlinarith

theorem cv_T1 {t L eps c0 c0u D d : ℝ} (ht : 20 ≤ t) (hL1 : 1 ≤ L)
    (hte : t * Real.exp (-t) ≤ eps) (hc0 : 0 ≤ c0) (hc0u : c0 ≤ c0u) (hd : 0 < d) (hD : d ≤ D) :
    t * (Real.exp (-(t * L)) * (c0 / D)) ≤ eps * c0u / d := by
  have ht0 : 0 < t := by linarith
  have hc0u0 : 0 ≤ c0u := le_trans hc0 hc0u
  have heps : 0 ≤ eps := le_trans (by positivity) hte
  have he : t * Real.exp (-(t * L)) ≤ eps := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ht0.le) hte
    nlinarith
  have hc : c0 / D ≤ c0u / d := div_le_div₀ hc0u0 hc0u hd hD
  have hD0 : 0 < D := lt_of_lt_of_le hd hD
  calc t * (Real.exp (-(t * L)) * (c0 / D)) = (t * Real.exp (-(t * L))) * (c0 / D) := by ring
    _ ≤ eps * (c0u / d) := mul_le_mul he hc (by positivity) heps
    _ = _ := by ring

theorem cv_T2 {t L lam δ c0 c0u D d : ℝ} (ht : 0 < t) (hlam : 0 < lam) (hlamL : lam ≤ L)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c0) (hc0u : c0 ≤ c0u) (hd : 0 < d) (hD : d ≤ D) :
    t * (δ * (c0 / (t * L * D))) ≤ δ * c0u / (lam * d) := by
  have hc0u0 : 0 ≤ c0u := le_trans hc0 hc0u
  have hL0 : 0 < L := lt_of_lt_of_le hlam hlamL
  have hD0 : 0 < D := lt_of_lt_of_le hd hD
  have e : t * (δ * (c0 / (t * L * D))) = δ * (c0 / (L * D)) := by field_simp
  rw [e]
  have hc : c0 / (L * D) ≤ c0u / (lam * d) :=
    div_le_div₀ hc0u0 hc0u (by positivity) (mul_le_mul hlamL hD hd.le hL0.le)
  calc δ * (c0 / (L * D)) ≤ δ * (c0u / (lam * d)) := mul_le_mul_of_nonneg_left hc hδ
    _ = _ := by ring

theorem cv_T3 {t A2 c0 c0u D1 ρ lg Lq : ℝ} (ht : 0 < t) (hA2 : 0 ≤ A2) (hc0 : 0 ≤ c0)
    (hc0u : c0 ≤ c0u) (hρ : 0 < ρ) (hD1 : t * ρ ≤ D1) (hlg0 : 0 ≤ lg) (hlg : lg ≤ Lq) :
    t * (A2 * (c0 / D1) * lg) ≤ A2 * c0u * Lq / ρ := by
  have hc0u0 : 0 ≤ c0u := le_trans hc0 hc0u
  have hD0 : 0 < D1 := lt_of_lt_of_le (by positivity) hD1
  have htd : t / D1 ≤ 1 / ρ := by
    rw [div_le_div_iff₀ hD0 hρ]; linarith
  have e : t * (A2 * (c0 / D1) * lg) = (A2 * c0 * (t / D1)) * lg := by ring
  rw [e]
  have h1 : A2 * c0 * (t / D1) ≤ A2 * c0u * (1 / ρ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc0u hA2) htd (by positivity) (mul_nonneg hA2 hc0u0)
  calc _ ≤ (A2 * c0u * (1 / ρ)) * Lq := mul_le_mul h1 hlg hlg0 (by positivity)
    _ = _ := by ring

theorem cv_F {t r a a' k k' A1 A2 : ℝ} (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a')
    (hk0 : 0 ≤ k) (hkk : k ≤ k') (hA2 : 0 ≤ A2) (hδ : 0 ≤ A2 - A1) :
    (A2 * (t * (1 + (r / 3 - 1) * k') - t * (1 + (r / 3 - 1) * k)) + (A2 - A1)) /
        (t * (1 + (r / 3 - 1) * k)) ≤
      (A2 * ((a' / 3 - 1) * (k' - k)) + (A2 - A1) / 20) / (1 + (a / 3 - 1) * k) := by
  have ht0 : 0 < t := by linarith
  have hr3' : 0 ≤ r / 3 - 1 := by linarith
  have ha3' : 0 ≤ a / 3 - 1 := by linarith
  have hL1 : 1 ≤ 1 + (r / 3 - 1) * k := by have := mul_nonneg hr3' hk0; linarith
  have hlamL : 1 + (a / 3 - 1) * k ≤ 1 + (r / 3 - 1) * k := by
    have : (a / 3 - 1) * k ≤ (r / 3 - 1) * k := mul_le_mul_of_nonneg_right (by linarith) hk0
    linarith
  have hlam : 1 ≤ 1 + (a / 3 - 1) * k := by have := mul_nonneg ha3' hk0; linarith
  have e : (A2 * (t * (1 + (r / 3 - 1) * k') - t * (1 + (r / 3 - 1) * k)) + (A2 - A1)) /
        (t * (1 + (r / 3 - 1) * k)) =
      (A2 * ((r / 3 - 1) * (k' - k)) + (A2 - A1) / t) / (1 + (r / 3 - 1) * k) := by
    have : (1 + (r / 3 - 1) * k) ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  have hn : A2 * ((r / 3 - 1) * (k' - k)) + (A2 - A1) / t ≤
      A2 * ((a' / 3 - 1) * (k' - k)) + (A2 - A1) / 20 := by
    have h1 : (r / 3 - 1) * (k' - k) ≤ (a' / 3 - 1) * (k' - k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (A2 - A1) / t ≤ (A2 - A1) / 20 :=
      div_le_div_of_nonneg_left hδ (by norm_num) ht
    have := mul_le_mul_of_nonneg_left h1 hA2
    linarith
  exact div_le_div₀ (by
    have : 0 ≤ (a' / 3 - 1) * (k' - k) := mul_nonneg (by linarith) (by linarith)
    positivity) hn (by linarith) hlamL

end
end T24

section T24b

namespace R1W

theorem log_le_logUBq {q : ℚ} (hq : (1 : ℝ) ≤ q) : Real.log (q : ℝ) ≤ (logUBq q : ℝ) := by
  refine le_trans (log_le_logUB hq) (le_of_eq ?_)
  simp only [logUBq]; push_cast; ring

def qmax (q : ℚ) : ℚ := if 1 ≤ q then q else 1

theorem qmax_ge (q : ℚ) : 1 ≤ qmax q ∧ q ≤ qmax q := by
  unfold qmax; split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, by linarith [not_le.1 h]⟩

def cellQ (a a' k k' : ℚ) : ℚ :=
  ((a' - blQ / 20) / (1 + (a' / 3 - 1) * k) - 2) / (1 - 2 * buQ / (20 * (a - 1 - (a / 3 - 1) * k')))

def eps1 : ℚ := 3 / 10 ^ 6
def dlt : ℚ := (1 + e20) - (1 - 1 / (2 * 20))
def c0s (a es : ℚ) : ℚ := (1 + es) * buQ + ((1 + es) - (1 - 1 / (2 * (20 * a / 3 - 7 / 5))))

def cellBk (a a' es k k' : ℚ) : ℚ :=
  (eps1 * c0s a es / (20 * (a - 2 - 2 * (a / 3 - 1) * k') - buQ) +
    dlt * c0s a es / ((1 + (a / 3 - 1) * k) * (20 * (a - 2 - 2 * (a / 3 - 1) * k') - buQ)) +
    (1 + e20) * c0s a es * logUBq (qmax (cellQ a a' k k')) /
      (a - 1 - (a / 3 - 1) * k' - buQ / 20)) *
  (((1 + e20) * ((a' / 3 - 1) * (k' - k)) + dlt / 20) / (1 + (a / 3 - 1) * k))

def cellSum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => cellSum f n + f n

theorem cellSum_cast (f : ℕ → ℚ) (N : ℕ) :
    ((cellSum f N : ℚ) : ℝ) = ∑ i ∈ Finset.range N, (f i : ℝ) := by
  induction N with
  | zero => simp [cellSum]
  | succ n ih => rw [cellSum, Finset.sum_range_succ, ← ih]; push_cast; ring

def cellsTot (a a' es : ℚ) (N : ℕ) : ℚ :=
  cellSum (fun i => cellBk a a' es ((i : ℚ) / N) (((i : ℚ) + 1) / N)) N

def val3 (a a' ep ei es : ℚ) (N : ℕ) : ℚ := midVal a a' ep ei + cellsTot a a' es N / cQ

def nodeOK3 (a b v ep ei es : ℚ) (N : ℕ) : Bool :=
  decide (a < b ∧ 3 ≤ a ∧ b ≤ 4 ∧ 0 < N ∧ 1 ≤ Xq a b ∧ val3 a b ep ei es N + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && lvOK2 (20 * a / 3 - 7 / 5) es

end R1W

end T24b

namespace Abel3

open Finset

/-- summation by parts: `∑_{i<n} Bd i S i = ∑_{i<n} (Bd i - Bd (i+1)) (∑_{j≤i} S j) + Bd n ∑_{j<n} S j`. -/
theorem sbp_aux (S Bd : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, Bd i * S i =
      ∑ i ∈ range n, (Bd i - Bd (i + 1)) * (∑ j ∈ range (i + 1), S j) + Bd n * ∑ j ∈ range n, S j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∑ j ∈ range (n + 1), S j = ∑ j ∈ range n, S j + S n := Finset.sum_range_succ S n
    rw [Finset.sum_range_succ (fun i => Bd i * S i) n, ih,
      Finset.sum_range_succ (fun i => (Bd i - Bd (i + 1)) * ∑ j ∈ range (i + 1), S j) n, e1]
    ring

/-- the layer-3 summation by parts of this task, abstract form: `S i ≥ 0` the cell sums, `m i ≤ Bd i` the cell bounds,
`Bd` nonincreasing with `Bd N = 0` (take `Bd i = max_{j ≥ i} m_j`), `τ i` an upper bound of the cumulative sum `∑_{j ≤ i} S j`.
ONE theta penalty (inside `τ`) instead of one per cell. -/
theorem sbp_bound (S m Bd τ : ℕ → ℝ) (N : ℕ) (hS : ∀ i, 0 ≤ S i) (hmB : ∀ i < N, m i ≤ Bd i)
    (hBd : ∀ i < N, Bd (i + 1) ≤ Bd i) (hBN : Bd N = 0)
    (hτ : ∀ i < N, ∑ j ∈ range (i + 1), S j ≤ τ i) :
    ∑ i ∈ range N, m i * S i ≤ ∑ i ∈ range N, (Bd i - Bd (i + 1)) * τ i := by
  calc ∑ i ∈ range N, m i * S i ≤ ∑ i ∈ range N, Bd i * S i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmB i (Finset.mem_range.1 hi)) (hS i)
    _ = ∑ i ∈ range N, (Bd i - Bd (i + 1)) * (∑ j ∈ range (i + 1), S j) := by
        rw [sbp_aux S Bd N, hBN, zero_mul, add_zero]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hτ i (Finset.mem_range.1 hi)) (sub_nonneg.2 (hBd i (Finset.mem_range.1 hi)))

end Abel3

section T34
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_cum_pw (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ p ∈ pw (Real.exp (u j)) (Real.exp (u (j + 1))), g p =
      ∑ p ∈ pw (Real.exp (u 0)) (Real.exp (u n)), g p := by
  induction n with
  | zero => simp [w3_pw_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, w3_pw_split (Real.exp_le_exp.2 (hu (Nat.zero_le n)))
      (Real.exp_le_exp.2 (hu (Nat.le_succ n)))]

theorem cell_M {t r a a' k k' bl bu A1 A2 c0 c0u eps Lq X : ℝ}
    (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha4 : a' ≤ 4)
    (hk0 : 0 ≤ k) (hkk : k ≤ k') (hk1 : k' ≤ 1)
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (hA2 : 0 ≤ A2) (hδ : 0 ≤ A2 - A1) (hc0 : 0 ≤ c0) (hc0u : c0 ≤ c0u)
    (hte : t * Real.exp (-t) ≤ eps)
    (hX : (((a' - bl / 20) / (1 + (a' / 3 - 1) * k) - 2) /
      (1 - 2 * bu / (20 * (a - 1 - (a / 3 - 1) * k')))) ≤ X)
    (hL : Real.log X ≤ Lq) :
    t * w3Mfun3 A1 A2 c0 (r * t) (t * (1 + (r / 3 - 1) * k)) (t * (1 + (r / 3 - 1) * k')) ≤
    eps * c0u / (20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu) +
      (A2 - A1) * c0u / ((1 + (a / 3 - 1) * k) * (20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu)) +
      A2 * c0u * Lq / (a - 1 - (a / 3 - 1) * k' - bu / 20) := by
  have hQc := cell_Q (t := t) (r := r) (a := a) (a' := a') (k := k) (k' := k') (b := Real.log 4)
    (bl := bl) (bu := bu) ht ha har hra ha4 hk0 hkk hk1 hbl hbu hbl1 hbu1
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have ht0 : 0 < t := by linarith
  have hr3 : 3 ≤ r := by linarith
  have hr3' : 0 ≤ r / 3 - 1 := by linarith
  have ha3' : 0 ≤ a / 3 - 1 := by linarith
  have hk'0 : 0 ≤ k' := by linarith
  have hL1 : 1 ≤ 1 + (r / 3 - 1) * k := by
    have := mul_nonneg hr3' hk0; linarith
  have hlam1 : 1 ≤ 1 + (a / 3 - 1) * k := by
    have := mul_nonneg ha3' hk0; linarith
  have hlamL : 1 + (a / 3 - 1) * k ≤ 1 + (r / 3 - 1) * k := by
    have : (a / 3 - 1) * k ≤ (r / 3 - 1) * k := mul_le_mul_of_nonneg_right (by linarith) hk0
    linarith
  have hLM : 1 + (r / 3 - 1) * k ≤ 1 + (r / 3 - 1) * k' := by
    have : (r / 3 - 1) * k ≤ (r / 3 - 1) * k' := mul_le_mul_of_nonneg_left hkk hr3'
    linarith
  have hMr : 3 * (1 + (r / 3 - 1) * k') ≤ r := by
    have : (r / 3 - 1) * k' ≤ (r / 3 - 1) * 1 := mul_le_mul_of_nonneg_left hk1 hr3'
    linarith
  have hak : (a / 3 - 1) * k' ≤ (a / 3 - 1) * 1 := mul_le_mul_of_nonneg_left hk1 ha3'
  have hρ2' : a / 3 ≤ a - 2 - 2 * (a / 3 - 1) * k' := by linarith
  have hρ1' : 2 * a / 3 ≤ a - 1 - (a / 3 - 1) * k' := by linarith
  have hρ2r : a - 2 - 2 * (a / 3 - 1) * k' ≤ r - 2 * (1 + (r / 3 - 1) * k') := by
    have e : r - 2 * (1 + (r / 3 - 1) * k') - (a - 2 - 2 * (a / 3 - 1) * k') =
        (r - a) * (1 - 2 * k' / 3) := by ring
    have : 0 ≤ (r - a) * (1 - 2 * k' / 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hρ1r : a - 1 - (a / 3 - 1) * k' ≤ r - (1 + (r / 3 - 1) * k') := by
    have e : r - (1 + (r / 3 - 1) * k') - (a - 1 - (a / 3 - 1) * k') =
        (r - a) * (1 - k' / 3) := by ring
    have : 0 ≤ (r - a) * (1 - k' / 3) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hd2 : 0 < 20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu := by linarith
  have hD2 : 20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu ≤
      r * t - Real.log 4 - 2 * (t * (1 + (r / 3 - 1) * k')) := by
    have h1 : t * (a - 2 - 2 * (a / 3 - 1) * k') ≤ t * (r - 2 * (1 + (r / 3 - 1) * k')) :=
      mul_le_mul_of_nonneg_left hρ2r ht0.le
    have h2 : 20 * (a - 2 - 2 * (a / 3 - 1) * k') ≤ t * (a - 2 - 2 * (a / 3 - 1) * k') :=
      mul_le_mul_of_nonneg_right ht (by linarith)
    linarith
  have hd1 : 0 < a - 1 - (a / 3 - 1) * k' - bu / 20 := by linarith
  have hD1 : t * (a - 1 - (a / 3 - 1) * k' - bu / 20) ≤
      r * t - Real.log 4 - t * (1 + (r / 3 - 1) * k') := by
    have h1 : t * (a - 1 - (a / 3 - 1) * k') ≤ t * (r - (1 + (r / 3 - 1) * k')) :=
      mul_le_mul_of_nonneg_left hρ1r ht0.le
    have h2 : Real.log 4 ≤ t * (bu / 20) := by
      have : 20 * (bu / 20) ≤ t * (bu / 20) := mul_le_mul_of_nonneg_right ht (by linarith)
      linarith
    linarith
  have hD1p : 0 < r * t - Real.log 4 - t * (1 + (r / 3 - 1) * k') := by
    have := mul_pos ht0 hd1; linarith
  have hlo0 : 0 < t * (1 + (r / 3 - 1) * k) := by positivity
  have hQ1 := (w3_Q_bounds (z := r * t) (b := Real.log 4) (lo := t * (1 + (r / 3 - 1) * k))
    (hi := t * (1 + (r / 3 - 1) * k')) (u := t * (1 + (r / 3 - 1) * k))
    hb0 hlo0 le_rfl (mul_le_mul_of_nonneg_left hLM ht0.le)
      (by have := mul_le_mul_of_nonneg_left hMr ht0.le; linarith)
      (by have := mul_le_mul hr3 ht (by norm_num) (by linarith); linarith))
  have hQ1' := hQ1.1.trans hQ1.2
  have hlogQ0 := Real.log_nonneg hQ1'
  have hlogQ := (Real.log_le_log (by linarith) (hQc.trans hX)).trans hL
  have hT1 := cv_T1 (t := t) (L := 1 + (r / 3 - 1) * k) (eps := eps) (c0 := c0) (c0u := c0u)
    (D := r * t - Real.log 4 - 2 * (t * (1 + (r / 3 - 1) * k'))) ht hL1 hte hc0 hc0u hd2 hD2
  have hT2 := cv_T2 (t := t) (L := 1 + (r / 3 - 1) * k) (lam := 1 + (a / 3 - 1) * k) (δ := A2 - A1)
    (c0 := c0) (c0u := c0u) (D := r * t - Real.log 4 - 2 * (t * (1 + (r / 3 - 1) * k')))
    ht0 (by linarith) hlamL hδ hc0 hc0u hd2 hD2
  have hT3 := cv_T3 (t := t) (A2 := A2) (c0 := c0) (c0u := c0u)
    (D1 := r * t - Real.log 4 - t * (1 + (r / 3 - 1) * k')) ht0 hA2 hc0 hc0u hd1 hD1 hlogQ0 hlogQ
  have hc0u0 : 0 ≤ c0u := le_trans hc0 hc0u
  have heps : 0 ≤ eps := le_trans (by positivity) hte
  have hB0 : 0 ≤ eps * c0u / (20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu) +
      (A2 - A1) * c0u / ((1 + (a / 3 - 1) * k) * (20 * (a - 2 - 2 * (a / 3 - 1) * k') - bu)) +
      A2 * c0u * Lq / (a - 1 - (a / 3 - 1) * k' - bu / 20) := by
    have : 0 ≤ Lq := le_trans hlogQ0 hlogQ
    have : 0 < 1 + (a / 3 - 1) * k := by linarith
    positivity
  unfold w3Mfun3
  have hsum : ∀ x y z : ℝ, t * (x + (y + z)) = t * x + t * y + t * z := fun x y z => by ring
  rw [hsum]
  linarith

end
end T34

section T34b
namespace R1W

/-- round up to the grid `1/10^5` (keeps the numbers in the kernel computation small) -/
def rup (q : ℚ) : ℚ := ((⌈q * 10 ^ 5⌉ : ℤ) : ℚ) / 10 ^ 5

theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup
  rw [le_div_iff₀ (by norm_num)]
  exact Int.le_ceil _

def qmaxr (q : ℚ) : ℚ := qmax (rup q)

theorem qmaxr_ge (q : ℚ) : 1 ≤ qmaxr q ∧ q ≤ qmaxr q :=
  ⟨(qmax_ge _).1, (le_rup q).trans (qmax_ge _).2⟩

def cellM (a a' es k k' : ℚ) : ℚ :=
  eps1 * c0s a es / (20 * (a - 2 - 2 * (a / 3 - 1) * k') - buQ) +
    dlt * c0s a es / ((1 + (a / 3 - 1) * k) * (20 * (a - 2 - 2 * (a / 3 - 1) * k') - buQ)) +
    (1 + e20) * c0s a es * logUBq (qmaxr (cellQ a a' k k')) / (a - 1 - (a / 3 - 1) * k' - buQ / 20)

/-- the running maxima from the right: `[m'_i, ..., m'_{i+n-1}]`, `m'_j = max_{j ≤ l < i+n} f l`. -/
def bdL (f : ℕ → ℚ) : ℕ → ℕ → List ℚ
  | 0, _ => []
  | n + 1, i => max (f i) ((bdL f n (i + 1)).getD 0 0) :: bdL f n (i + 1)

theorem bdL_spec (f : ℕ → ℚ) : ∀ n i, (bdL f n i).length = n ∧
    (∀ j < n, f (i + j) ≤ (bdL f n i).getD j 0) ∧
    (∀ j < n, (bdL f n i).getD (j + 1) 0 ≤ (bdL f n i).getD j 0)
  | 0, i => by simp [bdL]
  | n + 1, i => by
    obtain ⟨hl, h1, h2⟩ := bdL_spec f n (i + 1)
    refine ⟨by simp [bdL, hl], ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [bdL]
      | succ j =>
        have := h1 j (by omega)
        have e : i + (j + 1) = i + 1 + j := by omega
        rw [e]
        simp only [bdL, List.getD_cons_succ]
        exact this
    · intro j hj
      cases j with
      | zero => simp [bdL]
      | succ j =>
        simp only [bdL, List.getD_cons_succ]
        exact h2 j (by omega)

def bdLs (a a' es : ℚ) (N : ℕ) : List ℚ :=
  bdL (fun j : ℕ => cellM a a' es ((j : ℚ) / N) (((j : ℚ) + 1) / N)) N 0

theorem bdLs_ge (a a' es : ℚ) (N : ℕ) {i : ℕ} (hi : i < N) :
    cellM a a' es ((i : ℚ) / N) (((i : ℚ) + 1) / N) ≤ (bdLs a a' es N).getD i 0 := by
  have := (bdL_spec (fun j : ℕ => cellM a a' es ((j : ℚ) / N) (((j : ℚ) + 1) / N)) N 0).2.1 i hi
  rw [zero_add] at this
  exact this

theorem bdLs_anti (a a' es : ℚ) (N : ℕ) {i : ℕ} (hi : i < N) :
    (bdLs a a' es N).getD (i + 1) 0 ≤ (bdLs a a' es N).getD i 0 :=
  (bdL_spec (fun j : ℕ => cellM a a' es ((j : ℚ) / N) (((j : ℚ) + 1) / N)) N 0).2.2 i hi

theorem bdLs_end (a a' es : ℚ) (N : ℕ) : (bdLs a a' es N).getD N 0 = 0 := by
  have := (bdL_spec (fun j : ℕ => cellM a a' es ((j : ℚ) / N) (((j : ℚ) + 1) / N)) N 0).1
  exact List.getD_eq_default _ _ (by unfold bdLs; omega)

/-- the cumulative-sum bound `T_i ≤ (1+e20) log (u_{i+1}/t) + δ/t`, as a rational. -/
def tauQ (a' : ℚ) (N i : ℕ) : ℚ :=
  (1 + e20) * logUBq (qmax (1 + (a' / 3 - 1) * (((i : ℚ) + 1) / N))) + dlt / 20

def sbpS (L : List ℚ) (tq : ℕ → ℚ) (N : ℕ) : ℚ :=
  cellSum (fun i => (L.getD i 0 - L.getD (i + 1) 0) * tq i) N

def sbpCells (a a' es : ℚ) (N : ℕ) : ℚ := sbpS (bdLs a a' es N) (tauQ a' N) N

def val3s (a a' ep ei es : ℚ) (N : ℕ) : ℚ := midVal a a' ep ei + sbpCells a a' es N / cQ

def nodeOK3s (a b v ep ei es : ℚ) (N : ℕ) : Bool :=
  decide (a < b ∧ 3 ≤ a ∧ b ≤ 4 ∧ 0 < N ∧ 1 ≤ Xq a b ∧ val3s a b ep ei es N + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && lvOK2 (20 * a / 3 - 7 / 5) es

theorem tau_bound {b : ℚ} {N : ℕ} (hN : 0 < N) {t r : ℝ} (ht : 20 ≤ t) (hr3 : 3 ≤ r)
    (hrb : r ≤ b) (i : ℕ) :
    (1 + (e20 : ℝ)) * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) +
      ((1 + (e20 : ℝ)) - (1 - 1 / (2 * 20))) / t ≤ (tauQ b N i : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : 0 < t := by linarith
  have hk : 0 ≤ ((i : ℝ) + 1) / N := by positivity
  have hw : w3U t (r * t) N (i + 1) = t * (1 + (r / 3 - 1) * (((i : ℝ) + 1) / N)) := by
    unfold w3U; push_cast; ring
  have hx1 : 1 ≤ 1 + (r / 3 - 1) * (((i : ℝ) + 1) / N) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r / 3 - 1) hk; linarith
  have hxq : 1 + (r / 3 - 1) * (((i : ℝ) + 1) / N) ≤
      ((1 + (b / 3 - 1) * (((i : ℚ) + 1) / N) : ℚ) : ℝ) := by
    push_cast
    have := mul_le_mul_of_nonneg_right (by linarith : r / 3 - 1 ≤ (b : ℝ) / 3 - 1) hk
    linarith
  have hlog : Real.log (w3U t (r * t) N (i + 1)) - Real.log t =
      Real.log (1 + (r / 3 - 1) * (((i : ℝ) + 1) / N)) := by
    rw [hw, Real.log_mul ht0.ne' (by linarith)]; ring
  have hqm := qmax_ge (1 + (b / 3 - 1) * (((i : ℚ) + 1) / N))
  have hqm1 : (1 : ℝ) ≤ ((qmax (1 + (b / 3 - 1) * (((i : ℚ) + 1) / N)) : ℚ) : ℝ) := by
    exact_mod_cast hqm.1
  have hqm2 : ((1 + (b / 3 - 1) * (((i : ℚ) + 1) / N) : ℚ) : ℝ) ≤
      ((qmax (1 + (b / 3 - 1) * (((i : ℚ) + 1) / N)) : ℚ) : ℝ) := by
    exact_mod_cast hqm.2
  have hL := log_le_logUBq hqm1
  have hlg : Real.log (1 + (r / 3 - 1) * (((i : ℝ) + 1) / N)) ≤
      (logUBq (qmax (1 + (b / 3 - 1) * (((i : ℚ) + 1) / N))) : ℝ) :=
    (Real.log_le_log (by linarith) (hxq.trans hqm2)).trans hL
  have hA2 : (0 : ℝ) ≤ 1 + (e20 : ℝ) := by simp only [e20]; norm_num
  have hd : ((1 + (e20 : ℝ)) - (1 - 1 / (2 * 20))) / t ≤ (dlt : ℝ) / 20 := by
    have : (dlt : ℝ) = (1 + (e20 : ℝ)) - (1 - 1 / (2 * 20)) := by
      simp only [dlt, e20]; push_cast; ring
    rw [this]
    apply div_le_div_of_nonneg_left (by simp only [e20]; norm_num) (by norm_num) ht
  rw [hlog]
  have := mul_le_mul_of_nonneg_left hlg hA2
  simp only [tauQ]
  push_cast
  linarith

theorem cell_node_s {a b es : ℚ} {N : ℕ} (hN : 0 < N) (hlev : LevelsOK2)
    (hes : lvOK2 (20 * a / 3 - 7 / 5) es = true) (ha3 : (3 : ℝ) ≤ a) (hb4 : (b : ℝ) ≤ 4)
    {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r) (hrb : r ≤ b)
    (i : ℕ) (hi : i < N) :
    t * w3Mfun3 (1 - 1 / (2 * 20)) (1 + (e20 : ℝ))
        (whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ))) (r * t)
        (w3U t (r * t) N i) (w3U t (r * t) N (i + 1)) ≤
      (cellM a b es ((i : ℚ) / N) (((i : ℚ) + 1) / N) : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ∀ j : ℕ, w3U t (r * t) N j = t * (1 + (r / 3 - 1) * ((j : ℝ) / N)) := by
    intro j; unfold w3U; ring
  have hw1 : w3U t (r * t) N (i + 1) = t * (1 + (r / 3 - 1) * (((i : ℝ) + 1) / N)) := by
    rw [hw]; push_cast; ring
  rw [hw i, hw1]
  obtain ⟨hes0, hUs⟩ := hU2_of hlev hes
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have hlog4 : Real.log 4 ≤ 14 / 10 := by
    have : (13862943616 : ℝ) / 10 ^ 10 < 14 / 10 := by norm_num
    linarith
  have hk0 : (0 : ℝ) ≤ (i : ℝ) / N := by positivity
  have hkk : (i : ℝ) / N ≤ ((i : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hNpos.le
  have hk1 : ((i : ℝ) + 1) / N ≤ 1 := by
    rw [div_le_one hNpos]
    have : (i + 1 : ℕ) ≤ N := hi
    exact_mod_cast this
  have hA2 : (0 : ℝ) ≤ 1 + (e20 : ℝ) := by simp only [e20]; norm_num
  have hδ : (0 : ℝ) ≤ (1 + (e20 : ℝ)) - (1 - 1 / (2 * 20)) := by simp only [e20]; norm_num
  have hss : (93 / 5 : ℝ) ≤ 20 * (a : ℝ) / 3 - 7 / 5 := by linarith
  have hδs : 0 ≤ (1 + (es : ℝ)) - (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) := by
    have h1 : 0 < 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5)) := by
      apply one_div_pos.2; linarith
    linarith
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ)) := by
    unfold whC0
    have : 0 ≤ (1 + (es : ℝ)) * Real.log 4 := mul_nonneg (by linarith) hb0.le
    linarith
  have hc0u : whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ)) ≤ (c0s a es : ℝ) := by
    have hbuR : Real.log 4 ≤ (buQ : ℝ) := by simp only [buQ]; push_cast; exact hbh.le
    have : (1 + (es : ℝ)) * Real.log 4 ≤ (1 + (es : ℝ)) * (buQ : ℝ) :=
      mul_le_mul_of_nonneg_left hbuR (by linarith)
    unfold whC0; simp only [c0s]; push_cast; linarith
  have hqm := qmaxr_ge (cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N))
  have hqm1 : (1 : ℝ) ≤ ((qmaxr (cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N)) : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hqm.1
    simpa using this
  have hQe : ((cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N) : ℚ) : ℝ) =
      ((((b : ℝ) - (blQ : ℝ) / 20) / (1 + (b / 3 - 1) * ((i : ℝ) / N)) - 2) /
      (1 - 2 * (buQ : ℝ) / (20 * ((a : ℝ) - 1 - ((a : ℝ) / 3 - 1) * (((i : ℝ) + 1) / N))))) := by
    simp only [cellQ]; push_cast; ring
  have hX : ((((b : ℝ) - (blQ : ℝ) / 20) / (1 + (b / 3 - 1) * ((i : ℝ) / N)) - 2) /
      (1 - 2 * (buQ : ℝ) / (20 * ((a : ℝ) - 1 - ((a : ℝ) / 3 - 1) * (((i : ℝ) + 1) / N))))) ≤
      ((qmaxr (cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N)) : ℚ) : ℝ) := by
    rw [← hQe]; exact (Rat.cast_le (K := ℝ)).2 hqm.2
  have hL := log_le_logUBq hqm1
  refine le_of_le_of_eq (cell_M (t := t) (r := r) (a := a) (a' := b) (k := (i : ℝ) / N)
    (k' := ((i : ℝ) + 1) / N) (bl := (blQ : ℝ)) (bu := (buQ : ℝ)) (A1 := 1 - 1 / (2 * 20))
    (A2 := 1 + (e20 : ℝ)) (c0 := whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ)))
    (c0u := (c0s a es : ℝ)) (eps := 3 / 10 ^ 6) (Lq := (logUBq (qmaxr (cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N))) : ℝ))
    (X := ((qmaxr (cellQ a b ((i : ℚ) / N) (((i : ℚ) + 1) / N)) : ℚ) : ℝ))
    ht ha3 har hrb hb4 hk0 hkk hk1 (by simp only [blQ]; push_cast; linarith)
    (by simp only [buQ]; push_cast; linarith) (by simp only [blQ]; push_cast; norm_num)
    (by simp only [buQ]; push_cast; norm_num) hA2 hδ hc0 hc0u (te_bound ht) hX hL) ?_
  simp only [cellM, c0s, dlt, eps1, e20, buQ]
  push_cast
  ring
end R1W

end T34b

section NEWT41

-- ===== NEW (t41): layer 1 in the LOG form on (3,4] =====
/-- the log-form first layer, bounded in `t`: `L1 bu a = (bu/a) (1 + y/2 + y^2/3 + y^3/4 + y^4/(1-y))`, `y = bu/(20 a)`. -/
noncomputable def L1 (bu a : ℝ) : ℝ :=
  (bu / a) * (1 + bu / (20 * a) / 2 + (bu / (20 * a)) ^ 2 / 3 + (bu / (20 * a)) ^ 3 / 4 +
    (bu / (20 * a)) ^ 4 / (1 - bu / (20 * a)))

section T41a
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

/-- three-pair version of `whBup3` with the log form of the prime layer. -/
def whBup3L (A1 A2 A1p A2p A1i A2i t z : ℝ) : ℝ :=
  (A2p * (Real.log z - Real.log (z - Real.log 4)) + (A2p - A1p) / (z - Real.log 4)) +
    ((A2 - A1) * (whC0 A1i A2i / (t * (z - Real.log 4 - t))) +
      A2 * (whC0 A1i A2i / (z - Real.log 4)) *
        Real.log (z / 2 * (z - Real.log 4 - t) / ((z - Real.log 4 - z / 2) * t)))

/-- the log-form first layer: `t * (A2p log(z/(z-b)) + (A2p-A1p)/(z-b)) <= A2p L1 + (A2p-A1p)/(a - bu/20)` at `z = r t`. -/
theorem layer1_log {t r a b bu A1p A2p : ℝ} (hb0 : 0 < b) (hbu : b ≤ bu) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hA2p : 0 ≤ A2p) (hδp : 0 ≤ A2p - A1p) :
    t * (A2p * (Real.log (r * t) - Real.log (r * t - b)) + (A2p - A1p) / (r * t - b)) ≤
      A2p * L1 bu a + (A2p - A1p) / (a - bu / 20) := by
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hzb : 0 < z - b := by rw [hz]; nlinarith
  have hP0 : 0 < a - bu / 20 := by linarith
  have htz : t / (z - b) ≤ 1 / (a - bu / 20) := by
    rw [div_le_div_iff₀ hzb hP0]
    have : t * (a - bu / 20) ≤ 1 * (z - b) := by
      rw [hz]; nlinarith
    linarith
  have hz0 : 0 < z := by rw [hz]; nlinarith
  have ha0 : 0 < a := by linarith
  have hbu0 : 0 < bu := by linarith
  set u := b / z with hu
  have hu0 : 0 ≤ u := div_nonneg hb0.le hz0.le
  set y := bu / (20 * a) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by positivity)]; linarith
  have huy : u ≤ y := by
    rw [hu, hy, div_le_div_iff₀ hz0 (by positivity)]
    have h20 : 20 * a ≤ z := by rw [hz]; nlinarith
    nlinarith
  have hu1 : u < 1 := lt_of_le_of_lt huy hy1
  have htu : t * u ≤ bu / a := by
    rw [hu, ← mul_div_assoc, div_le_div_iff₀ hz0 ha0]
    have h1 : b * a ≤ bu * r := mul_le_mul hbu har (by linarith) (by linarith)
    rw [hz]; nlinarith [mul_le_mul_of_nonneg_left h1 ht0.le]
  have hlog : Real.log z - Real.log (z - b) = -Real.log (1 - u) := by
    have h1 : 1 - u = (z - b) / z := by rw [hu]; field_simp
    rw [h1, Real.log_div (by linarith) hz0.ne']; ring
  have hser := R1W.neg_log_le5 hu0 hu1
  have hu1' : 0 < 1 - u := by linarith
  have hy1' : 0 < 1 - y := by linarith
  have hP : (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) ≤
      (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) := by
    have h2 := pow_le_pow_left₀ hu0 huy 2
    have h3 := pow_le_pow_left₀ hu0 huy 3
    have h4 : u ^ 4 / (1 - u) ≤ y ^ 4 / (1 - y) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu0 huy 4) hy1' (by linarith)
    linarith
  have hPnn : 0 ≤ 1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u) := by positivity
  have hQ0 : 0 ≤ bu / a := by positivity
  have hser2 : t * (-Real.log (1 - u)) ≤ L1 bu a := by
    have e5 : u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / (1 - u) =
        u * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) := by ring
    rw [e5] at hser
    calc t * (-Real.log (1 - u)) ≤ t * (u * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u))) :=
          mul_le_mul_of_nonneg_left hser ht0.le
      _ = (t * u) * (1 + u / 2 + u ^ 2 / 3 + u ^ 3 / 4 + u ^ 4 / (1 - u)) := by ring
      _ ≤ (bu / a) * (1 + y / 2 + y ^ 2 / 3 + y ^ 3 / 4 + y ^ 4 / (1 - y)) :=
          mul_le_mul htu hP hPnn hQ0
      _ = L1 bu a := by simp only [L1, hy]
  rw [hlog]
  have e : t * (A2p * -Real.log (1 - u) + (A2p - A1p) / (z - b)) =
      A2p * (t * (-Real.log (1 - u))) + (A2p - A1p) * (t / (z - b)) := by ring
  rw [e]
  have h1 : A2p * (t * (-Real.log (1 - u))) ≤ A2p * L1 bu a :=
    mul_le_mul_of_nonneg_left hser2 hA2p
  have h2 : (A2p - A1p) * (t / (z - b)) ≤ (A2p - A1p) * (1 / (a - bu / 20)) :=
    mul_le_mul_of_nonneg_left htz hδp
  have h3 : (A2p - A1p) * (1 / (a - bu / 20)) = (A2p - A1p) / (a - bu / 20) := by ring
  linarith

end
end T41a

namespace R1W

def L1q (a : ℚ) : ℚ :=
  (buQ / a) * (1 + buQ / (20 * a) / 2 + (buQ / (20 * a)) ^ 2 / 3 + (buQ / (20 * a)) ^ 3 / 4 +
    (buQ / (20 * a)) ^ 4 / (1 - buQ / (20 * a)))

def midValA (a a' ep ei : ℚ) : ℚ :=
  ((1 + ep) * L1q a + ((1 + ep) - (1 - 1 / (2 * (20 * a - 7 / 5)))) / (a - buQ / 20) +
    ((1 + e20) - (1 - 1 / (2 * 20))) *
      ((1 + ei) * buQ + ((1 + ei) - (1 - 1 / (2 * (10 * a - 7 / 5))))) / (20 * (a - 1) - buQ) +
    (1 + e20) * ((1 + ei) * buQ + ((1 + ei) - (1 - 1 / (2 * (10 * a - 7 / 5))))) *
      logUBq (Xq a a') / (a - buQ / 20)) / cQ - 1

end R1W

namespace R1W

def lastHS : List (ℚ × ℚ × ℚ × ℚ × ℕ) → ℚ → ℚ
  | [], a => a
  | (b, _, _, _, _) :: rest, _ => lastHS rest b

end R1W

end NEWT41


