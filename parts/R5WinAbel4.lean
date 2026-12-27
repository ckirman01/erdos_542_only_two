import parts.R5WinFrameB

/-!
# R5WinAbel4 (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinAbel4`)
Source: parts/abel4/W20Abel4HD.lean.  Imports (R5): R5WinFrame.  Exports: w20l4_hD w20l4_hD0 (statement text = old).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 212.95 s, 5562072 KB peak RSS, exit 0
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

-- ===== NEW (t22): final step function and theorems =====

section T24
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_part12_3 {t z A1 A2 A1p A2p A1i A2i : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t ≤ z)
    (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hthi : ∀ y : ℝ, Real.exp (z / 2 - Real.log 4) ≤ y →
      A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (htho : ∀ y : ℝ, Real.exp t ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    (∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q
      ≤ whBup3 A1 A2 A1p A2p A1i A2i t z := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg (y0 := Real.exp t) htho
  have hδi : 0 ≤ A2i - A1i := wp_delta_nonneg (y0 := Real.exp (z / 2 - Real.log 4)) hthi
  have hA2i : 0 ≤ A2i := by
    have hy := Real.exp_pos (z / 2 - Real.log 4)
    have h1 := (hthi _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp (z / 2 - Real.log 4)) :=
      Chebyshev.theta_nonneg _
    by_contra hneg
    push Not at hneg
    nlinarith
  have hc0 : 0 ≤ whC0 A1i A2i := by unfold whC0; positivity
  unfold whBup3
  have hmax : max t (z - Real.log 4) = z - Real.log 4 := max_eq_right (by linarith)
  -- first layer
  have hS1 : ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p ≤
      whC0 A1p A2p / (z - Real.log 4) := by
    have hs0 : 0 < max t (z - Real.log 4) := by rw [hmax]; linarith
    have hsz : max t (z - Real.log 4) ≤ z := by rw [hmax]; linarith
    have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
        A1p * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2p * u := by
      intro u hu _
      rw [hmax] at hu
      exact hthp u hu
    have := wp_Hprimes_sub hs0 hsz hθ ((Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ))) (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨_, hm2⟩, hp, hT, h4⟩ := hm
      exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 hm2, hT⟩)
    rw [hmax] at this
    unfold whC0
    rw [show z - (z - Real.log 4) = Real.log 4 by ring] at this
    exact this
  -- second layer
  have hw0 : 0 < z - Real.log 4 := by linarith
  have hexpz : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hzt : Real.exp t ≤ Real.exp (z / 2) := Real.exp_le_exp.2 (by linarith)
  have hS2 : ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
      (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q ≤
      ∑ p ∈ pw (Real.exp t) (Real.exp (z / 2)),
        (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
    have hnn : ∀ p ∈ pw (Real.exp t) (Real.exp (z / 2)),
        0 ≤ (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_pw (Real.exp_pos t).le hp
      have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
      have hlp : Real.log p ≤ z / 2 := by
        have := Real.log_le_log hp0 h2
        rwa [Real.log_exp] at this
      have : 0 < (z - Real.log 4) - Real.log p := by linarith
      positivity
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
          (1 / (p : ℝ)) * (whC0 A1i A2i / ((z - Real.log 4) - Real.log p)) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨⟨hp2, _⟩, hpp, hTp, hpp2⟩ := hp
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
          have hpE : (p : ℝ) ≤ Real.exp (z / 2) := by
            by_contra hlt
            push Not at hlt
            nlinarith [Real.exp_pos (z / 2)]
          have hlp : Real.log p ≤ z / 2 := by
            have := Real.log_le_log hp0 hpE
            rwa [Real.log_exp] at this
          have hlp0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
          set y := Real.exp z / p with hy
          have hy0' : 0 < y := by positivity
          have hyE : Real.exp (z / 2) ≤ y := by
            rw [hy, le_div_iff₀ hp0]
            nlinarith [Real.exp_pos (z / 2)]
          have hy4 : Real.exp (z / 2 - Real.log 4) ≤ y / 4 := by
            have e : Real.exp (z / 2 - Real.log 4) = Real.exp (z / 2) / 4 := by
              rw [Real.exp_sub, Real.exp_log (by norm_num)]
            rw [e]; linarith
          have hx1 : 1 < y / 4 := by
            have h4 : (4 : ℝ) < Real.exp t := by
              have := Real.exp_lt_exp.2 (show Real.log 4 < t by linarith)
              rwa [Real.exp_log (by norm_num)] at this
            have : Real.exp t / 4 ≤ y / 4 := by linarith
            linarith
          have hlogy : Real.log (y / 4) = (z - Real.log 4) - Real.log p := by
            rw [Real.log_div hy0'.ne' (by norm_num), hy, Real.log_div (Real.exp_pos z).ne' hp0.ne',
              Real.log_exp]
            ring
          have hinner : ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
              (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q ≤
              whC0 A1i A2i / ((z - Real.log 4) - Real.log p) := by
            have h := wp_inv_upper_k (A1 := A1i) (A2 := A2i) hx1 (by norm_num : (1 : ℝ) < 4)
              (fun u hu _ => hthi u (hy4.trans hu))
            rw [show 4 * (y / 4) = y by ring, hlogy] at h
            refine le_trans ?_ h
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_Icc] at hq
              obtain ⟨⟨hq2, hqy⟩, hqp, _, hq4⟩ := hq
              unfold pw
              rw [Finset.mem_filter, Finset.mem_Ioc]
              refine ⟨⟨?_, ?_⟩, hqp⟩
              · rw [Nat.floor_lt (by positivity)]
                have : y < 4 * (q : ℝ) := hq4
                linarith
              · exact hqy
            · intro i _ _; positivity
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p hp _ => hnn p hp)
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨⟨hp2, _⟩, hpp, hTp, hpp2⟩ := hp
          have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
          have hpE : (p : ℝ) ≤ Real.exp (z / 2) := by
            by_contra hlt
            push Not at hlt
            nlinarith [Real.exp_pos (z / 2)]
          unfold pw
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨(Nat.floor_lt (Real.exp_pos t).le).2 hTp, (Nat.le_floor_iff (Real.exp_pos _).le).2 hpE⟩, hpp⟩
  have hL := (wh_layer (a := t) (m := z / 2) (w := z - Real.log 4) (c0 := whC0 A1i A2i)
    (A1 := A1) (A2 := A2) (by linarith) (by linarith) (by linarith) hc0 (by
      intro s hs1 hs2
      nlinarith) (fun u hu1 hu2 => htho u hu1)).1
  linarith

/-! ## new (t24): monotone cell bound for the log argument of the third layer -/

end
end T24

section T34
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_H_upper_sbp {t z A1 A2 A1p A2p A1i A2i A1s A2s : ℝ} (N : ℕ) (hN : 0 < N) (Bd : ℕ → ℝ)
    (hBd : ∀ i < N, Bd (i + 1) ≤ Bd i) (hBN : Bd N = 0)
    (hMB : ∀ i < N, w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1)) ≤ Bd i)
    (ht : 3 ≤ t)
    (hz3 : 3 * t ≤ z) (hz4 : z ≤ 4 * t) (hA2 : 0 ≤ A2) (hA2s : 0 ≤ A2s)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hthi : ∀ y : ℝ, Real.exp (z / 2 - Real.log 4) ≤ y →
      A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (htho : ∀ y : ℝ, Real.exp t ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hths : ∀ y : ℝ, Real.exp (z / 3 - Real.log 4) ≤ y →
      A1s * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2s * y) :
    H (Real.exp t) (Real.exp z) ≤ whBup3 A1 A2 A1p A2p A1i A2i t z +
      ∑ i ∈ Finset.range N, (Bd i - Bd (i + 1)) *
        (A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg htho
  have hδs : 0 ≤ A2s - A1s := wp_delta_nonneg hths
  have hc0 : 0 ≤ whC0 A1s A2s := by unfold whC0; positivity
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hexp4 : Real.exp z ≤ Real.exp t ^ 4 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hz9 : 9 ≤ z := by linarith
  have hzb : 3 * Real.log 4 < z := by linarith
  have hy0s : Real.exp (z / 3 - Real.log 4) ≤ Real.exp (z / 3) / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [wb_three_layer _ _ hT1 (Real.exp_pos z).le hexp4]
  have h12 := w3_part12_3 ht (by linarith : 2 * t ≤ z) hA2 hthp hthi htho
  set S2 := (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z) with hS2
  set Rf : ℕ → ℝ := fun p => ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ Real.exp z / p), (1 : ℝ) / q *
        ∑ s ∈ (Finset.Icc 2 ⌊Real.exp z / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ q ≤ s ∧ Real.exp z / p / q < 4 * (s : ℝ)), (1 : ℝ) / s with hRf
  have hsplit : ∑ p ∈ S2, (1 : ℝ) / p * ((∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q) + Rf p) =
      (∑ p ∈ S2, (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q) +
      ∑ p ∈ S2, (1 : ℝ) / p * Rf p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hR : ∑ p ∈ S2, (1 : ℝ) / p * Rf p ≤ ∑ i ∈ Finset.range N, (Bd i - Bd (i + 1)) *
        (A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hzt : 0 ≤ z / 3 - t := by linarith
    have hUmono : Monotone (w3U t z N) := by
      intro i j hij
      unfold w3U
      have : (i : ℝ) / N ≤ j / N := div_le_div_of_nonneg_right (by exact_mod_cast hij) hNpos.le
      have := mul_le_mul_of_nonneg_left this hzt
      linarith
    have hU0 : w3U t z N 0 = t := by simp [w3U]
    have hUN : w3U t z N N = z / 3 := by
      unfold w3U; field_simp; ring
    have hUt : ∀ i, t ≤ w3U t z N i := fun i => by have := hUmono (Nat.zero_le i); rw [hU0] at this; exact this
    have hUz : ∀ i, i ≤ N → w3U t z N i ≤ z / 3 := fun i hi => by
      rw [← hUN]; exact hUmono hi
    have hRnn : ∀ p : ℕ, 0 ≤ Rf p := by
      intro p
      simp only [hRf]
      apply Finset.sum_nonneg
      intro q _
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro s _
      positivity
    -- step 1: restrict to p ≤ exp (z/3)
    have hstep1 : ∑ p ∈ S2, (1 : ℝ) / p * Rf p =
        ∑ p ∈ S2.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (z / 3)), (1 : ℝ) / p * Rf p := by
      symm
      apply Finset.sum_filter_of_ne
      intro p hp hne
      by_contra hlt
      push Not at hlt
      apply hne
      have : Rf p = 0 := by
        simp only [hRf]
        apply Finset.sum_eq_zero
        intro q hq
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        obtain ⟨_, hqp, hpq, hqq⟩ := hq
        obtain ⟨_, hpp, hTp, _⟩ := Finset.mem_filter.1 hp
        have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
        have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
        have h1 : (q : ℝ) * q * p ≤ Real.exp z := by
          rw [le_div_iff₀ hp0] at hqq; exact hqq
        have h2 : (p : ℝ) * p * p ≤ q * q * p := by
          have := mul_le_mul hpqR hpqR hp0.le (by linarith)
          exact mul_le_mul_of_nonneg_right this hp0.le
        have h3 : Real.exp z = Real.exp (z / 3) * Real.exp (z / 3) * Real.exp (z / 3) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h4 := Real.exp_pos (z / 3)
        rw [h3] at h1
        have h5 : Real.exp (z / 3) ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hlt h4.le (by norm_num)
        nlinarith [h5, h1, h2]
      rw [this, mul_zero]
    -- step 2: into the window
    have hstep2 : ∑ p ∈ S2.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (z / 3)), (1 : ℝ) / p * Rf p ≤
        ∑ p ∈ pw (Real.exp (w3U t z N 0)) (Real.exp (w3U t z N N)), (1 : ℝ) / p * Rf p := by
      rw [hU0, hUN]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpS, hpz⟩ := Finset.mem_filter.1 hp
        obtain ⟨_, hpp, hTp, _⟩ := Finset.mem_filter.1 hpS
        unfold pw
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(Nat.floor_lt (Real.exp_pos t).le).2 hTp,
          (Nat.le_floor_iff (Real.exp_pos _).le).2 hpz⟩, hpp⟩
      · intro p hp _
        have hp0 : (0 : ℝ) < p := by
          have := (mem_pw (Real.exp_pos t).le hp).1
          exact lt_trans (Real.exp_pos _) this
        exact mul_nonneg (by positivity) (hRnn p)
    -- step 3: partition
    have hstep3 := w3_partition (w3U t z N) hUmono Rf
      (fun i => w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1))) N (by
        intro i hi p hp
        obtain ⟨h1, h2, h3⟩ := mem_pw (Real.exp_pos _).le hp
        exact w3_inner3 ht (hUt i) (by have := hUz (i + 1) hi; linarith) hA2 hA2s le_rfl htho (by simpa using hy0s) hths p h3 h1 h2)
    -- step 4 (summation by parts)
    refine le_trans (hstep1.le.trans hstep2) (hstep3.trans ?_)
    refine Abel3.sbp_bound
      (fun i => ∑ p ∈ pw (Real.exp (w3U t z N i)) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p)
      (fun i => w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1))) Bd
      (fun i => A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) N ?_ hMB hBd hBN ?_
    · intro i
      show 0 ≤ ∑ p ∈ pw (Real.exp (w3U t z N i)) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p
      apply Finset.sum_nonneg
      intro p hp
      have hp0 : (0 : ℝ) < p := by
        have := (mem_pw (Real.exp_pos _).le hp).1
        exact lt_trans (Real.exp_pos _) this
      positivity
    · intro i hi
      have hc : ∑ j ∈ Finset.range (i + 1),
          (∑ p ∈ pw (Real.exp (w3U t z N j)) (Real.exp (w3U t z N (j + 1))), (1 : ℝ) / p) =
          ∑ p ∈ pw (Real.exp t) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p := by
        have := w3_cum_pw (w3U t z N) hUmono (i + 1) (fun p => (1 : ℝ) / p)
        rwa [hU0] at this
      refine le_trans (le_of_eq hc) ?_
      have := R1Log.lg_inv_upper (x := Real.exp t) (y := Real.exp (w3U t z N (i + 1))) (A1 := A1)
        (A2 := A2) (Real.one_lt_exp_iff.2 (by linarith)) (Real.exp_le_exp.2 (hUt _))
        (fun u hu _ => htho u hu)
      simpa [Real.log_exp] using this
  have hrw : (∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p) +
      ∑ p ∈ S2, (1 : ℝ) / p * ((∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q) + Rf p) =
      ((∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p) +
      ∑ p ∈ S2, (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ Real.exp z / p < 4 * (q : ℝ)), (1 : ℝ) / q) +
      ∑ p ∈ S2, (1 : ℝ) / p * Rf p := by
    rw [hsplit]; ring
  rw [hrw]
  linarith

theorem high_bound_sbp {t r a a' c bl bu A1 A2 A1p A2p A1i A2i A1s A2s sp si ss X Lq : ℝ}
    (N : ℕ) (hN : 0 < N) (D : ℕ → ℝ) (hDa : ∀ i < N, D (i + 1) ≤ D i) (hDN : D N = 0) (Tq : ℕ → ℝ)
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha4 : a' ≤ 4) (hc : 0 < c)
    (hrho : c / t ≤ Real.log 4 * w2rho t) (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp sp ≤ y → A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hsp : sp ≤ 20 * a - 7 / 5)
    (hthi : ∀ y : ℝ, Real.exp si ≤ y → A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (hsi : si ≤ 10 * a - 7 / 5)
    (hths : ∀ y : ℝ, Real.exp ss ≤ y → A1s * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2s * y)
    (hss : ss ≤ 20 * a / 3 - 7 / 5)
    (htho : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq)
    (hcell : ∀ i ∈ Finset.range N, t * w3Mfun3 A1 A2 (whC0 A1s A2s) (r * t) (w3U t (r * t) N i)
      (w3U t (r * t) N (i + 1)) ≤ D i)
    (hTq : ∀ i ∈ Finset.range N, A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) +
      (A2 - A1) / t ≤ Tq i) :
    w2D (r * t) t ≤
      (((A2p * bu + (A2p - A1p)) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20)) +
        ∑ i ∈ Finset.range N, (D i - D (i + 1)) * Tq i) / c - 1 := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hrt : 20 * a ≤ r * t := by
    have := mul_le_mul har ht (by norm_num) (by linarith); linarith
  have hz3 : 3 * t ≤ r * t := by nlinarith
  have hz4 : r * t ≤ 4 * t := by nlinarith
  have hδp : 0 ≤ A2p - A1p := wp_delta_nonneg hthp
  have hδi : 0 ≤ A2i - A1i := wp_delta_nonneg hthi
  have hδo : 0 ≤ A2 - A1 := wp_delta_nonneg htho
  have hA2p : 0 ≤ A2p := by
    have hy := Real.exp_pos sp
    have h1 := (hthp _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp sp) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hA2i : 0 ≤ A2i := by
    have hy := Real.exp_pos si
    have h1 := (hthi _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp si) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hA2s : 0 ≤ A2s := by
    have hy := Real.exp_pos ss
    have h1 := (hths _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp ss) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hBd' : ∀ i < N, D (i + 1) / t ≤ D i / t := fun i hi =>
    div_le_div_of_nonneg_right (hDa i hi) ht0.le
  have hBN' : D N / t = 0 := by rw [hDN]; simp
  have hMB' : ∀ i < N, w3Mfun3 A1 A2 (whC0 A1s A2s) (r * t) (w3U t (r * t) N i)
      (w3U t (r * t) N (i + 1)) ≤ D i / t := fun i hi => by
    rw [le_div_iff₀ ht0]
    have := hcell i (Finset.mem_range.2 hi)
    linarith
  have hH := w3_H_upper_sbp (A1 := A1) (A2 := A2) (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i)
    (A1s := A1s) (A2s := A2s) N hN (fun i => D i / t) hBd' hBN' hMB' (by linarith) hz3 hz4 hA2 hA2s
    (fun y hy => hthp y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
    (fun y hy => hthi y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
    (fun y hy => htho y (le_trans (Real.exp_le_exp.2 ht) hy))
    (fun y hy => hths y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp (r * t)) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp (r * t)) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho
  have h3 : H (Real.exp t) (Real.exp (r * t)) / (c / t) = t / c * H (Real.exp t) (Real.exp (r * t)) := by
    field_simp
  have h4 : t / c * H (Real.exp t) (Real.exp (r * t)) ≤
      t / c * (whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum := mid_sum (t := t) (r := r) (a := a) (a' := a') (bl := bl) (bu := bu) (A1 := A1) (A2 := A2)
    (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i) (X := X) (Lq := Lq) hbl hbu hbl1 hbu1 ht
    (by linarith) har hra ha4 hA2 hA2p hA2i hδp hδi hδo hX hL hLq
  have hthree : t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) ≤ ∑ i ∈ Finset.range N, (D i - D (i + 1)) * Tq i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := hTq i hi
    have h2 : 0 ≤ D i - D (i + 1) := by linarith [hDa i (Finset.mem_range.1 hi)]
    calc t * ((D i / t - D (i + 1) / t) *
          (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) =
        (D i - D (i + 1)) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  unfold w2D
  have e : t / c * (whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) =
      (t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) / c := by field_simp
  have h5 : (t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) / c ≤ _ :=
    div_le_div_of_nonneg_right (add_le_add hsum hthree) hc.le
  linarith

end
end T34

section T34b
namespace R1W

theorem node_bound3s (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) {a b v ep ei es : ℚ} {N : ℕ}
    (h : nodeOK3s a b v ep ei es N = true) {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r)
    (hrb : r ≤ b) : w2D (r * t) t ≤ (val3s a b ep ei es N : ℝ) := by
  simp only [nodeOK3s, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, ha3, hb4, hN, hX1, hv⟩, hp⟩, hpi⟩, hs⟩ := h
  obtain ⟨hep, hUp⟩ := hU2_of hlev hp
  obtain ⟨hei, hUi⟩ := hU2_of hlev hpi
  obtain ⟨hes, hUs⟩ := hU2_of hlev hs
  have hlv20 : lvOK2 20 e20 = true := by decide +kernel
  obtain ⟨he20, hU20⟩ := hU2_of hlev hlv20
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ha3' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
  have hb4' : (b : ℝ) ≤ 4 := by exact_mod_cast hb4
  have hX1' : (1 : ℝ) ≤ (Xq a b : ℝ) := by exact_mod_cast hX1
  have hlog := log_le_logUBq hX1'
  have hLq : 0 ≤ (logUBq (Xq a b) : ℝ) := le_trans (Real.log_nonneg hX1') hlog
  have hrho := hbr t ht
  have hNpos : 0 < N := hN
  have hsum : ∑ i ∈ Finset.range N, ((((bdLs a b es N).getD i 0 : ℚ) : ℝ) -
        (((bdLs a b es N).getD (i + 1) 0 : ℚ) : ℝ)) * ((tauQ b N i : ℚ) : ℝ) =
      (sbpCells a b es N : ℝ) := by
    unfold sbpCells sbpS
    rw [cellSum_cast]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hr3 : (3 : ℝ) ≤ r := le_trans ha3' har
  have hDa : ∀ i < N, (((bdLs a b es N).getD (i + 1) 0 : ℚ) : ℝ) ≤
      (((bdLs a b es N).getD i 0 : ℚ) : ℝ) := fun i hi => by
    exact_mod_cast bdLs_anti a b es N hi
  have hDN : (((bdLs a b es N).getD N 0 : ℚ) : ℝ) = 0 := by rw [bdLs_end]; simp
  have hcellD : ∀ i < N, t * w3Mfun3 (1 - 1 / (2 * 20)) (1 + (e20 : ℝ))
        (whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ))) (r * t)
        (w3U t (r * t) N i) (w3U t (r * t) N (i + 1)) ≤
      (((bdLs a b es N).getD i 0 : ℚ) : ℝ) := fun i hi =>
    (cell_node_s hN hlev hs ha3' hb4' ht har hrb i hi).trans (by exact_mod_cast bdLs_ge a b es N hi)
  have hmain := high_bound_sbp (t := t) (r := r) (a := a) (a' := b) (c := (77616 / 100000 : ℝ))
    (bl := (blQ : ℝ)) (bu := (buQ : ℝ)) (A1 := 1 - 1 / (2 * 20)) (A2 := 1 + (e20 : ℝ))
    (A1p := 1 - 1 / (2 * (20 * (a : ℝ) - 7 / 5))) (A2p := 1 + (ep : ℝ))
    (A1i := 1 - 1 / (2 * (10 * (a : ℝ) - 7 / 5))) (A2i := 1 + (ei : ℝ))
    (A1s := 1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (A2s := 1 + (es : ℝ))
    (sp := 20 * (a : ℝ) - 7 / 5) (si := 10 * (a : ℝ) - 7 / 5) (ss := 20 * (a : ℝ) / 3 - 7 / 5)
    (X := (Xq a b : ℝ)) (Lq := (logUBq (Xq a b) : ℝ)) N hN
    (fun i => (((bdLs a b es N).getD i 0 : ℚ) : ℝ)) hDa hDN (fun i => ((tauQ b N i : ℚ) : ℝ))
    (by simp only [blQ]; push_cast; linarith) (by simp only [buQ]; push_cast; linarith)
    (by simp only [blQ]; push_cast; norm_num) (by simp only [buQ]; push_cast; norm_num)
    ht ha3' har hrb hb4' (by norm_num) hrho (by simp only [e20]; norm_num)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUp y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 10 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUi y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) / 3 - 7 / 5) (by linarith) hy
        linarith, by
        have := hUs y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of hthL (s := 20) (by norm_num) hy
        linarith, by
        have := hU20 y (by simpa using hy)
        linarith⟩)
    (by simp only [Xq]; push_cast; exact le_refl _) hlog hLq
    (fun i hi => hcellD i (Finset.mem_range.1 hi))
    (fun i _ => tau_bound hN ht hr3 hrb i)
  refine le_of_le_of_eq hmain ?_
  rw [hsum]
  simp only [val3s, midVal, Xq, logUBq, e20, cQ, buQ, blQ]
  push_cast
  ring

end R1W

namespace R1W

def highChkS (G : ℚ) : List (ℚ × ℚ × ℚ × ℚ × ℕ) → ℚ → Bool
  | [], _ => true
  | (b, ep, ei, es, N) :: rest, a => nodeOK3s a b G ep ei es N && highChkS G rest b

theorem highChkS_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) (G : ℚ) :
    ∀ (nodes : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ), highChkS G nodes a = true →
      ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ (lastHS nodes a : ℝ) → nodes ≠ [] →
        (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ (G : ℝ)) ∧
        w2D (r * 20) 20 ≤ (G : ℝ) - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, r, _, _, hne => absurd rfl hne
  | (b, ep, ei, es, N) :: rest, a, h, r, har, hrl, _ => by
      simp only [highChkS, Bool.and_eq_true] at h
      obtain ⟨hn, hrest⟩ := h
      have hn' := hn
      simp only [nodeOK3s, Bool.and_eq_true, decide_eq_true_eq] at hn'
      obtain ⟨⟨⟨⟨hab, ha3, hb4, hN, hX1, hv⟩, _⟩, _⟩, _⟩ := hn'
      have hv' : (val3s a b ep ei es N : ℝ) + 1 / 10 ^ 7 ≤ (G : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 hv
        push_cast at this
        exact this
      have hk : 3 / 100 * Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 7 := by
        apply kappa_small
        have : (3 : ℝ) ≤ a := by exact_mod_cast ha3
        linarith
      by_cases hrb : r ≤ (b : ℝ)
      · refine ⟨fun t ht => ?_, ?_⟩
        · exact (node_bound3s hthL hbr hlev hn ht har hrb).trans (by linarith)
        · exact (node_bound3s hthL hbr hlev hn (le_refl (20 : ℝ)) har hrb).trans (by linarith)
      · have hrb' : (b : ℝ) ≤ r := (not_le.1 hrb).le
        cases rest with
        | nil =>
            exfalso
            simp only [lastHS] at hrl
            exact hrb hrl
        | cons n2 rest2 =>
            have := highChkS_ok hthL hbr hlev G (n2 :: rest2) b hrest r hrb'
              (by simpa only [lastHS] using hrl) (by simp)
            exact this

end R1W
end T34b
section T43
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

/-- exact four-layer decomposition for `x ≤ T^5`. -/
theorem wb_four_nested (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T ^ 5) :
    H T x = (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * ((∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ x / p < 4 * (q : ℝ)), (1 : ℝ) / q) +
         ∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ x / p), (1 : ℝ) / q *
            ((∑ s ∈ (Finset.Icc 2 ⌊x / p / q⌋₊).filter
              (fun s : ℕ => s.Prime ∧ q ≤ s ∧ x / p / q < 4 * (s : ℝ)), (1 : ℝ) / s) +
             ∑ s ∈ (Finset.Icc 2 ⌊x / p / q⌋₊).filter
              (fun s : ℕ => s.Prime ∧ q ≤ s ∧ (s : ℝ) * s ≤ x / p / q), (1 : ℝ) / s *
                ∑ u ∈ (Finset.Icc 2 ⌊x / p / q / s⌋₊).filter
                  (fun u : ℕ => u.Prime ∧ s ≤ u ∧ x / p / q / s < 4 * (u : ℝ)), (1 : ℝ) / u)) := by
  have hT0 : 0 < T := by linarith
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
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter]
      simp only [wb_half]
    · have hset2 : (Finset.Icc 2 ⌊x / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ ((q : ℝ) - 1 / 2) < (s : ℝ) ∧ (s : ℝ) * s ≤ x / p / q) =
          (Finset.Icc 2 ⌊x / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ q ≤ s ∧ (s : ℝ) * s ≤ x / p / q) := by
        ext s
        simp only [Finset.mem_filter]
        simp only [wb_half]
      rw [hset2]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨⟨hs2, _⟩, hsp, hqs, hss⟩ := hs
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hsp.pos
      have hxs : 0 ≤ x / p / q / s := div_nonneg hxq hs0.le
      congr 1
      rw [wb_decomp _ _ (by have : (2:ℝ) ≤ s := by exact_mod_cast hs2
                            linarith) hxs]
      have hemp : (Finset.Icc 2 ⌊x / p / q / s⌋₊).filter
          (fun u : ℕ => u.Prime ∧ ((s : ℝ) - 1 / 2) < (u : ℝ) ∧ (u : ℝ) * u ≤ x / p / q / s) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        rintro u _ ⟨_, hu, huu⟩
        have hsu : s ≤ u := (wb_half s u).1 hu
        have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
        have hqs' : (q : ℝ) ≤ s := by exact_mod_cast hqs
        have hsu' : (s : ℝ) ≤ u := by exact_mod_cast hsu
        have hps' : (p : ℝ) ≤ s := by linarith
        have hpu' : (p : ℝ) ≤ u := by linarith
        have hu0 : (0 : ℝ) < u := by linarith
        have h5 : (p : ℝ) * q * s * (u * u) ≤ x := by
          have h1 : (p : ℝ) * q * s * (u * u) ≤ p * q * s * (x / p / q / s) :=
            mul_le_mul_of_nonneg_left huu (by positivity)
          have e : (p : ℝ) * q * s * (x / p / q / s) = x := by field_simp
          linarith
        have h4 : T ^ 5 < (p : ℝ) ^ 5 := pow_lt_pow_left₀ hTp hT0.le (by norm_num)
        have h6 : (p : ℝ) * p * p * (p * p) ≤ p * q * s * (u * u) := by gcongr
        have e5 : (p : ℝ) ^ 5 = p * p * p * (p * p) := by ring
        linarith
      rw [hemp, Finset.sum_empty, add_zero]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter]
      simp only [wb_half]

theorem l4_inner {t A1 A2 y : ℝ} (s : ℕ) (ht : 0 < t) (hA2 : 0 ≤ A2) (hδ : 0 ≤ A2 - A1)
    (hs : Real.exp t < (s : ℝ))
    (hθ : ∀ u : ℝ, Real.exp t ≤ u → A1 * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2 * u) :
    ∑ u ∈ (Finset.Icc 2 ⌊y⌋₊).filter (fun u : ℕ => u.Prime ∧ s ≤ u ∧ y < 4 * (u : ℝ)),
      (1 : ℝ) / u ≤ whC0 A1 A2 / t := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ whC0 A1 A2 := by unfold whC0; positivity
  by_cases hne : ((Finset.Icc 2 ⌊y⌋₊).filter
      (fun u : ℕ => u.Prime ∧ s ≤ u ∧ y < 4 * (u : ℝ))).Nonempty
  · obtain ⟨u0, hu0⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu0
    obtain ⟨⟨_, hu0y⟩, _, hsu0, _⟩ := hu0
    have hsR : (s : ℝ) ≤ u0 := by exact_mod_cast hsu0
    have hy0 : (0 : ℝ) ≤ y := by
      by_contra h
      push Not at h
      rw [Nat.floor_of_nonpos h.le] at hu0y
      omega
    have hu0y' : (u0 : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hu0y
    have hyt : Real.exp t < y := by linarith
    have hy : 0 < y := lt_trans (Real.exp_pos t) hyt
    have hzt : t < Real.log y := by
      have := Real.log_lt_log (Real.exp_pos t) hyt
      rwa [Real.log_exp] at this
    have hmax0 : 0 < max t (Real.log y - Real.log 4) := lt_max_of_lt_left ht
    have hmaxz : max t (Real.log y - Real.log 4) ≤ Real.log y :=
      max_le hzt.le (by linarith)
    have hlow := wp_Hprimes_sub (t := t) (z := Real.log y) (A1 := A1) (A2 := A2) hmax0 hmaxz
      (fun u hu _ => hθ u ((Real.exp_le_exp.2 (le_max_left _ _)).trans hu))
      ((Finset.Icc 2 ⌊y⌋₊).filter (fun u : ℕ => u.Prime ∧ s ≤ u ∧ y < 4 * (u : ℝ)))
      (by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨_, hmy⟩, hmp, hsm, hy4⟩ := hm
        have hsmR : (s : ℝ) ≤ m := by exact_mod_cast hsm
        rw [Real.exp_log hy]
        exact ⟨hmp, hy4, (Nat.le_floor_iff hy0).1 hmy, by linarith⟩)
    refine hlow.trans ?_
    have hs0 : t ≤ max t (Real.log y - Real.log 4) := le_max_left _ _
    have hnum : A2 * (Real.log y - max t (Real.log y - Real.log 4)) + (A2 - A1) ≤ whC0 A1 A2 := by
      unfold whC0
      have : Real.log y - max t (Real.log y - Real.log 4) ≤ Real.log 4 := by
        have := le_max_right t (Real.log y - Real.log 4); linarith
      nlinarith
    have hn0 : 0 ≤ A2 * (Real.log y - max t (Real.log y - Real.log 4)) + (A2 - A1) := by
      have : 0 ≤ Real.log y - max t (Real.log y - Real.log 4) := by linarith
      positivity
    exact div_le_div₀ hc0 hnum ht hs0
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    positivity

theorem l4_chain {x : ℝ} {p q s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hss : (s : ℝ) * s ≤ x / p / q) : (p : ℝ) * q * (s * s) ≤ x := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  calc (p : ℝ) * q * (s * s) ≤ p * q * (x / p / q) := mul_le_mul_of_nonneg_left hss (by positivity)
    _ = x := by field_simp

theorem l4_sub_pw {t m : ℝ} {n : ℕ} (hn : n.Prime) (h1 : Real.exp t < (n : ℝ))
    (h2 : (n : ℝ) ≤ Real.exp m) : n ∈ pw (Real.exp t) (Real.exp m) := by
  unfold pw
  rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(Nat.floor_lt (Real.exp_pos t).le).2 h1, (Nat.le_floor_iff (Real.exp_pos _).le).2 h2⟩, hn⟩

def L4U (x : ℝ) (p q s : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x / p / q / s⌋₊).filter (fun u : ℕ => u.Prime ∧ s ≤ u ∧ x / p / q / s < 4 * (u : ℝ))
def L4S (x : ℝ) (p q : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x / p / q⌋₊).filter (fun s : ℕ => s.Prime ∧ q ≤ s ∧ (s : ℝ) * s ≤ x / p / q)
def L4Q (x : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x / p⌋₊).filter (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ x / p)
def L4P (T x : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x)
def L4sum (T x : ℝ) : ℝ :=
  ∑ p ∈ L4P T x, (1 : ℝ) / p * ∑ q ∈ L4Q x p, (1 : ℝ) / q *
    ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u

theorem l4_bound {t z A1 A2 : ℝ} (ht : 0 < t) (h4 : 4 * t ≤ z) (hA2 : 0 ≤ A2) (hδ : 0 ≤ A2 - A1)
    (htho : ∀ u : ℝ, Real.exp t ≤ u → A1 * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2 * u) :
    L4sum (Real.exp t) (Real.exp z) ≤ whC0 A1 A2 / t *
      ((A2 * (z / 4 - t) + (A2 - A1)) / t) * ((A2 * ((z - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((z - 2 * t) / 2 - t) + (A2 - A1)) / t) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ whC0 A1 A2 := by unfold whC0; positivity
  set x := Real.exp z with hxdef
  set K := whC0 A1 A2 / t with hKdef
  have hK : 0 ≤ K := by positivity
  have hx0 : 0 < x := Real.exp_pos z
  have hxt : Real.exp t * Real.exp t ≤ x := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set m1 := z / 4 with hm1
  set m2 := (z - t) / 3 with hm2
  set m3 := (z - 2 * t) / 2 with hm3
  set T1 := (A2 * (m1 - t) + (A2 - A1)) / t with hT1
  set T2 := (A2 * (m2 - t) + (A2 - A1)) / t with hT2
  set T3 := (A2 * (m3 - t) + (A2 - A1)) / t with hT3
  have hT1n : 0 ≤ T1 := by
    have : 0 ≤ m1 - t := by rw [hm1]; linarith
    rw [hT1]; positivity
  have hT2n : 0 ≤ T2 := by
    have : 0 ≤ m2 - t := by rw [hm2]; linarith
    rw [hT2]; positivity
  have hT3n : 0 ≤ T3 := by
    have : 0 ≤ m3 - t := by rw [hm3]; linarith
    rw [hT3]; positivity
  have hpw1 : ∑ p ∈ pw (Real.exp t) (Real.exp m1), (1 : ℝ) / p ≤ T1 :=
    wp_tail_upper ht (by rw [hm1]; linarith) (fun u hu _ => htho u hu)
  have hpw2 : ∑ p ∈ pw (Real.exp t) (Real.exp m2), (1 : ℝ) / p ≤ T2 :=
    wp_tail_upper ht (by rw [hm2]; linarith) (fun u hu _ => htho u hu)
  have hpw3 : ∑ p ∈ pw (Real.exp t) (Real.exp m3), (1 : ℝ) / p ≤ T3 :=
    wp_tail_upper ht (by rw [hm3]; linarith) (fun u hu _ => htho u hu)
  -- u-level
  have hRu : ∀ p q s : ℕ, Real.exp t < (s : ℝ) → ∑ u ∈ L4U x p q s, (1 : ℝ) / u ≤ K := by
    intro p q s hs
    exact l4_inner (y := x / p / q / s) s ht hA2 hδ hs htho
  have hRu0 : ∀ p q s : ℕ, 0 ≤ ∑ u ∈ L4U x p q s, (1 : ℝ) / u := fun p q s =>
    Finset.sum_nonneg (fun u _ => by positivity)
  -- s-level
  have hRs : ∀ p q : ℕ, Real.exp t < (p : ℝ) → p ≤ q →
      ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u ≤ K * T3 := by
    intro p q hp hpq
    have hpR : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have hp0 : 0 < p := by
      have : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hp
      exact_mod_cast this
    have hq0 : 0 < q := by omega
    have hmem : ∀ s ∈ L4S x p q, s ∈ pw (Real.exp t) (Real.exp m3) ∧ Real.exp t < (s : ℝ) := by
      intro s hs
      simp only [L4S, Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨_, hsp, hqs, hss⟩ := hs
      have hqsR : (q : ℝ) ≤ s := by exact_mod_cast hqs
      have hts : Real.exp t < (s : ℝ) := by linarith
      refine ⟨l4_sub_pw hsp hts ?_, hts⟩
      by_contra hcon
      push Not at hcon
      have hch := l4_chain (x := x) hp0 hq0 hss
      have h1 : Real.exp m3 * Real.exp m3 < (s : ℝ) * s := mul_self_lt_mul_self (Real.exp_pos _).le hcon
      have hpq2 : Real.exp t * Real.exp t ≤ (p : ℝ) * q :=
        mul_le_mul hp.le (by linarith) (Real.exp_pos t).le (by linarith)
      have e : x = Real.exp m3 * Real.exp m3 * (Real.exp t * Real.exp t) := by
        rw [hxdef]; simp only [← Real.exp_add]; congr 1; rw [hm3]; ring
      have h2 : Real.exp m3 * Real.exp m3 * (Real.exp t * Real.exp t) <
          (s : ℝ) * s * (Real.exp t * Real.exp t) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have h3 : (s : ℝ) * s * (Real.exp t * Real.exp t) ≤ (s : ℝ) * s * (p * q) :=
        mul_le_mul_of_nonneg_left hpq2 (by positivity)
      nlinarith
    calc ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u
        ≤ ∑ s ∈ L4S x p q, (1 : ℝ) / s * K := by
          apply Finset.sum_le_sum
          intro s hs
          exact mul_le_mul_of_nonneg_left (hRu p q s (hmem s hs).2) (by positivity)
      _ ≤ ∑ s ∈ pw (Real.exp t) (Real.exp m3), (1 : ℝ) / s * K := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro s hs; exact (hmem s hs).1
          · intro s _ _; positivity
      _ = (∑ s ∈ pw (Real.exp t) (Real.exp m3), (1 : ℝ) / s) * K := by rw [Finset.sum_mul]
      _ ≤ T3 * K := mul_le_mul_of_nonneg_right hpw3 hK
      _ = K * T3 := by ring
  have hRs0 : ∀ p q : ℕ, 0 ≤ ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u :=
    fun p q => Finset.sum_nonneg (fun s _ => mul_nonneg (by positivity) (hRu0 p q s))
  -- chain facts
  have hS_empty : ∀ p q : ℕ, 0 < p → 0 < q → ¬ ((p : ℝ) * q * q * q ≤ x) → L4S x p q = ∅ := by
    intro p q hp0 hq0 hn
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    simp only [L4S, Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨_, hsp, hqs, hss⟩ := hs
    have hch := l4_chain (x := x) hp0 hq0 hss
    have hqsR : (q : ℝ) ≤ s := by exact_mod_cast hqs
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
    apply hn
    have : (p : ℝ) * q * (q * q) ≤ p * q * (s * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hqsR hqsR hq'.le (by linarith)) (by positivity)
    nlinarith
  -- q-level
  have hRq : ∀ p : ℕ, Real.exp t < (p : ℝ) →
      ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u
        ≤ K * T3 * T2 := by
    intro p hp
    have hp0 : 0 < p := by
      have : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hp
      exact_mod_cast this
    have hfilt : ∑ q ∈ (L4Q x p).filter (fun q : ℕ => (p : ℝ) * q * q * q ≤ x),
        (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u =
        ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u := by
      apply Finset.sum_filter_of_ne
      intro q hq hne
      by_contra hcon
      apply hne
      simp only [L4Q, Finset.mem_filter, Finset.mem_Icc] at hq
      have hq0 : 0 < q := by omega
      rw [hS_empty p q hp0 hq0 hcon]
      simp
    rw [← hfilt]
    have hmem : ∀ q ∈ (L4Q x p).filter (fun q : ℕ => (p : ℝ) * q * q * q ≤ x),
        q ∈ pw (Real.exp t) (Real.exp m2) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      simp only [L4Q, Finset.mem_filter, Finset.mem_Icc] at hq1
      obtain ⟨_, hqp, hpq, _⟩ := hq1
      have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
      have htq : Real.exp t < (q : ℝ) := by linarith
      refine l4_sub_pw hqp htq ?_
      by_contra hcon
      push Not at hcon
      have h0 := mul_self_lt_mul_self (Real.exp_pos m2).le hcon
      have h1 : Real.exp m2 * Real.exp m2 * Real.exp m2 < (q : ℝ) * q * q :=
        mul_lt_mul h0 hcon.le (Real.exp_pos m2) (by positivity)
      have e : x = Real.exp t * (Real.exp m2 * Real.exp m2 * Real.exp m2) := by
        rw [hxdef]; simp only [← Real.exp_add]; congr 1; rw [hm2]; ring
      have hqq : 0 ≤ (q : ℝ) * q * q := by positivity
      have h2 : Real.exp t * (Real.exp m2 * Real.exp m2 * Real.exp m2) <
          Real.exp t * ((q : ℝ) * q * q) := mul_lt_mul_of_pos_left h1 (Real.exp_pos t)
      have h3 : Real.exp t * ((q : ℝ) * q * q) ≤ p * ((q : ℝ) * q * q) :=
        mul_le_mul_of_nonneg_right hp.le hqq
      nlinarith
    calc ∑ q ∈ (L4Q x p).filter (fun q : ℕ => (p : ℝ) * q * q * q ≤ x),
          (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u
        ≤ ∑ q ∈ (L4Q x p).filter (fun q : ℕ => (p : ℝ) * q * q * q ≤ x), (1 : ℝ) / q * (K * T3) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq1 := (Finset.mem_filter.1 hq).1
          simp only [L4Q, Finset.mem_filter, Finset.mem_Icc] at hq1
          exact mul_le_mul_of_nonneg_left (hRs p q hp hq1.2.2.1) (by positivity)
      _ ≤ ∑ q ∈ pw (Real.exp t) (Real.exp m2), (1 : ℝ) / q * (K * T3) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact hmem
          · intro q _ _; positivity
      _ = (∑ q ∈ pw (Real.exp t) (Real.exp m2), (1 : ℝ) / q) * (K * T3) := by rw [Finset.sum_mul]
      _ ≤ T2 * (K * T3) := mul_le_mul_of_nonneg_right hpw2 (by positivity)
      _ = K * T3 * T2 := by ring
  have hRq0 : ∀ p : ℕ, 0 ≤ ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s *
      ∑ u ∈ L4U x p q s, (1 : ℝ) / u :=
    fun p => Finset.sum_nonneg (fun q _ => mul_nonneg (by positivity) (hRs0 p q))
  -- p-level
  unfold L4sum
  have hfilt : ∑ p ∈ (L4P (Real.exp t) x).filter (fun p : ℕ => (p : ℝ) * p * p * p ≤ x),
      (1 : ℝ) / p * ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s *
        ∑ u ∈ L4U x p q s, (1 : ℝ) / u =
      ∑ p ∈ L4P (Real.exp t) x, (1 : ℝ) / p * ∑ q ∈ L4Q x p, (1 : ℝ) / q *
        ∑ s ∈ L4S x p q, (1 : ℝ) / s * ∑ u ∈ L4U x p q s, (1 : ℝ) / u := by
    apply Finset.sum_filter_of_ne
    intro p hp hne
    by_contra hcon
    apply hne
    simp only [L4P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp0 : 0 < p := by omega
    have : ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s *
        ∑ u ∈ L4U x p q s, (1 : ℝ) / u = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      simp only [L4Q, Finset.mem_filter, Finset.mem_Icc] at hq
      obtain ⟨⟨hq2, _⟩, hqp, hpq, _⟩ := hq
      have hq0 : 0 < q := by omega
      have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
      have hemp : L4S x p q = ∅ := by
        apply hS_empty p q hp0 hq0
        intro hcc
        apply hcon
        have : (p : ℝ) * p * p * p ≤ p * q * q * q := by gcongr
        linarith
      rw [hemp]; simp
    rw [this, mul_zero]
  rw [← hfilt]
  have hmem : ∀ p ∈ (L4P (Real.exp t) x).filter (fun p : ℕ => (p : ℝ) * p * p * p ≤ x),
      p ∈ pw (Real.exp t) (Real.exp m1) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    simp only [L4P, Finset.mem_filter, Finset.mem_Icc] at hp1
    obtain ⟨_, hpp, htp, _⟩ := hp1
    refine l4_sub_pw hpp htp ?_
    by_contra hcon
    push Not at hcon
    have h1 : Real.exp m1 * Real.exp m1 < (p : ℝ) * p := mul_self_lt_mul_self (Real.exp_pos _).le hcon
    have h1' : Real.exp m1 * Real.exp m1 * (Real.exp m1 * Real.exp m1) < (p : ℝ) * p * (p * p) :=
      mul_self_lt_mul_self (by positivity) h1
    have e : x = Real.exp m1 * Real.exp m1 * (Real.exp m1 * Real.exp m1) := by
      rw [hxdef]; simp only [← Real.exp_add]; congr 1; rw [hm1]; ring
    linarith
  calc ∑ p ∈ (L4P (Real.exp t) x).filter (fun p : ℕ => (p : ℝ) * p * p * p ≤ x),
        (1 : ℝ) / p * ∑ q ∈ L4Q x p, (1 : ℝ) / q * ∑ s ∈ L4S x p q, (1 : ℝ) / s *
          ∑ u ∈ L4U x p q s, (1 : ℝ) / u
      ≤ ∑ p ∈ (L4P (Real.exp t) x).filter (fun p : ℕ => (p : ℝ) * p * p * p ≤ x),
        (1 : ℝ) / p * (K * T3 * T2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp1 := (Finset.mem_filter.1 hp).1
        simp only [L4P, Finset.mem_filter, Finset.mem_Icc] at hp1
        exact mul_le_mul_of_nonneg_left (hRq p hp1.2.2.1) (by positivity)
    _ ≤ ∑ p ∈ pw (Real.exp t) (Real.exp m1), (1 : ℝ) / p * (K * T3 * T2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact hmem
        · intro p _ _; positivity
    _ = (∑ p ∈ pw (Real.exp t) (Real.exp m1), (1 : ℝ) / p) * (K * T3 * T2) := by rw [Finset.sum_mul]
    _ ≤ T1 * (K * T3 * T2) := mul_le_mul_of_nonneg_right hpw1 (by positivity)
    _ = K * T1 * T2 * T3 := by ring

theorem wb_four_split (T x : ℝ) (hT : 1 ≤ T) (hx : 0 ≤ x) (hxT : x ≤ T ^ 5) :
    H T x = ((∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ x < 4 * (p : ℝ)),
        (1 : ℝ) / p) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ x / p < 4 * (q : ℝ)), (1 : ℝ) / q) +
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ T < (p : ℝ) ∧ (p : ℝ) * p ≤ x),
        (1 : ℝ) / p * ∑ q ∈ (Finset.Icc 2 ⌊x / p⌋₊).filter
          (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ x / p), (1 : ℝ) / q *
            ∑ s ∈ (Finset.Icc 2 ⌊x / p / q⌋₊).filter
              (fun s : ℕ => s.Prime ∧ q ≤ s ∧ x / p / q < 4 * (s : ℝ)), (1 : ℝ) / s +
      L4sum T x := by
  rw [wb_four_nested T x hT hx hxT]
  simp only [L4sum, L4P, L4Q, L4S, L4U, mul_add, Finset.sum_add_distrib]
  ring

theorem w3_H_upper4s {t z A1 A2 A1p A2p A1i A2i A1s A2s : ℝ} (N : ℕ) (hN : 0 < N) (Bd : ℕ → ℝ)
    (hBd : ∀ i < N, Bd (i + 1) ≤ Bd i) (hBN : Bd N = 0)
    (hMB : ∀ i < N, w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1)) ≤ Bd i)
    (ht : 3 ≤ t)
    (hz4 : 4 * t ≤ z) (hz5 : z ≤ 5 * t) (hA2 : 0 ≤ A2) (hA2s : 0 ≤ A2s)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hthi : ∀ y : ℝ, Real.exp (z / 2 - Real.log 4) ≤ y →
      A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (htho : ∀ y : ℝ, Real.exp t ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hths : ∀ y : ℝ, Real.exp (z / 3 - Real.log 4) ≤ y →
      A1s * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2s * y) :
    H (Real.exp t) (Real.exp z) ≤ whBup3 A1 A2 A1p A2p A1i A2i t z +
      ∑ i ∈ Finset.range N, (Bd i - Bd (i + 1)) *
        (A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) +
      whC0 A1 A2 / t *
      ((A2 * (z / 4 - t) + (A2 - A1)) / t) * ((A2 * ((z - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((z - 2 * t) / 2 - t) + (A2 - A1)) / t) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hδ : 0 ≤ A2 - A1 := wp_delta_nonneg htho
  have hδs : 0 ≤ A2s - A1s := wp_delta_nonneg hths
  have hc0 : 0 ≤ whC0 A1s A2s := by unfold whC0; positivity
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hz3 : 3 * t ≤ z := by linarith
  have hexp5 : Real.exp z ≤ Real.exp t ^ 5 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hz9 : 9 ≤ z := by linarith
  have hzb : 3 * Real.log 4 < z := by linarith
  have hy0s : Real.exp (z / 3 - Real.log 4) ≤ Real.exp (z / 3) / 4 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [wb_four_split _ _ hT1 (Real.exp_pos z).le hexp5]
  have hL4 := l4_bound (t := t) (z := z) (A1 := A1) (A2 := A2) (by linarith) hz4 hA2 hδ htho
  have h12 := w3_part12_3 ht (by linarith : 2 * t ≤ z) hA2 hthp hthi htho
  set S2 := (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z) with hS2
  set Rf : ℕ → ℝ := fun p => ∑ q ∈ (Finset.Icc 2 ⌊Real.exp z / p⌋₊).filter
      (fun q : ℕ => q.Prime ∧ p ≤ q ∧ (q : ℝ) * q ≤ Real.exp z / p), (1 : ℝ) / q *
        ∑ s ∈ (Finset.Icc 2 ⌊Real.exp z / p / q⌋₊).filter
          (fun s : ℕ => s.Prime ∧ q ≤ s ∧ Real.exp z / p / q < 4 * (s : ℝ)), (1 : ℝ) / s with hRf
  have hR : ∑ p ∈ S2, (1 : ℝ) / p * Rf p ≤ ∑ i ∈ Finset.range N, (Bd i - Bd (i + 1)) *
        (A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hzt : 0 ≤ z / 3 - t := by linarith
    have hUmono : Monotone (w3U t z N) := by
      intro i j hij
      unfold w3U
      have : (i : ℝ) / N ≤ j / N := div_le_div_of_nonneg_right (by exact_mod_cast hij) hNpos.le
      have := mul_le_mul_of_nonneg_left this hzt
      linarith
    have hU0 : w3U t z N 0 = t := by simp [w3U]
    have hUN : w3U t z N N = z / 3 := by
      unfold w3U; field_simp; ring
    have hUt : ∀ i, t ≤ w3U t z N i := fun i => by have := hUmono (Nat.zero_le i); rw [hU0] at this; exact this
    have hUz : ∀ i, i ≤ N → w3U t z N i ≤ z / 3 := fun i hi => by
      rw [← hUN]; exact hUmono hi
    have hRnn : ∀ p : ℕ, 0 ≤ Rf p := by
      intro p
      simp only [hRf]
      apply Finset.sum_nonneg
      intro q _
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro s _
      positivity
    -- step 1: restrict to p ≤ exp (z/3)
    have hstep1 : ∑ p ∈ S2, (1 : ℝ) / p * Rf p =
        ∑ p ∈ S2.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (z / 3)), (1 : ℝ) / p * Rf p := by
      symm
      apply Finset.sum_filter_of_ne
      intro p hp hne
      by_contra hlt
      push Not at hlt
      apply hne
      have : Rf p = 0 := by
        simp only [hRf]
        apply Finset.sum_eq_zero
        intro q hq
        exfalso
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        obtain ⟨_, hqp, hpq, hqq⟩ := hq
        obtain ⟨_, hpp, hTp, _⟩ := Finset.mem_filter.1 hp
        have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hTp
        have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
        have h1 : (q : ℝ) * q * p ≤ Real.exp z := by
          rw [le_div_iff₀ hp0] at hqq; exact hqq
        have h2 : (p : ℝ) * p * p ≤ q * q * p := by
          have := mul_le_mul hpqR hpqR hp0.le (by linarith)
          exact mul_le_mul_of_nonneg_right this hp0.le
        have h3 : Real.exp z = Real.exp (z / 3) * Real.exp (z / 3) * Real.exp (z / 3) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have h4 := Real.exp_pos (z / 3)
        rw [h3] at h1
        have h5 : Real.exp (z / 3) ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hlt h4.le (by norm_num)
        nlinarith [h5, h1, h2]
      rw [this, mul_zero]
    -- step 2: into the window
    have hstep2 : ∑ p ∈ S2.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (z / 3)), (1 : ℝ) / p * Rf p ≤
        ∑ p ∈ pw (Real.exp (w3U t z N 0)) (Real.exp (w3U t z N N)), (1 : ℝ) / p * Rf p := by
      rw [hU0, hUN]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpS, hpz⟩ := Finset.mem_filter.1 hp
        obtain ⟨_, hpp, hTp, _⟩ := Finset.mem_filter.1 hpS
        unfold pw
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(Nat.floor_lt (Real.exp_pos t).le).2 hTp,
          (Nat.le_floor_iff (Real.exp_pos _).le).2 hpz⟩, hpp⟩
      · intro p hp _
        have hp0 : (0 : ℝ) < p := by
          have := (mem_pw (Real.exp_pos t).le hp).1
          exact lt_trans (Real.exp_pos _) this
        exact mul_nonneg (by positivity) (hRnn p)
    -- step 3: partition
    have hstep3 := w3_partition (w3U t z N) hUmono Rf
      (fun i => w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1))) N (by
        intro i hi p hp
        obtain ⟨h1, h2, h3⟩ := mem_pw (Real.exp_pos _).le hp
        exact w3_inner3 ht (hUt i) (by have := hUz (i + 1) hi; linarith) hA2 hA2s le_rfl htho (by simpa using hy0s) hths p h3 h1 h2)
    -- step 4 (summation by parts)
    refine le_trans (hstep1.le.trans hstep2) (hstep3.trans ?_)
    refine Abel3.sbp_bound
      (fun i => ∑ p ∈ pw (Real.exp (w3U t z N i)) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p)
      (fun i => w3Mfun3 A1 A2 (whC0 A1s A2s) z (w3U t z N i) (w3U t z N (i + 1))) Bd
      (fun i => A2 * (Real.log (w3U t z N (i + 1)) - Real.log t) + (A2 - A1) / t) N ?_ hMB hBd hBN ?_
    · intro i
      show 0 ≤ ∑ p ∈ pw (Real.exp (w3U t z N i)) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p
      apply Finset.sum_nonneg
      intro p hp
      have hp0 : (0 : ℝ) < p := by
        have := (mem_pw (Real.exp_pos _).le hp).1
        exact lt_trans (Real.exp_pos _) this
      positivity
    · intro i hi
      have hc : ∑ j ∈ Finset.range (i + 1),
          (∑ p ∈ pw (Real.exp (w3U t z N j)) (Real.exp (w3U t z N (j + 1))), (1 : ℝ) / p) =
          ∑ p ∈ pw (Real.exp t) (Real.exp (w3U t z N (i + 1))), (1 : ℝ) / p := by
        have := w3_cum_pw (w3U t z N) hUmono (i + 1) (fun p => (1 : ℝ) / p)
        rwa [hU0] at this
      refine le_trans (le_of_eq hc) ?_
      have := R1Log.lg_inv_upper (x := Real.exp t) (y := Real.exp (w3U t z N (i + 1))) (A1 := A1)
        (A2 := A2) (Real.one_lt_exp_iff.2 (by linarith)) (Real.exp_le_exp.2 (hUt _))
        (fun u hu _ => htho u hu)
      simpa [Real.log_exp] using this
  linarith [h12, hR, hL4]
end
end T43
section T43b
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem lam_le4 {t r a' b bl bu X : ℝ} (ht : 20 ≤ t) (hr : 2 ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 21 / 5)
    (hbl : bl ≤ b) (hbu : b ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) :
    (r * t / 2 * (r * t - b - t)) / ((r * t - b - r * t / 2) * t) ≤ X := by
  have hb0 : 0 < b := by linarith
  have hD : 0 < (r * t - b - r * t / 2) * t := by
    apply mul_pos _ (by linarith); nlinarith
  have hD2 : 0 < r * t / 2 - b := by nlinarith
  have h10 : 0 < 10 * r - b := by linarith
  have h10' : 0 < 10 * a' - b := by linarith
  have h10'' : 0 < 10 * a' - bu := by linarith
  -- step 1
  have s1 : (r * t / 2 * (r * t - b - t)) / ((r * t - b - r * t / 2) * t) ≤
      r / 2 * (20 * (r - 1) - b) / (10 * r - b) := by
    rw [div_le_div_iff₀ hD h10]
    have e : r / 2 * (20 * (r - 1) - b) * ((r * t - b - r * t / 2) * t) -
        r * t / 2 * (r * t - b - t) * (10 * r - b) =
        t * (r / 2) * b * (r / 2 - 1) * (t - 20) := by ring
    have : 0 ≤ t * (r / 2) * b * (r / 2 - 1) * (t - 20) := by
      have : 0 ≤ r / 2 - 1 := by linarith
      have : 0 ≤ t - 20 := by linarith
      positivity
    linarith
  -- step 2
  have s2 : r / 2 * (20 * (r - 1) - b) / (10 * r - b) ≤
      a' / 2 * (20 * a' - 20 - b) / (10 * a' - b) := by
    rw [div_le_div_iff₀ h10 h10']
    have e : a' / 2 * (20 * a' - 20 - b) * (10 * r - b) - r / 2 * (20 * (r - 1) - b) * (10 * a' - b) =
        (a' - r) / 2 * (200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2) := by ring
    have hQ : 0 ≤ 200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2 := by nlinarith
    have : 0 ≤ (a' - r) / 2 * (200 * a' * r - 20 * b * (a' + r) + 20 * b + b ^ 2) :=
      mul_nonneg (by linarith) hQ
    linarith
  -- step 3
  have s3 : a' / 2 * (20 * a' - 20 - b) / (10 * a' - b) ≤
      a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) := by
    apply div_le_div₀ (by nlinarith) (by nlinarith) h10'' (by linarith)
  linarith

theorem mid_sum4 {t r a a' bl bu A1 A2 A1p A2p A1i A2i X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 21 / 5)
    (hA2 : 0 ≤ A2) (hA2p : 0 ≤ A2p) (hA2i : 0 ≤ A2i) (hδp : 0 ≤ A2p - A1p) (hδi : 0 ≤ A2i - A1i)
    (hδo : 0 ≤ A2 - A1)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq) :
    t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) ≤
      (A2p * bu + (A2p - A1p)) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20) := by
  set b := Real.log 4 with hbdef
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hzb : 0 < z - b := by nlinarith
  have hc1 : 0 ≤ A2p * b + (A2p - A1p) := by positivity
  have hc2 : 0 ≤ A2i * b + (A2i - A1i) := by positivity
  have hc1' : A2p * b + (A2p - A1p) ≤ A2p * bu + (A2p - A1p) := by nlinarith
  have hc2' : A2i * b + (A2i - A1i) ≤ A2i * bu + (A2i - A1i) := by nlinarith
  have hP0 : 0 < a - bu / 20 := by linarith
  have hQ0 : 0 < 20 * (a - 1) - bu := by linarith
  -- t / (z - b) ≤ 1 / P0
  have htz : t / (z - b) ≤ 1 / (a - bu / 20) := by
    rw [div_le_div_iff₀ hzb hP0]
    have : t * (a - bu / 20) ≤ 1 * (z - b) := by
      rw [hz]; nlinarith
    linarith
  have hQ : 20 * (a - 1) - bu ≤ z - b - t := by
    have i1 : 0 ≤ (r - a) * t := mul_nonneg (by linarith) ht0.le
    have i2 : 0 ≤ (a - 1) * (t - 20) := mul_nonneg (by linarith) (by linarith)
    have e : z - b - t = (r - a) * t + (a - 1) * (t - 20) + 20 * (a - 1) - b := by rw [hz]; ring
    linarith
  have hzbt : 0 < z - b - t := by linarith
  have hlogle : Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t)) ≤ Lq := by
    have h1 : 0 < z / 2 * (z - b - t) := mul_pos (by nlinarith) hzbt
    have h2 : 0 < (z - b - z / 2) * t := mul_pos (by nlinarith) ht0
    have hpos : 0 < z / 2 * (z - b - t) / ((z - b - z / 2) * t) := div_pos h1 h2
    have hle : z / 2 * (z - b - t) / ((z - b - z / 2) * t) ≤ X :=
      lam_le4 (t := t) (r := r) (a' := a') (b := b) (bl := bl) (bu := bu) (X := X)
        ht hr2 hra ha3 hbl hbu hbl1 hbu1 hX
    exact (Real.log_le_log hpos hle).trans hL
  have e1 : t * (whC0 A1p A2p / (z - b)) = (A2p * b + (A2p - A1p)) * (t / (z - b)) := by
    simp only [whC0, ← hbdef]; ring
  have T1 : t * (whC0 A1p A2p / (z - b)) ≤ (A2p * bu + (A2p - A1p)) / (a - bu / 20) := by
    rw [e1]
    calc _ ≤ (A2p * bu + (A2p - A1p)) * (t / (z - b)) :=
          mul_le_mul_of_nonneg_right hc1' (div_nonneg ht0.le hzb.le)
      _ ≤ (A2p * bu + (A2p - A1p)) * (1 / (a - bu / 20)) :=
          mul_le_mul_of_nonneg_left htz (by linarith)
      _ = _ := by ring
  have T2 : t * ((A2 - A1) * (whC0 A1i A2i / (t * (z - b - t)))) ≤
      (A2 - A1) * (A2i * bu + (A2i - A1i)) / (20 * (a - 1) - bu) := by
    have e2 : t * ((A2 - A1) * (whC0 A1i A2i / (t * (z - b - t)))) =
        (A2 - A1) * (A2i * b + (A2i - A1i)) / (z - b - t) := by
      simp only [whC0, ← hbdef]; field_simp
    rw [e2]
    calc (A2 - A1) * (A2i * b + (A2i - A1i)) / (z - b - t)
        ≤ (A2 - A1) * (A2i * bu + (A2i - A1i)) / (z - b - t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc2' hδo) hzbt.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hδo (by linarith)) hQ0 hQ
  have T3 : t * (A2 * (whC0 A1i A2i / (z - b)) *
      Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t))) ≤
      A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20) := by
    have e3 : t * (A2 * (whC0 A1i A2i / (z - b)) *
        Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t))) =
        (A2 * (A2i * b + (A2i - A1i)) * (t / (z - b))) *
          Real.log (z / 2 * (z - b - t) / ((z - b - z / 2) * t)) := by
      simp only [whC0, ← hbdef]; ring
    rw [e3]
    have hnn : 0 ≤ A2 * (A2i * b + (A2i - A1i)) * (t / (z - b)) :=
      mul_nonneg (mul_nonneg hA2 hc2) (div_nonneg ht0.le hzb.le)
    calc _ ≤ (A2 * (A2i * b + (A2i - A1i)) * (t / (z - b))) * Lq :=
          mul_le_mul_of_nonneg_left hlogle hnn
      _ ≤ (A2 * (A2i * bu + (A2i - A1i)) * (1 / (a - bu / 20))) * Lq := by
          apply mul_le_mul_of_nonneg_right _ hLq
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc2' hA2) htz (div_nonneg ht0.le hzb.le)
            (mul_nonneg hA2 (by linarith))
      _ = _ := by ring
  unfold whBup3; rw [mul_add]; linarith

theorem cell_Q4 {t r a a' k k' b bl bu : ℝ} (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a')
    (ha4 : a' ≤ 21 / 5) (hk0 : 0 ≤ k) (hkk : k ≤ k') (hk1 : k' ≤ 1)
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

theorem cell_M4 {t r a a' k k' bl bu A1 A2 c0 c0u eps Lq X : ℝ}
    (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha4 : a' ≤ 21 / 5)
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
  have hQc := cell_Q4 (t := t) (r := r) (a := a) (a' := a') (k := k) (k' := k') (b := Real.log 4)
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
end T43b
section T43c
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem high_bound4 {t r a a' c bl bu A1 A2 A1p A2p A1i A2i A1s A2s sp si ss X Lq : ℝ}
    (N : ℕ) (hN : 0 < N) (D : ℕ → ℝ) (hDa : ∀ i < N, D (i + 1) ≤ D i) (hDN : D N = 0) (Tq : ℕ → ℝ)
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 3 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha4 : a' ≤ 21 / 5) (h4r : 4 ≤ r) (hc : 0 < c)
    (hrho : c / t ≤ Real.log 4 * w2rho t) (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp sp ≤ y → A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hsp : sp ≤ 20 * a - 7 / 5)
    (hthi : ∀ y : ℝ, Real.exp si ≤ y → A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (hsi : si ≤ 10 * a - 7 / 5)
    (hths : ∀ y : ℝ, Real.exp ss ≤ y → A1s * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2s * y)
    (hss : ss ≤ 20 * a / 3 - 7 / 5)
    (htho : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq)
    (hcell : ∀ i ∈ Finset.range N, t * w3Mfun3 A1 A2 (whC0 A1s A2s) (r * t) (w3U t (r * t) N i)
      (w3U t (r * t) N (i + 1)) ≤ D i)
    {L4c : ℝ}
    (hL4 : t * (whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) * ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t)) ≤ L4c)
    (hTq : ∀ i ∈ Finset.range N, A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) +
      (A2 - A1) / t ≤ Tq i) :
    w2D (r * t) t ≤
      (((A2p * bu + (A2p - A1p)) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20)) +
        ∑ i ∈ Finset.range N, (D i - D (i + 1)) * Tq i + L4c) / c - 1 := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith
  have hrt : 20 * a ≤ r * t := by
    have := mul_le_mul har ht (by norm_num) (by linarith); linarith
  have hz3 : 3 * t ≤ r * t := by nlinarith
  have hz4 : 4 * t ≤ r * t := by nlinarith
  have hz5 : r * t ≤ 5 * t := by nlinarith
  have hδp : 0 ≤ A2p - A1p := wp_delta_nonneg hthp
  have hδi : 0 ≤ A2i - A1i := wp_delta_nonneg hthi
  have hδo : 0 ≤ A2 - A1 := wp_delta_nonneg htho
  have hA2p : 0 ≤ A2p := by
    have hy := Real.exp_pos sp
    have h1 := (hthp _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp sp) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hA2i : 0 ≤ A2i := by
    have hy := Real.exp_pos si
    have h1 := (hthi _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp si) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hA2s : 0 ≤ A2s := by
    have hy := Real.exp_pos ss
    have h1 := (hths _ le_rfl).2
    have h2 : 0 ≤ Chebyshev.theta (Real.exp ss) := Chebyshev.theta_nonneg _
    by_contra hneg; push Not at hneg; nlinarith
  have hBd' : ∀ i < N, D (i + 1) / t ≤ D i / t := fun i hi =>
    div_le_div_of_nonneg_right (hDa i hi) ht0.le
  have hBN' : D N / t = 0 := by rw [hDN]; simp
  have hMB' : ∀ i < N, w3Mfun3 A1 A2 (whC0 A1s A2s) (r * t) (w3U t (r * t) N i)
      (w3U t (r * t) N (i + 1)) ≤ D i / t := fun i hi => by
    rw [le_div_iff₀ ht0]
    have := hcell i (Finset.mem_range.2 hi)
    linarith
  have hH := w3_H_upper4s (A1 := A1) (A2 := A2) (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i)
    (A1s := A1s) (A2s := A2s) N hN (fun i => D i / t) hBd' hBN' hMB' (by linarith) hz4 hz5 hA2 hA2s
    (fun y hy => hthp y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
    (fun y hy => hthi y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
    (fun y hy => htho y (le_trans (Real.exp_le_exp.2 ht) hy))
    (fun y hy => hths y (le_trans (Real.exp_le_exp.2 (by linarith)) hy))
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp (r * t)) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp (r * t)) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho
  have h3 : H (Real.exp t) (Real.exp (r * t)) / (c / t) = t / c * H (Real.exp t) (Real.exp (r * t)) := by
    field_simp
  have h4 : t / c * H (Real.exp t) (Real.exp (r * t)) ≤
      t / c * (whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) +
        whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) * ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t)) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum := mid_sum4 (t := t) (r := r) (a := a) (a' := a') (bl := bl) (bu := bu) (A1 := A1) (A2 := A2)
    (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i) (X := X) (Lq := Lq) hbl hbu hbl1 hbu1 ht
    (by linarith) har hra ha4 hA2 hA2p hA2i hδp hδi hδo hX hL hLq
  have hthree : t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) ≤ ∑ i ∈ Finset.range N, (D i - D (i + 1)) * Tq i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h1 := hTq i hi
    have h2 : 0 ≤ D i - D (i + 1) := by linarith [hDa i (Finset.mem_range.1 hi)]
    calc t * ((D i / t - D (i + 1) / t) *
          (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) =
        (D i - D (i + 1)) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  unfold w2D
  have e : t / c * (whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) +
        whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) * ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t)) =
      (t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) +
        t * (whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) * ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t))) / c := by field_simp
  have h5 : (t * whBup3 A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t)) +
        t * (whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) * ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t))) / c ≤ _ :=
    div_le_div_of_nonneg_right (add_le_add (add_le_add hsum hthree) hL4) hc.le
  linarith

end
end T43c
section T43d
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

/-- the fourth-prime layer: `t * L4 ≤` its value at `t = 20`, `r = a'`. -/
theorem l4_alg {t r a' A1 A2 bu : ℝ} (ht : 20 ≤ t) (h4 : 4 ≤ r) (hra : r ≤ a')
    (hA2 : 0 ≤ A2) (hδ : 0 ≤ A2 - A1) (hbu : Real.log 4 ≤ bu) :
    t * (whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t)) ≤
    (A2 * bu + (A2 - A1)) * ((A2 * (a' / 4 - 1) + (A2 - A1) / 20) *
      ((A2 * ((a' - 4) / 3) + (A2 - A1) / 20) * (A2 * ((a' - 4) / 2) + (A2 - A1) / 20))) := by
  have ht0 : 0 < t := by linarith
  have e0 : t * (whC0 A1 A2 / t * ((A2 * (r * t / 4 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - t) / 3 - t) + (A2 - A1)) / t) *
      ((A2 * ((r * t - 2 * t) / 2 - t) + (A2 - A1)) / t)) =
      whC0 A1 A2 * ((A2 * (r / 4 - 1) + (A2 - A1) / t) * ((A2 * ((r - 4) / 3) + (A2 - A1) / t) *
        (A2 * ((r - 4) / 2) + (A2 - A1) / t))) := by
    field_simp
    ring
  rw [e0]
  have hd : (A2 - A1) / t ≤ (A2 - A1) / 20 := div_le_div_of_nonneg_left hδ (by norm_num) ht
  have hd0 : 0 ≤ (A2 - A1) / t := div_nonneg hδ ht0.le
  have hc : whC0 A1 A2 ≤ A2 * bu + (A2 - A1) := by
    unfold whC0; nlinarith
  have hc0 : 0 ≤ whC0 A1 A2 := by
    unfold whC0; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity
  have k1 : A2 * (r / 4 - 1) + (A2 - A1) / t ≤ A2 * (a' / 4 - 1) + (A2 - A1) / 20 := by
    have : A2 * (r / 4 - 1) ≤ A2 * (a' / 4 - 1) := mul_le_mul_of_nonneg_left (by linarith) hA2
    linarith
  have k2 : A2 * ((r - 4) / 3) + (A2 - A1) / t ≤ A2 * ((a' - 4) / 3) + (A2 - A1) / 20 := by
    have : A2 * ((r - 4) / 3) ≤ A2 * ((a' - 4) / 3) := mul_le_mul_of_nonneg_left (by linarith) hA2
    linarith
  have k3 : A2 * ((r - 4) / 2) + (A2 - A1) / t ≤ A2 * ((a' - 4) / 2) + (A2 - A1) / 20 := by
    have : A2 * ((r - 4) / 2) ≤ A2 * ((a' - 4) / 2) := mul_le_mul_of_nonneg_left (by linarith) hA2
    linarith
  have n1 : 0 ≤ A2 * (r / 4 - 1) + (A2 - A1) / t :=
    add_nonneg (mul_nonneg hA2 (by linarith)) hd0
  have n2 : 0 ≤ A2 * ((r - 4) / 3) + (A2 - A1) / t :=
    add_nonneg (mul_nonneg hA2 (by linarith)) hd0
  have n3 : 0 ≤ A2 * ((r - 4) / 2) + (A2 - A1) / t :=
    add_nonneg (mul_nonneg hA2 (by linarith)) hd0
  have n23 : 0 ≤ (A2 * ((r - 4) / 3) + (A2 - A1) / t) * (A2 * ((r - 4) / 2) + (A2 - A1) / t) :=
    mul_nonneg n2 n3
  have m23 : (A2 * ((r - 4) / 3) + (A2 - A1) / t) * (A2 * ((r - 4) / 2) + (A2 - A1) / t) ≤
      (A2 * ((a' - 4) / 3) + (A2 - A1) / 20) * (A2 * ((a' - 4) / 2) + (A2 - A1) / 20) :=
    mul_le_mul k2 k3 n3 (le_trans n2 k2)
  have m123 : (A2 * (r / 4 - 1) + (A2 - A1) / t) * ((A2 * ((r - 4) / 3) + (A2 - A1) / t) *
        (A2 * ((r - 4) / 2) + (A2 - A1) / t)) ≤
      (A2 * (a' / 4 - 1) + (A2 - A1) / 20) * ((A2 * ((a' - 4) / 3) + (A2 - A1) / 20) *
        (A2 * ((a' - 4) / 2) + (A2 - A1) / 20)) :=
    mul_le_mul k1 m23 n23 (le_trans n1 k1)
  exact mul_le_mul hc m123 (mul_nonneg n1 n23) (le_trans hc0 hc)

namespace R1W

def L4c (a' : ℚ) : ℚ :=
  ((1 + e20) * buQ + dlt) * (((1 + e20) * (a' / 4 - 1) + dlt / 20) *
    (((1 + e20) * ((a' - 4) / 3) + dlt / 20) * ((1 + e20) * ((a' - 4) / 2) + dlt / 20)))

def val4 (a a' ep ei es : ℚ) (N : ℕ) : ℚ := midVal a a' ep ei + (sbpCells a a' es N + L4c a') / cQ

def nodeOK4 (a b v ep ei es : ℚ) (N : ℕ) : Bool :=
  decide (a < b ∧ 4 ≤ a ∧ b ≤ 21 / 5 ∧ 0 < N ∧ 1 ≤ Xq a b ∧ val4 a b ep ei es N + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && lvOK2 (20 * a / 3 - 7 / 5) es

theorem cell_node_s4 {a b es : ℚ} {N : ℕ} (hN : 0 < N) (hlev : LevelsOK2)
    (hes : lvOK2 (20 * a / 3 - 7 / 5) es = true) (ha3 : (3 : ℝ) ≤ a) (hb4 : (b : ℝ) ≤ 21 / 5)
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
  refine le_of_le_of_eq (cell_M4 (t := t) (r := r) (a := a) (a' := b) (k := (i : ℝ) / N)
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

theorem node_bound4 (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) {a b v ep ei es : ℚ} {N : ℕ}
    (h : nodeOK4 a b v ep ei es N = true) {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r)
    (hrb : r ≤ b) : w2D (r * t) t ≤ (val4 a b ep ei es N : ℝ) := by
  simp only [nodeOK4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, ha3, hb4, hN, hX1, hv⟩, hp⟩, hpi⟩, hs⟩ := h
  obtain ⟨hep, hUp⟩ := hU2_of hlev hp
  obtain ⟨hei, hUi⟩ := hU2_of hlev hpi
  obtain ⟨hes, hUs⟩ := hU2_of hlev hs
  have hlv20 : lvOK2 20 e20 = true := by decide +kernel
  obtain ⟨he20, hU20⟩ := hU2_of hlev hlv20
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ha4' : (4 : ℝ) ≤ a := by exact_mod_cast ha3
  have ha3' : (3 : ℝ) ≤ a := by linarith
  have hb4' : (b : ℝ) ≤ 21 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 hb4; push_cast at this; exact this
  have hX1' : (1 : ℝ) ≤ (Xq a b : ℝ) := by exact_mod_cast hX1
  have hlog := log_le_logUBq hX1'
  have hLq : 0 ≤ (logUBq (Xq a b) : ℝ) := le_trans (Real.log_nonneg hX1') hlog
  have hrho := hbr t ht
  have hNpos : 0 < N := hN
  have hsum : ∑ i ∈ Finset.range N, ((((bdLs a b es N).getD i 0 : ℚ) : ℝ) -
        (((bdLs a b es N).getD (i + 1) 0 : ℚ) : ℝ)) * ((tauQ b N i : ℚ) : ℝ) =
      (sbpCells a b es N : ℝ) := by
    unfold sbpCells sbpS
    rw [cellSum_cast]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hr3 : (3 : ℝ) ≤ r := le_trans ha3' har
  have hDa : ∀ i < N, (((bdLs a b es N).getD (i + 1) 0 : ℚ) : ℝ) ≤
      (((bdLs a b es N).getD i 0 : ℚ) : ℝ) := fun i hi => by
    exact_mod_cast bdLs_anti a b es N hi
  have hDN : (((bdLs a b es N).getD N 0 : ℚ) : ℝ) = 0 := by rw [bdLs_end]; simp
  have hcellD : ∀ i < N, t * w3Mfun3 (1 - 1 / (2 * 20)) (1 + (e20 : ℝ))
        (whC0 (1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (1 + (es : ℝ))) (r * t)
        (w3U t (r * t) N i) (w3U t (r * t) N (i + 1)) ≤
      (((bdLs a b es N).getD i 0 : ℚ) : ℝ) := fun i hi =>
    (cell_node_s4 hN hlev hs ha3' hb4' ht har hrb i hi).trans (by exact_mod_cast bdLs_ge a b es N hi)
  have hl4 := l4_alg (t := t) (r := r) (a' := (b : ℝ)) (A1 := 1 - 1 / (2 * 20)) (A2 := 1 + (e20 : ℝ))
    (bu := (buQ : ℝ)) ht (le_trans ha4' har) hrb (by simp only [e20]; norm_num)
    (by simp only [e20]; norm_num) (by simp only [buQ]; push_cast; linarith)
  have hmain := high_bound4 (t := t) (r := r) (a := a) (a' := b) (c := (77616 / 100000 : ℝ))
    (bl := (blQ : ℝ)) (bu := (buQ : ℝ)) (A1 := 1 - 1 / (2 * 20)) (A2 := 1 + (e20 : ℝ))
    (A1p := 1 - 1 / (2 * (20 * (a : ℝ) - 7 / 5))) (A2p := 1 + (ep : ℝ))
    (A1i := 1 - 1 / (2 * (10 * (a : ℝ) - 7 / 5))) (A2i := 1 + (ei : ℝ))
    (A1s := 1 - 1 / (2 * (20 * (a : ℝ) / 3 - 7 / 5))) (A2s := 1 + (es : ℝ))
    (sp := 20 * (a : ℝ) - 7 / 5) (si := 10 * (a : ℝ) - 7 / 5) (ss := 20 * (a : ℝ) / 3 - 7 / 5)
    (X := (Xq a b : ℝ)) (Lq := (logUBq (Xq a b) : ℝ)) N hN
    (fun i => (((bdLs a b es N).getD i 0 : ℚ) : ℝ)) hDa hDN (fun i => ((tauQ b N i : ℚ) : ℝ))
    (by simp only [blQ]; push_cast; linarith) (by simp only [buQ]; push_cast; linarith)
    (by simp only [blQ]; push_cast; norm_num) (by simp only [buQ]; push_cast; norm_num)
    ht ha3' har hrb hb4' (le_trans ha4' har) (by norm_num) hrho (by simp only [e20]; norm_num)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUp y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 10 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUi y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) / 3 - 7 / 5) (by linarith) hy
        linarith, by
        have := hUs y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of hthL (s := 20) (by norm_num) hy
        linarith, by
        have := hU20 y (by simpa using hy)
        linarith⟩)
    (by simp only [Xq]; push_cast; exact le_refl _) hlog hLq
    (fun i hi => hcellD i (Finset.mem_range.1 hi))
    hl4 (fun i _ => tau_bound hN ht hr3 hrb i)
  refine le_of_le_of_eq hmain ?_
  rw [hsum]
  simp only [val4, L4c, midVal, Xq, logUBq, e20, cQ, buQ, blQ, dlt]
  
  push_cast
  ring

def highChk4 (G : ℚ) : List (ℚ × ℚ × ℚ × ℚ × ℕ) → ℚ → Bool
  | [], _ => true
  | (b, ep, ei, es, N) :: rest, a => nodeOK4 a b G ep ei es N && highChk4 G rest b

theorem highChk4_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) (G : ℚ) :
    ∀ (nodes : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ), highChk4 G nodes a = true →
      ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ (lastHS nodes a : ℝ) → nodes ≠ [] →
        (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ (G : ℝ)) ∧
        w2D (r * 20) 20 ≤ (G : ℝ) - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, r, _, _, hne => absurd rfl hne
  | (b, ep, ei, es, N) :: rest, a, h, r, har, hrl, _ => by
      simp only [highChk4, Bool.and_eq_true] at h
      obtain ⟨hn, hrest⟩ := h
      have hn' := hn
      simp only [nodeOK4, Bool.and_eq_true, decide_eq_true_eq] at hn'
      obtain ⟨⟨⟨⟨hab, ha3, hb4, hN, hX1, hv⟩, _⟩, _⟩, _⟩ := hn'
      have hv' : (val4 a b ep ei es N : ℝ) + 1 / 10 ^ 7 ≤ (G : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 hv
        push_cast at this
        exact this
      have hk : 3 / 100 * Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 7 := by
        apply kappa_small
        have : (4 : ℝ) ≤ a := by exact_mod_cast ha3
        linarith
      by_cases hrb : r ≤ (b : ℝ)
      · refine ⟨fun t ht => ?_, ?_⟩
        · exact (node_bound4 hthL hbr hlev hn ht har hrb).trans (by linarith)
        · exact (node_bound4 hthL hbr hlev hn (le_refl (20 : ℝ)) har hrb).trans (by linarith)
      · have hrb' : (b : ℝ) ≤ r := (not_le.1 hrb).le
        cases rest with
        | nil =>
            exfalso
            simp only [lastHS] at hrl
            exact hrb hrl
        | cons n2 rest2 =>
            have := highChk4_ok hthL hbr hlev G (n2 :: rest2) b hrest r hrb'
              (by simpa only [lastHS] using hrl) (by simp)
            exact this

end R1W
end
end T43d
section T43e
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

namespace R1W

theorem lastHS_append4 (l1 l2 : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ) :
    lastHS (l1 ++ l2) a = lastHS l2 (lastHS l1 a) := by
  induction l1 generalizing a with
  | nil => rfl
  | cons n rest ih =>
    obtain ⟨b, ep, ei, es, N⟩ := n
    simp only [List.cons_append, lastHS]
    exact ih b

theorem highChk4_append (G : ℚ) (l1 l2 : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ) :
    highChk4 G (l1 ++ l2) a = (highChk4 G l1 a && highChk4 G l2 (lastHS l1 a)) := by
  induction l1 generalizing a with
  | nil => simp [highChk4, lastHS]
  | cons n rest ih =>
    obtain ⟨b, ep, ei, es, N⟩ := n
    simp only [List.cons_append, highChk4, lastHS, ih b, Bool.and_assoc]

def mkN (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List (ℚ × ℚ × ℚ × ℚ × ℕ) := l.map (fun n =>
  ((n.1 : ℚ) / 3200, (levels2.getD n.2.1 (0, 0)).2, (levels2.getD n.2.2.1 (0, 0)).2,
    (levels2.getD n.2.2.2.1 (0, 0)).2, n.2.2.2.2))

def l4G : ℚ := 104 / 1000
def l4A : ℚ := 4
def cr0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12813, 5, 3, 2, 64), (12826, 5, 3, 2, 64), (12839, 5, 3, 2, 64), (12852, 5, 3, 2, 64), (12864, 5, 3, 2, 64), (12876, 5, 3, 2, 64)]
theorem chk0 : highChk4 l4G (mkN cr0) (12800 / 3200) = true := by decide +kernel
theorem lh0 : lastHS (mkN cr0) (12800 / 3200) = 12876 / 3200 := by decide +kernel
def cr1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12888, 5, 3, 2, 64), (12900, 5, 3, 2, 64), (12912, 5, 3, 2, 64), (12924, 5, 3, 2, 64), (12936, 5, 3, 2, 64), (12948, 5, 3, 2, 64)]
theorem chk1 : highChk4 l4G (mkN cr1) (12876 / 3200) = true := by decide +kernel
theorem lh1 : lastHS (mkN cr1) (12876 / 3200) = 12948 / 3200 := by decide +kernel
def cr2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12959, 5, 3, 2, 64), (12970, 5, 3, 2, 64), (12981, 5, 3, 2, 64), (12992, 5, 3, 2, 64), (13003, 5, 3, 2, 64), (13014, 5, 3, 2, 64)]
theorem chk2 : highChk4 l4G (mkN cr2) (12948 / 3200) = true := by decide +kernel
theorem lh2 : lastHS (mkN cr2) (12948 / 3200) = 13014 / 3200 := by decide +kernel
def cr3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13025, 5, 3, 2, 64), (13035, 5, 3, 2, 64), (13045, 5, 3, 2, 64), (13055, 5, 3, 2, 64), (13065, 5, 3, 2, 64), (13075, 5, 3, 2, 64)]
theorem chk3 : highChk4 l4G (mkN cr3) (13014 / 3200) = true := by decide +kernel
theorem lh3 : lastHS (mkN cr3) (13014 / 3200) = 13075 / 3200 := by decide +kernel
def cr4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13085, 5, 3, 2, 64), (13095, 5, 3, 2, 64), (13110, 5, 3, 2, 96), (13124, 5, 3, 2, 96), (13138, 5, 3, 2, 96), (13152, 5, 3, 2, 96)]
theorem chk4 : highChk4 l4G (mkN cr4) (13075 / 3200) = true := by decide +kernel
theorem lh4 : lastHS (mkN cr4) (13075 / 3200) = 13152 / 3200 := by decide +kernel
def cr5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13166, 5, 3, 2, 96), (13180, 5, 3, 2, 96), (13193, 5, 3, 2, 96), (13206, 5, 3, 2, 96), (13219, 5, 3, 2, 96), (13232, 5, 3, 2, 96)]
theorem chk5 : highChk4 l4G (mkN cr5) (13152 / 3200) = true := by decide +kernel
theorem lh5 : lastHS (mkN cr5) (13152 / 3200) = 13232 / 3200 := by decide +kernel
def cr6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13244, 5, 3, 2, 96), (13256, 5, 3, 2, 96), (13270, 5, 4, 2, 64), (13284, 5, 4, 2, 64), (13298, 5, 4, 2, 64), (13311, 5, 4, 2, 64)]
theorem chk6 : highChk4 l4G (mkN cr6) (13232 / 3200) = true := by decide +kernel
theorem lh6 : lastHS (mkN cr6) (13232 / 3200) = 13311 / 3200 := by decide +kernel
def cr7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13324, 5, 4, 2, 64), (13337, 5, 4, 2, 64), (13349, 5, 4, 2, 64), (13361, 5, 4, 2, 64), (13378, 5, 4, 2, 96), (13395, 5, 4, 2, 96)]
theorem chk7 : highChk4 l4G (mkN cr7) (13311 / 3200) = true := by decide +kernel
theorem lh7 : lastHS (mkN cr7) (13311 / 3200) = 13395 / 3200 := by decide +kernel
def cr8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(13411, 5, 4, 2, 96), (13421, 5, 4, 2, 64), (13436, 5, 4, 2, 96), (13439, 5, 4, 2, 48), (13440, 5, 4, 2, 48)]
theorem chk8 : highChk4 l4G (mkN cr8) (13395 / 3200) = true := by decide +kernel
theorem lh8 : lastHS (mkN cr8) (13395 / 3200) = 13440 / 3200 := by decide +kernel
def l4Nodes : List (ℚ × ℚ × ℚ × ℚ × ℕ) := mkN cr0 ++ (mkN cr1 ++ (mkN cr2 ++ (mkN cr3 ++ (mkN cr4 ++ (mkN cr5 ++ (mkN cr6 ++ (mkN cr7 ++ (mkN cr8))))))))
theorem a0 : (l4A : ℚ) = 12800 / 3200 := by norm_num [l4A]
theorem l4_chk_true : highChk4 l4G l4Nodes l4A = true := by
  rw [a0]
  simp only [l4Nodes, highChk4_append, chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, lh0, lh1, lh2, lh3, lh4, lh5, lh6, lh7, lh8, Bool.and_self]
theorem l4_last : lastHS l4Nodes l4A = 21 / 5 := by
  rw [a0]
  simp only [l4Nodes, lastHS_append4, lh0, lh1, lh2, lh3, lh4, lh5, lh6, lh7, lh8]
  norm_num
theorem l4_ne : l4Nodes ≠ [] := by decide +kernel
end R1W

theorem w20l4_hD : ∀ t : ℝ, 20 < t → ∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 →
    w2D (r * t) t ≤ 104 / 1000 := by
  intro t ht r h4 h5
  have hl : (R1W.lastHS R1W.l4Nodes R1W.l4A : ℝ) = 21 / 5 := by rw [R1W.l4_last]; norm_num
  have := (R1W.highChk4_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.l4G R1W.l4Nodes R1W.l4A
    R1W.l4_chk_true r (by simpa [R1W.l4A] using h4) (by rw [hl]; exact h5) R1W.l4_ne).1 t ht.le
  have hG : ((R1W.l4G : ℚ) : ℝ) = 104 / 1000 := by simp only [R1W.l4G]; push_cast; norm_num
  rw [hG] at this
  exact this

theorem w20l4_hD0 : ∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 →
    w2D (r * 20) 20 ≤ 104 / 1000 - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  intro r h4 h5
  have hl : (R1W.lastHS R1W.l4Nodes R1W.l4A : ℝ) = 21 / 5 := by rw [R1W.l4_last]; norm_num
  have := (R1W.highChk4_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.l4G R1W.l4Nodes R1W.l4A
    R1W.l4_chk_true r (by simpa [R1W.l4A] using h4) (by rw [hl]; exact h5) R1W.l4_ne).2
  have hG : ((R1W.l4G : ℚ) : ℝ) = 104 / 1000 := by simp only [R1W.l4G]; push_cast; norm_num
  rw [hG] at this
  exact this

end
end T43e

