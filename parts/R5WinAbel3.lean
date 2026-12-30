import parts.R5WinFrameB

/-!
# R5WinAbel3 (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinAbel3`)
Source: parts/abel3all/W20Abel3AllG.lean (level 1019/10000).  Imports (R5): R5WinFrame.  Exports: abel3all_hD abel3all_hD0 (statement text = old).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 76.09 s, 5507960 KB peak RSS, exit 0
-/



section PP
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MertensPowers

open MertensS (S)

/-! ## Items 2 and 3: the Mertens limit as a named hypothesis, and S_limit

SOURCE of `MertensLimit`: the module TauCeti.NumberTheory.Mertens named in the task was not
found in the local copy of the libraries (grep for tendsto_prod_primesLE_one_sub_inv_mul_log: no hit).  The
statement is copied instead from
  PaperLib/NumberTheory/EulerProduct/MertensProduct.lean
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

/-! ## new (t24): monotone cell bound for the log argument of the third layer -/

end
end T24

section NEWT41

-- ===== NEW (t41): layer 1 in the LOG form on (3,4] =====

section T41a
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_part12_3L {t z A1 A2 A1p A2p A1i A2i : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t ≤ z)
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
      ≤ whBup3L A1 A2 A1p A2p A1i A2i t z := by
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
  unfold whBup3L
  have hmax : max t (z - Real.log 4) = z - Real.log 4 := max_eq_right (by linarith)
  -- first layer
  have hS1 : ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ)), (1 : ℝ) / p ≤
      A2p * (Real.log z - Real.log (z - Real.log 4)) + (A2p - A1p) / (z - Real.log 4) := by
    have hs0 : 0 < max t (z - Real.log 4) := by rw [hmax]; linarith
    have hsz : max t (z - Real.log 4) ≤ z := by rw [hmax]; linarith
    have hθ : ∀ u : ℝ, Real.exp (max t (z - Real.log 4)) ≤ u → u ≤ Real.exp z →
        A1p * u ≤ Chebyshev.theta u ∧ Chebyshev.theta u ≤ A2p * u := by
      intro u hu _
      rw [hmax] at hu
      exact hthp u hu
    have := R1Log.r1_Hprimes_upper hs0 hsz hθ ((Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ Real.exp z < 4 * (p : ℝ))) (by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨_, hm2⟩, hp, hT, h4⟩ := hm
      exact ⟨hp, h4, (Nat.le_floor_iff (Real.exp_pos z).le).1 hm2, hT⟩)
    rw [hmax] at this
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

/-- algebra of the node bound: `t * whBup3L ≤ …`. -/
theorem mid_sumL3 {t r a a' bl bu A1 A2 A1p A2p A1i A2i X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 4)
    (hA2 : 0 ≤ A2) (hA2p : 0 ≤ A2p) (hA2i : 0 ≤ A2i) (hδp : 0 ≤ A2p - A1p) (hδi : 0 ≤ A2i - A1i)
    (hδo : 0 ≤ A2 - A1)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq) :
    t * whBup3L A1 A2 A1p A2p A1i A2i t (r * t) ≤
      A2p * L1 bu a + (A2p - A1p) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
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
      lam_le (t := t) (r := r) (a' := a') (b := b) (bl := bl) (bu := bu) (X := X)
        ht hr2 hra ha3 hbl hbu hbl1 hbu1 hX
    exact (Real.log_le_log hpos hle).trans hL
  have T1 := layer1_log (t := t) (r := r) (a := a) (b := b) (bu := bu) (A1p := A1p) (A2p := A2p)
    hb0 hbu hbu1 ht ha har hA2p hδp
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
  unfold whBup3L; rw [mul_add]; linarith

end
end T41a

section T41b
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_H_upper_sbpL {t z A1 A2 A1p A2p A1i A2i A1s A2s : ℝ} (N : ℕ) (hN : 0 < N) (Bd : ℕ → ℝ)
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
    H (Real.exp t) (Real.exp z) ≤ whBup3L A1 A2 A1p A2p A1i A2i t z +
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
  have h12 := w3_part12_3L ht (by linarith : 2 * t ≤ z) hA2 hthp hthi htho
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

theorem high_bound_sbpL {t r a a' c bl bu A1 A2 A1p A2p A1i A2i A1s A2s sp si ss X Lq : ℝ}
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
      ((A2p * L1 bu a + (A2p - A1p) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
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
  have hH := w3_H_upper_sbpL (A1 := A1) (A2 := A2) (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i)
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
      t / c * (whBup3L A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum := mid_sumL3 (t := t) (r := r) (a := a) (a' := a') (bl := bl) (bu := bu) (A1 := A1) (A2 := A2)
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
  have e : t / c * (whBup3L A1 A2 A1p A2p A1i A2i t (r * t) +
        (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) =
      (t * whBup3L A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) / c := by field_simp
  have h5 : (t * whBup3L A1 A2 A1p A2p A1i A2i t (r * t) +
        t * (∑ i ∈ Finset.range N, (D i / t - D (i + 1) / t) * (A2 * (Real.log (w3U t (r * t) N (i + 1)) - Real.log t) + (A2 - A1) / t))) / c ≤ _ :=
    div_le_div_of_nonneg_right (add_le_add hsum hthree) hc.le
  linarith

end
end T41b

namespace R1W

def val3sA (a a' ep ei es : ℚ) (N : ℕ) : ℚ := midValA a a' ep ei + sbpCells a a' es N / cQ

def nodeOK3sA (a b v ep ei es : ℚ) (N : ℕ) : Bool :=
  decide (a < b ∧ 3 ≤ a ∧ b ≤ 4 ∧ 0 < N ∧ 1 ≤ Xq a b ∧ val3sA a b ep ei es N + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && lvOK2 (20 * a / 3 - 7 / 5) es

theorem node_bound3sA (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) {a b v ep ei es : ℚ} {N : ℕ}
    (h : nodeOK3sA a b v ep ei es N = true) {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r)
    (hrb : r ≤ b) : w2D (r * t) t ≤ (val3sA a b ep ei es N : ℝ) := by
  simp only [nodeOK3sA, Bool.and_eq_true, decide_eq_true_eq] at h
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
  have hmain := high_bound_sbpL (t := t) (r := r) (a := a) (a' := b) (c := (77616 / 100000 : ℝ))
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
  simp only [val3sA, midValA, L1q, L1, Xq, logUBq, e20, cQ, buQ, blQ]
  push_cast
  ring

end R1W

namespace R1W
def highChkSA (G : ℚ) : List (ℚ × ℚ × ℚ × ℚ × ℕ) → ℚ → Bool
  | [], _ => true
  | (b, ep, ei, es, N) :: rest, a => nodeOK3sA a b G ep ei es N && highChkSA G rest b

theorem highChkSA_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) (G : ℚ) :
    ∀ (nodes : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ), highChkSA G nodes a = true →
      ∀ r : ℝ, (a : ℝ) ≤ r → r ≤ (lastHS nodes a : ℝ) → nodes ≠ [] →
        (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ (G : ℝ)) ∧
        w2D (r * 20) 20 ≤ (G : ℝ) - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, r, _, _, hne => absurd rfl hne
  | (b, ep, ei, es, N) :: rest, a, h, r, har, hrl, _ => by
      simp only [highChkSA, Bool.and_eq_true] at h
      obtain ⟨hn, hrest⟩ := h
      have hn' := hn
      simp only [nodeOK3sA, Bool.and_eq_true, decide_eq_true_eq] at hn'
      obtain ⟨⟨⟨⟨hab, ha3, hb4, hN, hX1, hv⟩, _⟩, _⟩, _⟩ := hn'
      have hv' : (val3sA a b ep ei es N : ℝ) + 1 / 10 ^ 7 ≤ (G : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 hv
        push_cast at this
        exact this
      have hk : 3 / 100 * Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 7 := by
        apply kappa_small
        have : (3 : ℝ) ≤ a := by exact_mod_cast ha3
        linarith
      by_cases hrb : r ≤ (b : ℝ)
      · refine ⟨fun t ht => ?_, ?_⟩
        · exact (node_bound3sA hthL hbr hlev hn ht har hrb).trans (by linarith)
        · exact (node_bound3sA hthL hbr hlev hn (le_refl (20 : ℝ)) har hrb).trans (by linarith)
      · have hrb' : (b : ℝ) ≤ r := (not_le.1 hrb).le
        cases rest with
        | nil =>
            exfalso
            simp only [lastHS] at hrl
            exact hrb hrl
        | cons n2 rest2 =>
            have := highChkSA_ok hthL hbr hlev G (n2 :: rest2) b hrest r hrb'
              (by simpa only [lastHS] using hrl) (by simp)
            exact this

end R1W

end NEWT41

namespace R1W
def sbBconv (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : List (ℚ × ℚ × ℚ × ℚ × ℕ) := l.map (fun n =>
  ((n.1 : ℚ) / 3200, (levels2.getD n.2.1 (0, 0)).2, (levels2.getD n.2.2.1 (0, 0)).2,
    (levels2.getD n.2.2.2.1 (0, 0)).2, n.2.2.2.2))

def sbBG : ℚ := 1019 / 10000
def sbBA : ℚ := 3

theorem highChkSA_append (G : ℚ) : ∀ (l1 l2 : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ),
    highChkSA G (l1 ++ l2) a = (highChkSA G l1 a && highChkSA G l2 (lastHS l1 a))
  | [], l2, a => by simp [highChkSA, lastHS]
  | (b, ep, ei, es, N) :: rest, l2, a => by
      simp only [List.cons_append, highChkSA, lastHS]
      rw [highChkSA_append G rest l2 b, Bool.and_assoc]

theorem lastHS_append (l1 l2 : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a : ℚ) :
    lastHS (l1 ++ l2) a = lastHS l2 (lastHS l1 a) := by
  induction l1 generalizing a with
  | nil => simp [lastHS]
  | cons n rest ih =>
      obtain ⟨b, ep, ei, es, N⟩ := n
      simp only [List.cons_append, lastHS]
      exact ih b

theorem highChkSA_join (G : ℚ) (l1 l2 : List (ℚ × ℚ × ℚ × ℚ × ℕ)) (a a2 : ℚ)
    (h1 : highChkSA G l1 a = true) (hl : lastHS l1 a = a2) (h2 : highChkSA G l2 a2 = true) :
    highChkSA G (l1 ++ l2) a = true := by
  rw [highChkSA_append, h1, hl, h2]; rfl

def sbBRaw0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(9601, 4, 2, 0, 8), (9602, 4, 2, 0, 8), (9603, 4, 2, 0, 8), (9605, 4, 2, 0, 8), (9607, 4, 2, 0, 8), (9609, 4, 2, 0, 8), (9611, 4, 2, 0, 8), (9614, 4, 2, 0, 8)]
def sbBRaw1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(9617, 4, 2, 0, 8), (9620, 4, 2, 0, 8), (9624, 4, 2, 0, 8), (9628, 4, 2, 0, 8), (9632, 4, 2, 0, 8), (9637, 4, 2, 0, 8), (9642, 4, 2, 0, 8), (9648, 4, 2, 0, 8)]
def sbBRaw2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(9655, 4, 2, 0, 8), (9662, 4, 2, 0, 8), (9670, 4, 2, 0, 8), (9679, 4, 2, 0, 8), (9689, 4, 2, 0, 8), (9700, 4, 2, 0, 8), (9712, 4, 2, 0, 8), (9725, 4, 2, 0, 8)]
def sbBRaw3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(9739, 4, 2, 0, 8), (9754, 4, 2, 0, 8), (9771, 4, 2, 0, 8), (9789, 4, 2, 0, 8), (9809, 4, 2, 0, 8), (9830, 4, 2, 0, 8), (9867, 5, 2, 0, 8), (9906, 5, 2, 0, 8)]
def sbBRaw4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(9948, 5, 2, 0, 8), (9992, 5, 2, 0, 8), (10038, 5, 2, 0, 8), (10085, 5, 2, 0, 8), (10139, 5, 3, 0, 12), (10194, 5, 3, 0, 12), (10251, 5, 3, 0, 12), (10309, 5, 3, 0, 12)]
def sbBRaw5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(10369, 5, 3, 1, 16), (10430, 5, 3, 1, 16), (10493, 5, 3, 1, 20), (10555, 5, 3, 1, 16), (10618, 5, 3, 1, 20), (10681, 5, 3, 1, 20), (10744, 5, 3, 1, 20), (10808, 5, 3, 1, 24)]
def sbBRaw6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(10870, 5, 3, 1, 20), (10933, 5, 3, 1, 24), (10995, 5, 3, 1, 24), (11056, 5, 3, 1, 24), (11116, 5, 3, 1, 24), (11174, 5, 3, 1, 24), (11231, 5, 3, 1, 24), (11287, 5, 3, 1, 24)]
def sbBRaw7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(11342, 5, 3, 1, 24), (11397, 5, 3, 1, 28), (11451, 5, 3, 1, 28), (11502, 5, 3, 1, 24), (11553, 5, 3, 1, 28), (11603, 5, 3, 1, 28), (11652, 5, 3, 1, 28), (11699, 5, 3, 1, 28)]
def sbBRaw8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(11745, 5, 3, 1, 28), (11790, 5, 3, 1, 28), (11834, 5, 3, 1, 28), (11876, 5, 3, 1, 28), (11917, 5, 3, 1, 28), (11957, 5, 3, 1, 28), (11996, 5, 3, 1, 28), (12034, 5, 3, 1, 28)]
def sbBRaw9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12071, 5, 3, 1, 28), (12107, 5, 3, 1, 28), (12142, 5, 3, 1, 28), (12176, 5, 3, 1, 28), (12209, 5, 3, 1, 28), (12241, 5, 3, 1, 28), (12272, 5, 3, 1, 28), (12302, 5, 3, 1, 28)]
def sbBRaw10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12331, 5, 3, 1, 28), (12359, 5, 3, 1, 28), (12390, 5, 3, 1, 32), (12417, 5, 3, 1, 28), (12443, 5, 3, 1, 28), (12468, 5, 3, 1, 28), (12496, 5, 3, 1, 32), (12520, 5, 3, 1, 28)]
def sbBRaw11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12543, 5, 3, 1, 28), (12569, 5, 3, 1, 32), (12591, 5, 3, 1, 28), (12616, 5, 3, 1, 32), (12637, 5, 3, 1, 28), (12661, 5, 3, 1, 32), (12684, 5, 3, 1, 32), (12704, 5, 3, 2, 28)]
def sbBRaw12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(12727, 5, 3, 2, 32), (12746, 5, 3, 2, 28), (12768, 5, 3, 2, 32), (12786, 5, 3, 2, 28), (12798, 5, 3, 2, 24), (12800, 5, 3, 2, 20)]
theorem sbBchk0 : highChkSA sbBG (sbBconv sbBRaw0) ((9600 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast0 : lastHS (sbBconv sbBRaw0) ((9600 : ℚ) / 3200) = (9614 : ℚ) / 3200 := by decide +kernel
theorem sbBchk1 : highChkSA sbBG (sbBconv sbBRaw1) ((9614 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast1 : lastHS (sbBconv sbBRaw1) ((9614 : ℚ) / 3200) = (9648 : ℚ) / 3200 := by decide +kernel
theorem sbBchk2 : highChkSA sbBG (sbBconv sbBRaw2) ((9648 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast2 : lastHS (sbBconv sbBRaw2) ((9648 : ℚ) / 3200) = (9725 : ℚ) / 3200 := by decide +kernel
theorem sbBchk3 : highChkSA sbBG (sbBconv sbBRaw3) ((9725 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast3 : lastHS (sbBconv sbBRaw3) ((9725 : ℚ) / 3200) = (9906 : ℚ) / 3200 := by decide +kernel
theorem sbBchk4 : highChkSA sbBG (sbBconv sbBRaw4) ((9906 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast4 : lastHS (sbBconv sbBRaw4) ((9906 : ℚ) / 3200) = (10309 : ℚ) / 3200 := by decide +kernel
theorem sbBchk5 : highChkSA sbBG (sbBconv sbBRaw5) ((10309 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast5 : lastHS (sbBconv sbBRaw5) ((10309 : ℚ) / 3200) = (10808 : ℚ) / 3200 := by decide +kernel
theorem sbBchk6 : highChkSA sbBG (sbBconv sbBRaw6) ((10808 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast6 : lastHS (sbBconv sbBRaw6) ((10808 : ℚ) / 3200) = (11287 : ℚ) / 3200 := by decide +kernel
theorem sbBchk7 : highChkSA sbBG (sbBconv sbBRaw7) ((11287 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast7 : lastHS (sbBconv sbBRaw7) ((11287 : ℚ) / 3200) = (11699 : ℚ) / 3200 := by decide +kernel
theorem sbBchk8 : highChkSA sbBG (sbBconv sbBRaw8) ((11699 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast8 : lastHS (sbBconv sbBRaw8) ((11699 : ℚ) / 3200) = (12034 : ℚ) / 3200 := by decide +kernel
theorem sbBchk9 : highChkSA sbBG (sbBconv sbBRaw9) ((12034 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast9 : lastHS (sbBconv sbBRaw9) ((12034 : ℚ) / 3200) = (12302 : ℚ) / 3200 := by decide +kernel
theorem sbBchk10 : highChkSA sbBG (sbBconv sbBRaw10) ((12302 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast10 : lastHS (sbBconv sbBRaw10) ((12302 : ℚ) / 3200) = (12520 : ℚ) / 3200 := by decide +kernel
theorem sbBchk11 : highChkSA sbBG (sbBconv sbBRaw11) ((12520 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast11 : lastHS (sbBconv sbBRaw11) ((12520 : ℚ) / 3200) = (12704 : ℚ) / 3200 := by decide +kernel
theorem sbBchk12 : highChkSA sbBG (sbBconv sbBRaw12) ((12704 : ℚ) / 3200) = true := by decide +kernel
theorem sbBlast12 : lastHS (sbBconv sbBRaw12) ((12704 : ℚ) / 3200) = (12800 : ℚ) / 3200 := by decide +kernel

def sbBNodes : List (ℚ × ℚ × ℚ × ℚ × ℕ) :=
  sbBconv sbBRaw0 ++
  sbBconv sbBRaw1 ++
  sbBconv sbBRaw2 ++
  sbBconv sbBRaw3 ++
  sbBconv sbBRaw4 ++
  sbBconv sbBRaw5 ++
  sbBconv sbBRaw6 ++
  sbBconv sbBRaw7 ++
  sbBconv sbBRaw8 ++
  sbBconv sbBRaw9 ++
  sbBconv sbBRaw10 ++
  sbBconv sbBRaw11 ++
  sbBconv sbBRaw12

-- `sbBNodes` is `((l0 ++ l1) ++ l2) ...`, the join gives `l0 ++ (l1 ++ ...)`. `List.append_assoc` makes the two texts equal first;
-- else nanoda finds the equality by computing (more than 9.8 GB, run 7, 2026-12-29).
theorem sbB_chk_true : highChkSA sbBG sbBNodes sbBA = true := by
  have e : ((9600 : ℚ) / 3200) = sbBA := by norm_num [sbBA]
  have := highChkSA_join sbBG _ _ _ _ sbBchk0 sbBlast0 (highChkSA_join sbBG _ _ _ _ sbBchk1 sbBlast1 (highChkSA_join sbBG _ _ _ _ sbBchk2 sbBlast2 (highChkSA_join sbBG _ _ _ _ sbBchk3 sbBlast3 (highChkSA_join sbBG _ _ _ _ sbBchk4 sbBlast4 (highChkSA_join sbBG _ _ _ _ sbBchk5 sbBlast5 (highChkSA_join sbBG _ _ _ _ sbBchk6 sbBlast6 (highChkSA_join sbBG _ _ _ _ sbBchk7 sbBlast7 (highChkSA_join sbBG _ _ _ _ sbBchk8 sbBlast8 (highChkSA_join sbBG _ _ _ _ sbBchk9 sbBlast9 (highChkSA_join sbBG _ _ _ _ sbBchk10 sbBlast10 (highChkSA_join sbBG _ _ _ _ sbBchk11 sbBlast11 sbBchk12)))))))))))
  rw [e] at this
  simpa only [sbBNodes, List.append_assoc] using this

theorem sbB_last : lastHS sbBNodes sbBA = 4 := by
  unfold sbBNodes sbBA
  simp only [lastHS_append]
  have e : ((9600 : ℚ) / 3200) = 3 := by norm_num
  rw [← e]
  rw [sbBlast0]
  rw [sbBlast1]
  rw [sbBlast2]
  rw [sbBlast3]
  rw [sbBlast4]
  rw [sbBlast5]
  rw [sbBlast6]
  rw [sbBlast7]
  rw [sbBlast8]
  rw [sbBlast9]
  rw [sbBlast10]
  rw [sbBlast11]
  rw [sbBlast12]
  norm_num
theorem sbB_ne : sbBNodes ≠ [] := by decide +kernel
end R1W

theorem abel3all_hD : ∀ t : ℝ, 20 < t → ∀ r : ℝ, 3 ≤ r → r ≤ 4 →
    w2D (r * t) t ≤ 1019 / 10000 := by
  intro t ht r h3 h4
  have hl : (R1W.lastHS R1W.sbBNodes R1W.sbBA : ℝ) = 4 := by rw [R1W.sbB_last]; norm_num
  have := (R1W.highChkSA_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.sbBG R1W.sbBNodes R1W.sbBA
    R1W.sbB_chk_true r (by simpa [R1W.sbBA] using h3) (by rw [hl]; exact h4) R1W.sbB_ne).1 t ht.le
  have hG : ((R1W.sbBG : ℚ) : ℝ) = 1019 / 10000 := by simp only [R1W.sbBG]; push_cast; norm_num
  rw [hG] at this
  exact this

theorem abel3all_hD0 : ∀ r : ℝ, 3 ≤ r → r ≤ 4 →
    w2D (r * 20) 20 ≤ 1019 / 10000 - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  intro r h3 h4
  have hl : (R1W.lastHS R1W.sbBNodes R1W.sbBA : ℝ) = 4 := by rw [R1W.sbB_last]; norm_num
  have := (R1W.highChkSA_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.sbBG R1W.sbBNodes R1W.sbBA
    R1W.sbB_chk_true r (by simpa [R1W.sbBA] using h3) (by rw [hl]; exact h4) R1W.sbB_ne).2
  have hG : ((R1W.sbBG : ℚ) : ℝ) = 1019 / 10000 := by simp only [R1W.sbBG]; push_cast; norm_num
  rw [hG] at this
  exact this


