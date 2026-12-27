import parts.R5WinSteps
import parts.R5WinFrameB

/-!
# R5WinAbel (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinAbel`)
Source: parts/abeltheta/W20AbelHD.lean.  Imports (R5): R5WinSteps.  Exports: w20abel_hD w20abel_hD0 (statement text = old).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 103.31 s, 5569144 KB peak RSS, exit 0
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

-- ===== NEW (t35): the ABEL-THETA tier "I1 only": prime layer in the LOG form =====
/-!
# t35 (W20AbelHD): `hD`, `hD0` on `[2,3]`, `t0 = 20`, with the prime layer in the log form (`R1Log.lg_inv_upper`)
FINAL THEOREMS (below the old t22 text, which is kept so that the file compiles alone):
`w20abel_hD`, `w20abel_hD0`, `fAbel_le_fAll`.  Method = W20MidHD with ONE change (tier "I1 only" of t33): the first layer
(primes `p` with `e^z < 4p`, `p > e^t`) is bounded by `lg_inv_upper` instead of `wp_Hprimes_sub`:
`A2p (log z - log (z-b)) + (A2p - A1p)/(z-b)`  (`whBup3L`, `wh_H_upper3L`), and in `mid_sumL` the product `t * log(z/(z-b))`
is bounded through `neg_log_le5` in `u = b/z <= y = bu/(20 a)`: `t * (-log (1-u)) <= (bu/a) (1 + y/2 + y^2/3 + y^3/4 + y^4/(1-y))`
(`L1 bu a`).  The rest (inner pair, outer pair, `lam_le`, `logUBq`) is unchanged.  `midValA` replaces `midVal`.
-/

section WayTwoWindowHighL
open Finset WayTwoPrimeWindow

noncomputable section
open Classical

theorem wh_H_upper3L {t z A1 A2 A1p A2p A1i A2i : ℝ} (ht : 3 ≤ t) (hz2 : 2 * t ≤ z) (hz3 : z ≤ 3 * t)
    (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp (z - Real.log 4) ≤ y →
      A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hthi : ∀ y : ℝ, Real.exp (z / 2 - Real.log 4) ≤ y →
      A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (htho : ∀ y : ℝ, Real.exp t ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    H (Real.exp t) (Real.exp z) ≤ whBup3L A1 A2 A1p A2p A1i A2i t z := by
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
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hexp3 : Real.exp z ≤ Real.exp t ^ 3 := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  rw [wb_two_layer _ _ hT1 (Real.exp_pos z).le hexp3]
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

end
end WayTwoWindowHighL

/-- algebra of the node bound: `t * whBup3L ≤ …`. -/
theorem mid_sumL {t r a a' bl bu A1 A2 A1p A2p A1i A2i X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 3)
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
        ht hr2 hra (ha3.trans (by norm_num)) hbl hbu hbl1 hbu1 hX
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

/-- the three-pair node bound for `2 ≤ a ≤ r ≤ a' ≤ 3` (log form of the prime layer), all `t ≥ 20`. -/
theorem mid_boundL {t r a a' c bl bu A1 A2 A1p A2p A1i A2i sp si X Lq : ℝ}
    (hbl : bl ≤ Real.log 4) (hbu : Real.log 4 ≤ bu) (hbl1 : 13 / 10 ≤ bl) (hbu1 : bu ≤ 14 / 10)
    (ht : 20 ≤ t) (ha : 2 ≤ a) (har : a ≤ r) (hra : r ≤ a') (ha3 : a' ≤ 3) (hc : 0 < c)
    (hrho : c / t ≤ Real.log 4 * w2rho t) (hA2 : 0 ≤ A2)
    (hthp : ∀ y : ℝ, Real.exp sp ≤ y → A1p * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2p * y)
    (hsp : sp ≤ 20 * a - 7 / 5)
    (hthi : ∀ y : ℝ, Real.exp si ≤ y → A1i * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2i * y)
    (hsi : si ≤ 10 * a - 7 / 5)
    (htho : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hX : a' / 2 * (20 * a' - 20 - bl) / (10 * a' - bu) ≤ X) (hL : Real.log X ≤ Lq)
    (hLq : 0 ≤ Lq) :
    w2D (r * t) t ≤
      (A2p * L1 bu a + (A2p - A1p) / (a - bu / 20) + (A2 - A1) * (A2i * bu + (A2i - A1i)) /
        (20 * (a - 1) - bu) + A2 * (A2i * bu + (A2i - A1i)) * Lq / (a - bu / 20)) / c - 1 := by
  set b := Real.log 4 with hbdef
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := by linarith
  set z := r * t with hz
  have hr2 : 2 ≤ r := by linarith
  have hz2 : 2 * t ≤ z := by rw [hz]; nlinarith
  have hz3 : z ≤ 3 * t := by rw [hz]; nlinarith
  have hzb : 0 < z - b := by nlinarith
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
  have hH := wh_H_upper3L (A1 := A1) (A2 := A2) (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i)
    (by linarith) hz2 hz3 hA2
    (fun y hy => hthp y (le_trans (Real.exp_le_exp.2 (by rw [hz]; nlinarith)) hy))
    (fun y hy => hthi y (le_trans (Real.exp_le_exp.2 (by rw [hz]; nlinarith)) hy))
    (fun y hy => htho y (le_trans (Real.exp_le_exp.2 ht) hy))
  -- D ≤ t/c * H - 1
  have hct : 0 < c / t := div_pos hc ht0
  have h2 : H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) ≤
      H (Real.exp t) (Real.exp z) / (c / t) :=
    div_le_div_of_nonneg_left (H_nonneg _ _) hct hrho
  have h3 : H (Real.exp t) (Real.exp z) / (c / t) = t / c * H (Real.exp t) (Real.exp z) := by
    field_simp
  have h4 : t / c * H (Real.exp t) (Real.exp z) ≤
      t / c * whBup3L A1 A2 A1p A2p A1i A2i t z :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have hsum := mid_sumL (t := t) (r := r) (a := a) (a' := a') (bl := bl) (bu := bu) (A1 := A1) (A2 := A2)
    (A1p := A1p) (A2p := A2p) (A1i := A1i) (A2i := A2i) (X := X) (Lq := Lq) hbl hbu hbl1 hbu1 ht ha har hra
    ha3 hA2 hA2p hA2i hδp hδi hδo hX hL hLq
  rw [← hz] at hsum
  unfold w2D
  have : t / c * whBup3L A1 A2 A1p A2p A1i A2i t z =
      (t * whBup3L A1 A2 A1p A2p A1i A2i t z) / c := by field_simp
  have h5 : (t * whBup3L A1 A2 A1p A2p A1i A2i t z) / c ≤ _ :=
    div_le_div_of_nonneg_right hsum hc.le
  linarith

namespace R1W

def nodeOKA (a b v ep ei : ℚ) : Bool :=
  decide (a < b ∧ 2 ≤ a ∧ b ≤ 3 ∧ 1 ≤ Xq a b ∧ midValA a b ep ei + 1 / 10 ^ 7 ≤ v) &&
    lvOK2 (20 * a - 7 / 5) ep && lvOK2 (10 * a - 7 / 5) ei && decide (93 / 5 ≤ 10 * a - 7 / 5)

theorem node_boundA (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) {a b v ep ei : ℚ}
    (h : nodeOKA a b v ep ei = true) {t r : ℝ} (ht : 20 ≤ t) (har : (a : ℝ) ≤ r) (hrb : r ≤ b) :
    w2D (r * t) t ≤ (midValA a b ep ei : ℝ) := by
  simp only [nodeOKA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, ha2, hb3, hX1, hv⟩, hp⟩, hi⟩, h186⟩ := h
  obtain ⟨hep, hUp⟩ := hU2_of hlev hp
  obtain ⟨hei, hUi⟩ := hU2_of hlev hi
  have hlv20 : lvOK2 20 e20 = true := by decide +kernel
  obtain ⟨he20, hU20⟩ := hU2_of hlev hlv20
  obtain ⟨hbl, hbh⟩ := log4_bounds
  have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hb3' : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
  have h186' : (93 / 5 : ℝ) ≤ 10 * (a : ℝ) - 7 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 h186
    push_cast at this
    exact this
  have hX1' : (1 : ℝ) ≤ (Xq a b : ℝ) := by exact_mod_cast hX1
  have hlog := log_le_logUB hX1'
  have hLq : 0 ≤ (logUBq (Xq a b) : ℝ) :=
    le_trans (Real.log_nonneg hX1') (by
      refine le_trans hlog (le_of_eq ?_)
      simp only [logUBq]; push_cast; ring)
  have hrho := hbr t ht
  have hmain := mid_boundL (t := t) (r := r) (a := a) (a' := b) (c := (77616 / 100000 : ℝ))
    (bl := (blQ : ℝ)) (bu := (buQ : ℝ)) (A1 := 1 - 1 / (2 * 20)) (A2 := 1 + (e20 : ℝ))
    (A1p := 1 - 1 / (2 * (20 * (a : ℝ) - 7 / 5))) (A2p := 1 + (ep : ℝ))
    (A1i := 1 - 1 / (2 * (10 * (a : ℝ) - 7 / 5))) (A2i := 1 + (ei : ℝ))
    (sp := 20 * (a : ℝ) - 7 / 5) (si := 10 * (a : ℝ) - 7 / 5) (X := (Xq a b : ℝ))
    (Lq := (logUBq (Xq a b) : ℝ))
    (by simp only [blQ]; push_cast; linarith) (by simp only [buQ]; push_cast; linarith)
    (by simp only [blQ]; push_cast; norm_num) (by simp only [buQ]; push_cast; norm_num)
    ht ha2' har hrb hb3' (by norm_num) hrho (by linarith)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 20 * (a : ℝ) - 7 / 5) (by linarith) hy
        linarith, by
        have := hUp y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of' hthL (s := 10 * (a : ℝ) - 7 / 5) h186' hy
        linarith, by
        have := hUi y (by push_cast; exact hy)
        linarith⟩)
    (le_refl _)
    (fun y hy => ⟨by
        have := hL_of hthL (s := 20) (by norm_num) hy
        linarith, by
        have := hU20 y (by simpa using hy)
        linarith⟩)
    (by simp only [Xq]; push_cast; exact le_refl _)
    (le_trans hlog (le_of_eq (by simp only [logUBq]; push_cast; ring))) hLq
  refine le_of_le_of_eq hmain ?_
  simp only [midValA, L1q, L1, Xq, logUBq, e20, cQ, buQ, blQ]
  push_cast
  ring

def midChkA (C : ℚ) : List (ℚ × ℚ × ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, v, ep, ei) :: rest, a =>
      nodeOKA a b v ep ei && (match rest with | [] => decide (v ≤ C) | _ :: _ => true) &&
        midChkA C rest b

theorem lastMA_ge : ∀ (rest : List (ℚ × ℚ × ℚ × ℚ)) (C b : ℚ), midChkA C rest b = true →
    b ≤ lastM rest b
  | [], _, b, _ => by simp [lastM]
  | (b2, v, ep, ei) :: rest, C, b, h => by
      simp only [midChkA, Bool.and_eq_true] at h
      have hab : b < b2 := by
        have := h.1.1
        simp only [nodeOKA, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1.1.1
      simp only [lastM]
      exact le_trans hab.le (lastMA_ge rest C b2 h.2)

theorem midChkA_ok (hthL : ThetaL) (hbr : Hbr) (hlev : LevelsOK2) (C : ℚ) :
    ∀ (nodes : List (ℚ × ℚ × ℚ × ℚ)) (a : ℚ), midChkA C nodes a = true → 2 ≤ a →
      ∀ (r : ℝ), (a : ℝ) ≤ r → r ≤ (lastM nodes a : ℝ) → nodes ≠ [] →
        (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ w2StepAux (midProj nodes) a C 0 r) ∧
        w2D (r * 20) 20 ≤ w2StepAux (midProj nodes) a C 0 r - 3 / 100 * Real.exp (-(20 * (r - 1)))
  | [], a, _, _, r, _, _, hne => absurd rfl hne
  | (b, v, ep, ei) :: rest, a, h, ha, r, har, hrl, _ => by
      simp only [midChkA, Bool.and_eq_true] at h
      obtain ⟨⟨hn, hC⟩, hrest⟩ := h
      have hn' := hn
      simp only [nodeOKA, Bool.and_eq_true, decide_eq_true_eq] at hn'
      obtain ⟨⟨⟨⟨hab, ha2, hb3, hX1, hv⟩, _⟩, _⟩, _⟩ := hn'
      simp only [lastM] at hrl
      have hv' : (midValA a b ep ei : ℝ) + 1 / 10 ^ 7 ≤ (v : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 hv
        push_cast at this
        exact this
      have hk : 3 / 100 * Real.exp (-(20 * (r - 1))) ≤ 1 / 10 ^ 7 := by
        apply kappa_small
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha
        linarith
      by_cases hrb : r < (b : ℝ)
      · simp only [midProj, List.map_cons, w2StepAux, if_pos hrb]
        refine ⟨fun t ht => ?_, ?_⟩
        · exact (node_boundA hthL hbr hlev hn ht har hrb.le).trans (by linarith)
        · exact (node_boundA hthL hbr hlev hn (le_refl (20 : ℝ)) har hrb.le).trans (by linarith)
      · have hrb' : (b : ℝ) ≤ r := not_lt.1 hrb
        cases rest with
        | nil =>
            simp only [lastM] at hrl
            have hreq : r = (b : ℝ) := le_antisymm hrl hrb'
            have hCv : (v : ℝ) ≤ (C : ℝ) := by
              have : v ≤ C := by simpa using hC
              exact_mod_cast this
            simp only [midProj, List.map_cons, List.map_nil, w2StepAux, if_neg hrb]
            have e0 : (C : ℝ) * Real.exp (-((0 : ℚ) : ℝ) * (r - (b : ℝ))) = C := by simp
            rw [e0]
            refine ⟨fun t ht => ?_, ?_⟩
            · exact (node_boundA hthL hbr hlev hn ht har hreq.le).trans (by linarith)
            · exact (node_boundA hthL hbr hlev hn (le_refl (20 : ℝ)) har hreq.le).trans (by linarith)
        | cons n2 rest2 =>
            have hb2 : (2 : ℚ) ≤ b := by linarith
            have := midChkA_ok hthL hbr hlev C (n2 :: rest2) b hrest hb2 r hrb' hrl (by simp)
            have e : w2StepAux (midProj ((b, v, ep, ei) :: n2 :: rest2)) a C 0 r =
                w2StepAux (midProj (n2 :: rest2)) b C 0 r := by
              simp only [midProj, List.map_cons, w2StepAux, if_neg hrb]
            rw [e]
            exact this

end R1W

-- ===== NEW (t35): the final step function `fAbel` and the theorems =====

theorem mid_chkA_true' : R1W.midChkA R1W.vLastA R1W.midNodesA 2 = true := by decide +kernel
theorem midA_last : R1W.lastM R1W.midNodesA 2 = 3 := by decide +kernel
theorem midA_ne : R1W.midNodesA ≠ [] := by decide +kernel

theorem w20abel_key (r : ℝ) (h2 : 2 ≤ r) (h3 : r ≤ 3) :
    (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ fAbel r) ∧
    w2D (r * 20) 20 ≤ fAbel r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  have hl : (R1W.lastM R1W.midNodesA 2 : ℝ) = 3 := by rw [midA_last]; norm_num
  exact R1W.midChkA_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.vLastA R1W.midNodesA 2
    mid_chkA_true' (le_refl _) r (by push_cast; linarith) (by rw [hl]; exact h3) midA_ne

/-- `hD` of `w2_close` on `[2, 3]`, `t0 = 20`: no hypotheses beyond the ranges of `t` and `r`. -/
theorem w20abel_hD : ∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 2 ≤ r → r ≤ 3 → w2D (r * t) t ≤ fAbel r :=
  fun t ht r h2 h3 => (w20abel_key r h2 h3).1 t ht

/-- `hD0` of `w2_close` on `[2, 3]`: `t = t0 = 20` with the term `3/100 exp(-20 (r-1))`. -/
theorem w20abel_hD0 : ∀ r : ℝ, 2 ≤ r → r ≤ 3 →
    w2D (r * 20) 20 ≤ fAbel r - 3 / 100 * Real.exp (-(20 * (r - 1))) :=
  fun r h2 h3 => (w20abel_key r h2 h3).2

-- ----- `fAbel <= fAll` on `[2, 3]`: both are step functions with breakpoints in `(1/2000) Z` -----
/-- rational evaluation of a step function with constant tail. -/
def evalQ : List (ℚ × ℚ) → ℚ → ℚ → ℚ
  | [], C, _ => C
  | (b, v) :: rest, C, q => if q < b then v else evalQ rest C q

theorem evalQ_eq : ∀ (l : List (ℚ × ℚ)) (a C q : ℚ), w2StepAux l a C 0 (q : ℝ) = (evalQ l C q : ℝ)
  | [], a, C, q => by simp [w2StepAux, evalQ]
  | (b, v) :: rest, a, C, q => by
      simp only [w2StepAux, evalQ]
      by_cases h : q < b
      · have h' : (q : ℝ) < (b : ℝ) := by exact_mod_cast h
        simp [h, h']
      · have h' : ¬ (q : ℝ) < (b : ℝ) := by exact_mod_cast h
        simp only [h, h', if_false]
        exact evalQ_eq rest b C q

theorem step_round (N : ℕ) (hN : 0 < N) : ∀ (l : List (ℚ × ℚ)), (∀ p ∈ l, ∃ n : ℤ, p.1 * N = n) →
    ∀ (a C : ℚ) (x : ℝ), w2StepAux l a C 0 x = w2StepAux l a C 0 ((⌊(N : ℝ) * x⌋ : ℝ) / N)
  | [], _, a, C, x => by simp [w2StepAux]
  | (b, v) :: rest, hg, a, C, x => by
      simp only [w2StepAux]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      obtain ⟨n, hb⟩ := hg (b, v) (by simp)
      have hn : (b : ℝ) * N = (n : ℝ) := by
        have h2 := congrArg (fun q : ℚ => (q : ℝ)) hb
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h2
        linarith
      have hiff : x < b ↔ ((⌊(N : ℝ) * x⌋ : ℝ) / N) < b := by
        rw [div_lt_iff₀ hNr]
        constructor
        · intro hx
          have h1 : (N : ℝ) * x < (n : ℝ) := by
            have := mul_lt_mul_of_pos_left hx hNr
            linarith
          have h2 : ⌊(N : ℝ) * x⌋ < n := Int.floor_lt.2 h1
          have h3 : (⌊(N : ℝ) * x⌋ : ℝ) < (n : ℝ) := by exact_mod_cast h2
          linarith
        · intro h
          have h1 : (⌊(N : ℝ) * x⌋ : ℝ) < (n : ℝ) := by linarith
          have h2 : ⌊(N : ℝ) * x⌋ < n := by exact_mod_cast h1
          have h3 : (N : ℝ) * x < (n : ℝ) := Int.floor_lt.1 h2
          by_contra hx
          push Not at hx
          have := mul_le_mul_of_nonneg_left hx hNr.le
          linarith
      by_cases h : x < b
      · rw [if_pos h, if_pos (hiff.1 h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
        exact step_round N hN rest (fun p hp => hg p (by simp [hp])) b C x

/-- evaluation on the grid in `ℕ`: node `(B, V, _, _)` stands for `(B / D, V / 10^5)`, `k` for `k / 2000`. -/
def evalN (Dn : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], C, _ => C
  | n :: rest, C, k => if k * Dn < 2000 * n.1 then n.2.1 else evalN Dn rest C k

theorem evalQ_map (D : ℚ) (Dn : ℕ) (hD : 0 < Dn) (hDn : (Dn : ℚ) = D) (e1 e2 : ℕ × ℕ × ℕ × ℕ → ℚ)
    (C k : ℕ) : ∀ R : List (ℕ × ℕ × ℕ × ℕ),
    evalQ (R.map (fun n => ((n.1 : ℚ) / D, (n.2.1 : ℚ) / 100000, e1 n, e2 n)) |>.map (fun n => (n.1, n.2.1)))
      ((C : ℚ) / 100000) ((k : ℚ) / 2000) = (evalN Dn R C k : ℚ) / 100000
  | [] => by simp [evalQ, evalN]
  | n :: rest => by
      simp only [List.map_cons, evalQ, evalN]
      have hDr : (0 : ℚ) < Dn := by exact_mod_cast hD
      have hiff : ((k : ℚ) / 2000 < (n.1 : ℚ) / D) ↔ k * Dn < 2000 * n.1 := by
        rw [← hDn, div_lt_div_iff₀ (by norm_num) hDr]
        rw [mul_comm (2000 : ℕ) n.1]
        norm_cast
      by_cases h : k * Dn < 2000 * n.1
      · rw [if_pos (hiff.2 h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
        exact evalQ_map D Dn hD hDn e1 e2 C k rest

theorem grid_of (D : ℚ) (c : ℕ) (hD : 0 < D) (hDc : D * (c : ℚ) = 2000) (e1 e2 : ℕ × ℕ × ℕ × ℕ → ℚ)
    (R : List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ p ∈ (R.map (fun n => ((n.1 : ℚ) / D, (n.2.1 : ℚ) / 100000, e1 n, e2 n)) |>.map (fun n => (n.1, n.2.1))),
      ∃ m : ℤ, p.1 * ((2000 : ℕ) : ℚ) = m := by
  intro p hp
  simp only [List.map_map, List.mem_map, Function.comp] at hp
  obtain ⟨n, _, rfl⟩ := hp
  refine ⟨((n.1 * c : ℕ) : ℤ), ?_⟩
  have : ((2000 : ℕ) : ℚ) = D * c := by rw [hDc]; norm_num
  rw [this]
  push_cast
  field_simp

def cmpChk : Bool := (List.range 2001).all (fun j =>
  decide (evalN 2000 R1W.midRawA 10190 (4000 + j) ≤ evalN 200 R1W.midRaw 11090 (4000 + j)))

theorem cmpChk_true : cmpChk = true := by decide +kernel

theorem gridA : ∀ p ∈ R1W.midProj R1W.midNodesA, ∃ m : ℤ, p.1 * ((2000 : ℕ) : ℚ) = m :=
  grid_of 2000 1 (by norm_num) (by norm_num)
    (fun n => (R1W.levels2.getD n.2.2.1 (0, 0)).2) (fun n => (R1W.levels2.getD n.2.2.2 (0, 0)).2) R1W.midRawA

theorem gridO : ∀ p ∈ R1W.midProj R1W.midNodes, ∃ m : ℤ, p.1 * ((2000 : ℕ) : ℚ) = m :=
  grid_of 200 10 (by norm_num) (by norm_num)
    (fun n => (R1W.levels2.getD n.2.2.1 (0, 0)).2) (fun n => (R1W.levels2.getD n.2.2.2 (0, 0)).2) R1W.midRaw

theorem evalA_eq (k : ℕ) : evalQ (R1W.midProj R1W.midNodesA) ((10190 : ℕ) / 100000 : ℚ) ((k : ℚ) / 2000) =
    (evalN 2000 R1W.midRawA 10190 k : ℚ) / 100000 :=
  evalQ_map 2000 2000 (by norm_num) (by norm_num)
    (fun n => (R1W.levels2.getD n.2.2.1 (0, 0)).2) (fun n => (R1W.levels2.getD n.2.2.2 (0, 0)).2)
    10190 k R1W.midRawA

theorem evalO_eq (k : ℕ) : evalQ (R1W.midProj R1W.midNodes) ((11090 : ℕ) / 100000 : ℚ) ((k : ℚ) / 2000) =
    (evalN 200 R1W.midRaw 11090 k : ℚ) / 100000 :=
  evalQ_map 200 200 (by norm_num) (by norm_num)
    (fun n => (R1W.levels2.getD n.2.2.1 (0, 0)).2) (fun n => (R1W.levels2.getD n.2.2.2 (0, 0)).2)
    11090 k R1W.midRaw

theorem fAbel_le_fAll {r : ℝ} (h2 : 2 ≤ r) (h3 : r ≤ 3) : fAbel r ≤ fAll r := by
  have hlt : ¬ r < 9 / 5 := by linarith
  have hlt2 : ¬ r < 2 := by linarith
  have hfm : fAll r = w2StepAux (R1W.midProj R1W.midNodes) 2 R1W.vLast 0 r := by
    simp only [fAll, fMid, if_neg hlt, if_neg hlt2]
  rw [hfm]
  unfold fAbel
  rw [step_round 2000 (by norm_num) (R1W.midProj R1W.midNodesA) gridA 2 R1W.vLastA r,
    step_round 2000 (by norm_num) (R1W.midProj R1W.midNodes) gridO 2 R1W.vLast r]
  set k := ⌊((2000 : ℕ) : ℝ) * r⌋ with hk
  have hk1 : 4000 ≤ k := by
    rw [hk]; apply Int.le_floor.2; push_cast; linarith
  have hk2 : k ≤ 6000 := by
    have h6 : ((2000 : ℕ) : ℝ) * r < ((6001 : ℤ) : ℝ) := by push_cast; linarith
    have h7 : k < 6001 := Int.floor_lt.2 h6
    omega
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℤ) = 4000 + j := ⟨(k - 4000).toNat, by omega⟩
  have hjm : j ∈ List.range 2001 := by rw [List.mem_range]; omega
  have hq : ((k : ℝ) / ((2000 : ℕ) : ℝ)) = ((((4000 + j : ℕ) : ℚ) / 2000 : ℚ) : ℝ) := by
    have h' : (((4000 + j : ℕ) : ℚ)) = (k : ℚ) := by
      have : ((4000 + j : ℕ) : ℤ) = k := by push_cast; omega
      exact_mod_cast this
    rw [h']
    push_cast
    ring
  rw [hq, evalQ_eq, evalQ_eq]
  have e1 : R1W.vLastA = ((10190 : ℕ) / 100000 : ℚ) := by simp only [R1W.vLastA]; norm_num
  have e2 : R1W.vLast = ((11090 : ℕ) / 100000 : ℚ) := by simp only [R1W.vLast]; norm_num
  have hc := of_decide_eq_true ((List.all_eq_true.1 cmpChk_true) j hjm)
  have hcq : ((evalN 2000 R1W.midRawA 10190 (4000 + j) : ℕ) : ℚ) ≤
      ((evalN 200 R1W.midRaw 11090 (4000 + j) : ℕ) : ℚ) := by exact_mod_cast hc
  have key : evalQ (R1W.midProj R1W.midNodesA) R1W.vLastA (((4000 + j : ℕ) : ℚ) / 2000) ≤
      evalQ (R1W.midProj R1W.midNodes) R1W.vLast (((4000 + j : ℕ) : ℚ) / 2000) := by
    rw [e1, e2, evalA_eq, evalO_eq]
    exact div_le_div_of_nonneg_right hcq (by norm_num)
  exact_mod_cast key


