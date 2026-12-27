import parts.R5WinLow

/-!
# R5WinLow3 (task t79, package P8 of the many-file tree; module `parts.r5p8.R5WinLow3`)
Source: parts/w20low3/W20Low3HD2.lean.  Imports (R5): R5WinLow.  Exports: w20low3_hD2 (statement text = old).
Names of the other window modules: declarations shared by several old window files stand ONLY here / in R5WinFrame / R5WinSteps.
MEASURED (lean -o, scratch tree): 48.13 s, 5198008 KB peak RSS, exit 0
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

/-! ## The two premises as theorems of the library (from parts/LibFacts.lean, t2) -/

-- ===== text of parts/LibFacts.lean (t2), lines 28-272 =====
section LibFactsCopy
open Filter
open scoped Topology

namespace LibFacts

/-! ## The hypotheses of run 3, as theorems -/

end LibFacts
end LibFactsCopy

-- ===== text of parts/WayTwoWindowPrime.lean (t58), lines 45-568; its w2rho def (identical text) is the one above =====

/-! ## The join (new, t10) -/

open Finset
-- ===== from parts/t96/WindowLow2Full.lean (t96): Buchstab decomposition =====
-- ===== from t96: Abel summation with smooth weights, wl_prime_log =====

-- ===== from t96: lower layers =====
section WayTwoWindowLow2b
open Finset WayTwoPrimeWindow

section WayTwoWindowLow2Num
noncomputable section

-- ===== New in t25 =====
open Classical

/-! ## New in t25 (w20low): prime-only lower bound, three-term log bound, leaves -/

end
end WayTwoWindowLow2Num
end WayTwoWindowLow2b

section W3Low
open Finset WayTwoPrimeWindow
noncomputable section
open Classical

theorem w3_H_window {T y : ℝ} (hy : 0 < y) (hT : T ≤ y / 4) :
    ∑ q ∈ pw (y / 4) (4 * (y / 4)), (1 : ℝ) / q ≤ H T y := by
  unfold H
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨hq1, hq2, hqp⟩ := mem_pw (by positivity) hq
    rw [show 4 * (y / 4) = y by ring] at hq2
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hqp.two_le, (Nat.le_floor_iff hy.le).2 hq2⟩, by linarith, ?_⟩
    intro r hr hrq
    have : r = q := (Nat.prime_dvd_prime_iff_eq hr hqp).1 hrq
    subst this
    linarith
  · intro i _ _; positivity

theorem w3_H_two {T y a m : ℝ} (hT0 : 0 ≤ T) (hy : 0 < y) (hT : T ≤ y / 4)
    (hTa : T ≤ Real.exp a) (ham : a ≤ m) (ha0 : 0 ≤ a) (hm : Real.exp m * Real.exp m ≤ y) :
    ∑ q ∈ pw (y / 4) (4 * (y / 4)), (1 : ℝ) / q +
      ∑ q ∈ pw (Real.exp a) (Real.exp m), (1 : ℝ) / q * H ((q : ℝ) - 1 / 2) (y / q) ≤ H T y := by
  rw [wb_decomp T y hT0 hy.le]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hq1, hq2, hqp⟩ := mem_pw (by positivity) hq
      rw [show 4 * (y / 4) = y by ring] at hq2
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hqp.two_le, (Nat.le_floor_iff hy.le).2 hq2⟩, hqp, by linarith, by linarith⟩
    · intro i _ _; positivity
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hq1, hq2, hqp⟩ := mem_pw (Real.exp_pos _).le hq
      have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos _).le hq1
      have hm0 : 1 ≤ Real.exp m := Real.one_le_exp (by linarith)
      have hqq : (q : ℝ) * q ≤ y := by
        have : (q : ℝ) * q ≤ Real.exp m * Real.exp m := mul_le_mul hq2 hq2 hq0.le (Real.exp_pos _).le
        linarith
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      have hqy : (q : ℝ) ≤ y := by nlinarith
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hqp.two_le, (Nat.le_floor_iff hy.le).2 hqy⟩, hqp, by linarith, hqq⟩
    · intro q _ _
      have := H_nonneg ((q : ℝ) - 1 / 2) (y / q)
      positivity

theorem w3_per_p {t z s' m A1 A2 : ℝ} {p : ℕ} (ht : 20 ≤ t)
    (hp1 : Real.exp t < p) (hp2 : (p : ℝ) ≤ Real.exp s') (hs' : t ≤ s') (hs'm : s' ≤ m)
    (hz : 2 * m + Real.log 4 + s' ≤ z)
    (hth : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    (A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p) +
      ∑ q ∈ pw (Real.exp s') (Real.exp m), (1 / (q : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p - Real.log q)) ≤
    H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hp1
  have hp1' : (1 : ℝ) < p := by
    have := Real.one_le_exp (show 0 ≤ t by linarith); linarith
  have hlp : Real.log p ≤ s' := by
    have := Real.log_le_log hp0 hp2; rwa [Real.log_exp] at this
  set y := Real.exp z / p with hy
  have hy0 : 0 < y := by positivity
  have hly : Real.log y = z - Real.log p := by
    rw [hy, Real.log_div (Real.exp_pos z).ne' hp0.ne', Real.log_exp]
  have hy4 : y / 4 = Real.exp (z - Real.log p - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hp0, Real.exp_log (by norm_num), hy]
  have hlogy4 : Real.log (4 * (y / 4)) = z - Real.log p := by
    rw [show 4 * (y / 4) = y by ring, hly]
  have hm20 : 20 ≤ m := by linarith
  have hy20 : Real.exp 20 ≤ y / 4 := by
    rw [hy4]; apply Real.exp_le_exp.2; linarith
  have hy1 : 1 < y / 4 := lt_of_lt_of_le (by have := Real.add_one_le_exp (20 : ℝ); linarith) hy20
  have hfirst : (A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p) ≤
      ∑ q ∈ pw (y / 4) (4 * (y / 4)), (1 : ℝ) / q := by
    have := wp_inv_lower_k (A1 := A1) (A2 := A2) hy1 (by norm_num : (1 : ℝ) < 4)
      (fun u hu _ => hth u (hy20.trans hu))
    rwa [hlogy4] at this
  have hpy : (p : ℝ) - 1 / 2 ≤ y / 4 := by
    have : Real.exp m ≤ y / 4 := by
      rw [hy4]; apply Real.exp_le_exp.2; linarith
    have h2 : Real.exp s' ≤ Real.exp m := Real.exp_le_exp.2 hs'm
    linarith
  have hyy : Real.exp m * Real.exp m ≤ y := by
    rw [← Real.exp_add]
    have : y / 4 ≤ y := by linarith
    have h3 : Real.exp (m + m) ≤ y / 4 := by rw [hy4]; apply Real.exp_le_exp.2; linarith
    linarith
  have hsec : ∑ q ∈ pw (Real.exp s') (Real.exp m), (1 / (q : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p - Real.log q)) ≤
      ∑ q ∈ pw (Real.exp s') (Real.exp m), (1 : ℝ) / q * H ((q : ℝ) - 1 / 2) (y / q) := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq1, hq2, hqp⟩ := mem_pw (Real.exp_pos _).le hq
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos _).le hq1
    have hlq : Real.log q ≤ m := by
      have := Real.log_le_log hq0 hq2; rwa [Real.log_exp] at this
    have hlq' : s' ≤ Real.log q := by
      have := Real.log_le_log (Real.exp_pos _) hq1.le; rwa [Real.log_exp] at this
    set y' := y / q with hy'
    have hy'0 : 0 < y' := by positivity
    have hy'4 : y' / 4 = Real.exp (z - Real.log p - Real.log q - Real.log 4) := by
      rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hp0, Real.exp_log hq0,
        Real.exp_log (by norm_num), hy', hy]
    have hlogy'4 : Real.log (4 * (y' / 4)) = z - Real.log p - Real.log q := by
      rw [show 4 * (y' / 4) = y' by ring, hy', Real.log_div hy0.ne' hq0.ne', hly]
    have hqy : (q : ℝ) ≤ y' / 4 := by
      rw [hy'4]
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0).symm
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hy'20 : Real.exp 20 ≤ y' / 4 := by
      have : Real.exp 20 ≤ (q : ℝ) := by
        have : Real.exp 20 ≤ Real.exp s' := Real.exp_le_exp.2 (by linarith)
        linarith
      linarith
    have hy'1 : 1 < y' / 4 := lt_of_lt_of_le (by have := Real.add_one_le_exp (20 : ℝ); linarith) hy'20
    have h1 := wp_inv_lower_k (A1 := A1) (A2 := A2) hy'1 (by norm_num : (1 : ℝ) < 4)
      (fun u hu _ => hth u (hy'20.trans hu))
    rw [hlogy'4] at h1
    have h2 := w3_H_window (T := (q : ℝ) - 1 / 2) hy'0 (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hT := w3_H_two (T := (p : ℝ) - 1 / 2) (y := y) (a := s') (m := m) (by linarith) hy0 hpy
    (by linarith) hs'm (by linarith) hyy
  linarith

theorem w3_piece {t z s s' m A1 A2 : ℝ} (ht : 20 ≤ t) (hts : t ≤ s) (hss : s ≤ s') (hs'm : s' ≤ m)
    (hm : m = (z - Real.log 4 - s') / 2) (hc0 : 0 ≤ A1 * Real.log 4 - (A2 - A1))
    (hth : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    ∑ p ∈ pw (Real.exp s) (Real.exp s'), (1 / (p : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) +
      (A1 * Real.log (s' / s) - (A2 - A1) / s) *
        max 0 (A1 * ((A1 * Real.log 4 - (A2 - A1)) / (z - s)) *
            Real.log (m * (z - s - s') / ((z - s - m) * s')) -
          (A2 - A1) * ((A1 * Real.log 4 - (A2 - A1)) / (s' * (z - s - s')))) ≤
    ∑ p ∈ pw (Real.exp s) (Real.exp s'), (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs'0 : 0 < s' := by linarith
  have hw : z - s - m > 0 := by linarith
  set c0 := A1 * Real.log 4 - (A2 - A1) with hc0d
  set Mx := max 0 (A1 * (c0 / (z - s)) * Real.log (m * (z - s - s') / ((z - s - m) * s')) -
          (A2 - A1) * (c0 / (s' * (z - s - s')))) with hMx
  have hM0 : 0 ≤ Mx := le_max_left _ _
  have hSl := wl_prime_log (A1 := A1) (A2 := A2) hs0 hss
    (fun u hu _ => hth u (le_trans (Real.exp_le_exp.2 (by linarith)) hu))
  have hLay := (wh_layer (a := s') (m := m) (w := z - s) (c0 := c0) (A1 := A1) (A2 := A2) hs'0 hs'm
    (by linarith) hc0 (by
      intro u hu1 hu2
      have h1 : 0 < u := by linarith
      have h2 : 0 < z - s - u := by linarith
      nlinarith [mul_pos h1 h2])
    (fun u hu _ => hth u (le_trans (Real.exp_le_exp.2 (by linarith)) hu))).2
  have hper : ∀ p ∈ pw (Real.exp s) (Real.exp s'), (1 / (p : ℝ)) * (c0 / (z - Real.log p)) +
      (1 / (p : ℝ)) * Mx ≤ (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    intro p hp
    obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos _).le hp
    have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (Real.exp_pos _).le h1
    have hlp : s ≤ Real.log p := by
      have := Real.log_le_log (Real.exp_pos _) h1.le; rwa [Real.log_exp] at this
    have hlp' : Real.log p ≤ s' := by
      have := Real.log_le_log hp0 h2; rwa [Real.log_exp] at this
    have hper := w3_per_p (t := t) (z := z) (s' := s') (m := m) (A1 := A1) (A2 := A2) (p := p) ht
      (lt_of_le_of_lt (Real.exp_le_exp.2 hts) h1) h2 (by linarith) hs'm (by linarith) hth
    have hE : Mx ≤ ∑ q ∈ pw (Real.exp s') (Real.exp m), (1 / (q : ℝ)) *
        (c0 / (z - Real.log p - Real.log q)) := by
      apply max_le
      · apply Finset.sum_nonneg
        intro q hq
        obtain ⟨hq1, hq2, hqp⟩ := mem_pw (Real.exp_pos _).le hq
        have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos _).le hq1
        have hlq : Real.log q ≤ m := by
          have := Real.log_le_log hq0 hq2; rwa [Real.log_exp] at this
        have : 0 < z - Real.log p - Real.log q := by linarith
        positivity
      · refine le_trans hLay (Finset.sum_le_sum ?_)
        intro q hq
        obtain ⟨hq1, hq2, hqp⟩ := mem_pw (Real.exp_pos _).le hq
        have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos _).le hq1
        have hlq : Real.log q ≤ m := by
          have := Real.log_le_log hq0 hq2; rwa [Real.log_exp] at this
        have h3 : 0 < z - Real.log p - Real.log q := by linarith
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left hc0 h3
        linarith
    have : (1 / (p : ℝ)) * (c0 / (z - Real.log p)) + (1 / (p : ℝ)) * Mx ≤
        (1 / (p : ℝ)) * ((c0 / (z - Real.log p)) +
          ∑ q ∈ pw (Real.exp s') (Real.exp m), (1 / (q : ℝ)) *
            (c0 / (z - Real.log p - Real.log q))) := by
      rw [mul_add]
      have := mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
      linarith
    exact this.trans (mul_le_mul_of_nonneg_left hper (by positivity))
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hS' := mul_le_mul_of_nonneg_right hSl hM0
  linarith

theorem w3_part_eq (u : ℕ → ℝ) (hu : Monotone u) (g : ℕ → ℝ) (K : ℕ) :
    ∑ p ∈ pw (Real.exp (u 0)) (Real.exp (u K)), g p =
      ∑ i ∈ Finset.range K, ∑ p ∈ pw (Real.exp (u i)) (Real.exp (u (i + 1))), g p := by
  induction K with
  | zero => simp [w3_pw_self]
  | succ K ih =>
    rw [w3_pw_split (Real.exp_le_exp.2 (hu (Nat.zero_le K))) (Real.exp_le_exp.2 (hu (Nat.le_succ K))),
      Finset.sum_range_succ, ih]

theorem w3_one {t z A1 A2 : ℝ} {p : ℕ} (ht : 20 ≤ t) (hp1 : Real.exp t < p)
    (hp2 : (p : ℝ) ≤ Real.exp ((z - Real.log 4) / 2)) (hz : 2 * t + Real.log 4 ≤ z)
    (hth : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y) :
    (A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p) ≤ H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) hp1
  have hlp : Real.log p ≤ (z - Real.log 4) / 2 := by
    have := Real.log_le_log hp0 hp2; rwa [Real.log_exp] at this
  set y := Real.exp z / p with hy
  have hy0 : 0 < y := by positivity
  have hly : Real.log y = z - Real.log p := by
    rw [hy, Real.log_div (Real.exp_pos z).ne' hp0.ne', Real.log_exp]
  have hy4 : y / 4 = Real.exp (z - Real.log p - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hp0, Real.exp_log (by norm_num), hy]
  have hlogy4 : Real.log (4 * (y / 4)) = z - Real.log p := by
    rw [show 4 * (y / 4) = y by ring, hly]
  have hy20 : Real.exp 20 ≤ y / 4 := by
    rw [hy4]; apply Real.exp_le_exp.2; linarith
  have hy1 : 1 < y / 4 := lt_of_lt_of_le (by have := Real.add_one_le_exp (20 : ℝ); linarith) hy20
  have hfirst : (A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p) ≤
      ∑ q ∈ pw (y / 4) (4 * (y / 4)), (1 : ℝ) / q := by
    have := wp_inv_lower_k (A1 := A1) (A2 := A2) hy1 (by norm_num : (1 : ℝ) < 4)
      (fun u hu _ => hth u (hy20.trans hu))
    rwa [hlogy4] at this
  have hpy : (p : ℝ) - 1 / 2 ≤ y / 4 := by
    have : Real.exp ((z - Real.log 4) / 2) ≤ y / 4 := by
      rw [hy4]; apply Real.exp_le_exp.2; linarith
    linarith
  exact hfirst.trans (w3_H_window hy0 hpy)

/-- summand of the three-prime layer (one piece of the outer prime window). -/
def w3T (A1 A2 b z s s' : ℝ) : ℝ :=
  (A1 * Real.log (s' / s) - (A2 - A1) / s) *
    max 0 (A1 * ((A1 * b - (A2 - A1)) / (z - s)) *
        Real.log ((z - b - s') / 2 * (z - s - s') / ((z - s - (z - b - s') / 2) * s')) -
      (A2 - A1) * ((A1 * b - (A2 - A1)) / (s' * (z - s - s'))))

theorem w3_H_lower {t z A1 A2 A1P A2P yP : ℝ} (u : ℕ → ℝ) (K : ℕ) (ht : 20 ≤ t)
    (hz2 : 2 * t + Real.log 4 ≤ z) (hu0 : u 0 = t) (hu : Monotone u)
    (huK : 3 * u K + Real.log 4 ≤ z)
    (hc0 : 0 ≤ A1 * Real.log 4 - (A2 - A1))
    (hth : ∀ y : ℝ, Real.exp 20 ≤ y → A1 * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2 * y)
    (hyP : yP ≤ Real.exp (z - Real.log 4))
    (hthP : ∀ y : ℝ, yP ≤ y → A1P * y ≤ Chebyshev.theta y ∧ Chebyshev.theta y ≤ A2P * y) :
    wlBlo A1P A2P A1 A2 t z +
      ∑ i ∈ Finset.range K, w3T A1 A2 (Real.log 4) z (u i) (u (i + 1)) ≤
      H (Real.exp t) (Real.exp z) := by
  simp only [w3T]
  have hb0 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := wh_log4_lt
  have hT1 : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
  have hyt : Real.exp 20 ≤ Real.exp t := Real.exp_le_exp.2 ht
  rw [wb_decomp _ _ (by linarith) (Real.exp_pos z).le]
  unfold wlBlo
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
  have hmono : ∀ i j, i ≤ j → u i ≤ u j := fun i j h => hu h
  have hKm : u K ≤ (z - Real.log 4) / 2 := by
    have : 0 ≤ u K := by have := hmono 0 K (Nat.zero_le K); linarith
    linarith
  -- head: the pieces
  have hhead : ∑ p ∈ pw (Real.exp t) (Real.exp (u K)), (1 / (p : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) +
      ∑ i ∈ Finset.range K, (A1 * Real.log (u (i + 1) / u i) - (A2 - A1) / u i) *
        max 0 (A1 * ((A1 * Real.log 4 - (A2 - A1)) / (z - u i)) *
            Real.log ((z - Real.log 4 - u (i + 1)) / 2 * (z - u i - u (i + 1)) /
              ((z - u i - (z - Real.log 4 - u (i + 1)) / 2) * u (i + 1))) -
          (A2 - A1) * ((A1 * Real.log 4 - (A2 - A1)) / (u (i + 1) * (z - u i - u (i + 1))))) ≤
      ∑ p ∈ pw (Real.exp t) (Real.exp (u K)), (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    have e1 := w3_part_eq u hu (fun p => (1 / (p : ℝ)) * ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p))) K
    have e2 := w3_part_eq u hu (fun p => (1 / (p : ℝ)) * H ((p : ℝ) - 1 / 2) (Real.exp z / p)) K
    rw [hu0] at e1 e2
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hiK : i + 1 ≤ K := Finset.mem_range.1 hi
    have h0i : t ≤ u i := by have := hmono 0 i (Nat.zero_le i); rwa [hu0] at this
    have hii : u i ≤ u (i + 1) := hmono _ _ (Nat.le_succ i)
    have hiK' : u (i + 1) ≤ u K := hmono _ _ hiK
    have h0 : 0 ≤ u (i + 1) := by linarith
    exact w3_piece (t := t) (z := z) (s := u i) (s' := u (i + 1)) (m := (z - Real.log 4 - u (i + 1)) / 2)
      (A1 := A1) (A2 := A2) ht h0i hii (by linarith) rfl hc0 hth
  -- tail
  have htail : ∑ p ∈ pw (Real.exp (u K)) (Real.exp ((z - Real.log 4) / 2)), (1 / (p : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) ≤
      ∑ p ∈ pw (Real.exp (u K)) (Real.exp ((z - Real.log 4) / 2)), (1 / (p : ℝ)) *
        H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos _).le hp
    have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (Real.exp_pos _).le h1
    have hpt : Real.exp t < p := by
      have : Real.exp t ≤ Real.exp (u K) := Real.exp_le_exp.2 (by have := hmono 0 K (Nat.zero_le K); rwa [hu0] at this)
      linarith
    exact mul_le_mul_of_nonneg_left (w3_one ht hpt h2 hz2 hth) (by positivity)
  have hS2 : ∑ p ∈ pw (Real.exp t) (Real.exp ((z - Real.log 4) / 2)), (1 / (p : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) +
      ∑ i ∈ Finset.range K, (A1 * Real.log (u (i + 1) / u i) - (A2 - A1) / u i) *
        max 0 (A1 * ((A1 * Real.log 4 - (A2 - A1)) / (z - u i)) *
            Real.log ((z - Real.log 4 - u (i + 1)) / 2 * (z - u i - u (i + 1)) /
              ((z - u i - (z - Real.log 4 - u (i + 1)) / 2) * u (i + 1))) -
          (A2 - A1) * ((A1 * Real.log 4 - (A2 - A1)) / (u (i + 1) * (z - u i - u (i + 1))))) ≤
      ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    have hKt : Real.exp t ≤ Real.exp (u K) := Real.exp_le_exp.2 (by have := hmono 0 K (Nat.zero_le K); rwa [hu0] at this)
    have hKm' : Real.exp (u K) ≤ Real.exp ((z - Real.log 4) / 2) := Real.exp_le_exp.2 hKm
    have hsub : ∑ p ∈ pw (Real.exp t) (Real.exp ((z - Real.log 4) / 2)), (1 / (p : ℝ)) *
          H ((p : ℝ) - 1 / 2) (Real.exp z / p) ≤
        ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
          p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
          (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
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
    rw [w3_pw_split hKt hKm'] at hsub ⊢
    have := add_le_add hhead htail
    linarith
  have hnn : 0 ≤ ∑ p ∈ (Finset.Icc 2 ⌊Real.exp z⌋₊).filter (fun p : ℕ =>
        p.Prime ∧ Real.exp t < (p : ℝ) ∧ (p : ℝ) * p ≤ Real.exp z),
        (1 : ℝ) / p * H ((p : ℝ) - 1 / 2) (Real.exp z / p) := by
    apply Finset.sum_nonneg
    intro i _
    have := H_nonneg ((i : ℝ) - 1 / 2) (Real.exp z / i)
    positivity
  have hL := (wh_layer (a := t) (m := (z - Real.log 4) / 2) (w := z)
    (c0 := A1 * Real.log 4 - (A2 - A1)) (A1 := A1) (A2 := A2) (by linarith) (by linarith)
    (by linarith) hc0 (by intro s hs1 hs2; nlinarith)
    (fun u hu1 hu2 => hth u (hyt.trans hu1))).2
  have hS20 : 0 ≤ ∑ p ∈ pw (Real.exp t) (Real.exp ((z - Real.log 4) / 2)), (1 / (p : ℝ)) *
        ((A1 * Real.log 4 - (A2 - A1)) / (z - Real.log p)) := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨h1, h2, hpp⟩ := mem_pw (Real.exp_pos t).le hp
    have hp0 : (0 : ℝ) < p := lt_trans (Real.exp_pos t) h1
    have hlp : Real.log p ≤ (z - Real.log 4) / 2 := by
      have := Real.log_le_log hp0 h2; rwa [Real.log_exp] at this
    have : 0 < z - Real.log p := by linarith
    positivity
  rcases le_total 0 (A1 * (((A1 * Real.log 4 - (A2 - A1))) / z) *
        Real.log ((z - Real.log 4) / 2 * (z - t) / ((z - (z - Real.log 4) / 2) * t)) -
      (A2 - A1) * ((A1 * Real.log 4 - (A2 - A1)) / (t * (z - t)))) with hcase | hcase
  · rw [max_eq_right hcase]; linarith
  · rw [max_eq_left hcase]; linarith

theorem w3_Ylog {t r σ σ' a b bu L : ℝ} (ht : 20 ≤ t) (har : a ≤ r)
    (hσ : 1 ≤ σ) (hσσ : σ ≤ σ') (h3 : 3 * σ' ≤ a) (hb0 : 0 < b) (hbu : b ≤ bu)
    (hL : L ≤ Real.log ((a - σ') * (a - σ - σ' + bu / 20) / (σ' * (a + σ' - 2 * σ + 2 * (bu / 20))))) :
    L ≤ Real.log ((r * t + b - b - σ' * t) / 2 * (r * t + b - σ * t - σ' * t) /
            ((r * t + b - σ * t - (r * t + b - b - σ' * t) / 2) * (σ' * t))) := by
  have ht0 : 0 < t := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσ'0 : 0 < σ' := by linarith
  have hbu0 : 0 < bu := by linarith
  set u0 := bu / 20 with hu0
  have hu00 : 0 < u0 := by positivity
  have hbut : b ≤ u0 * t := by nlinarith
  set e := a - σ - σ' with hed
  set c := 2 * σ' - σ with hcd
  have hec : c ≤ e := by simp only [hed, hcd]; linarith
  have he0 : 0 < e := by simp only [hed]; nlinarith
  have hc00 : 0 < c := by simp only [hcd]; nlinarith
  have hrσ : σ' < r := by linarith
  set N := (r - σ - σ') * t + b with hN
  have hNe : e * t + b ≤ N := by
    simp only [hN, hed]; nlinarith
  have hN0 : 0 < N := by nlinarith
  have hYe : (r * t + b - b - σ' * t) / 2 * (r * t + b - σ * t - σ' * t) /
      ((r * t + b - σ * t - (r * t + b - b - σ' * t) / 2) * (σ' * t)) =
      (r - σ') / σ' * (N / (N + c * t + b)) := by
    have hD : N + c * t + b ≠ 0 := by
      have : 0 < c * t := by positivity
      linarith
    have e1 : r * t + b - σ * t - σ' * t = N := by simp only [hN]; ring
    have e2 : r * t + b - σ * t - (r * t + b - b - σ' * t) / 2 = (N + c * t + b) / 2 := by
      simp only [hN, hcd]; ring
    rw [e1, e2]
    field_simp
    ring
  have hq : (e + u0) / (e + c + 2 * u0) ≤ N / (N + c * t + b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (e + u0) * (c * t + b) ≤ (c + u0) * (e * t + b) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hec) (sub_nonneg.2 hbut)]
    have h2 : (c + u0) * (e * t + b) ≤ (c + u0) * N :=
      mul_le_mul_of_nonneg_left hNe (by positivity)
    nlinarith
  have hYge : (a - σ') * (a - σ - σ' + bu / 20) / (σ' * (a + σ' - 2 * σ + 2 * (bu / 20))) ≤
      (r - σ') / σ' * (N / (N + c * t + b)) := by
    have : (a - σ') * (a - σ - σ' + bu / 20) / (σ' * (a + σ' - 2 * σ + 2 * (bu / 20))) =
        (a - σ') / σ' * ((e + u0) / (e + c + 2 * u0)) := by
      have h4 : 0 < e + c + 2 * u0 := by positivity
      have h5 : a + σ' - 2 * σ + 2 * (bu / 20) = e + c + 2 * u0 := by
        simp only [hed, hcd, hu0]; ring
      rw [h5]
      simp only [hed, hu0]
      field_simp
    rw [this]
    apply mul_le_mul _ hq (by positivity) (by
      apply div_nonneg _ hσ'0.le; linarith)
    exact div_le_div_of_nonneg_right (by linarith) hσ'0.le
  rw [hYe]
  have hpos : 0 < (a - σ') * (a - σ - σ' + bu / 20) / (σ' * (a + σ' - 2 * σ + 2 * (bu / 20))) := by
    have h6 : 0 < a - σ' := by linarith
    have h7 : 0 < a - σ - σ' + bu / 20 := by linarith
    have h8 : 0 < a + σ' - 2 * σ + 2 * (bu / 20) := by linarith
    positivity
  exact hL.trans (Real.log_le_log hpos hYge)

theorem w3_tw {t r σ b' b bu : ℝ} (ht : 20 ≤ t) (hrb : r ≤ b') (hσr : σ < r) (hb0 : 0 < b)
    (hbu : b ≤ bu) :
    1 / (b' - σ + bu / 20) ≤ t / (r * t + b - σ * t) := by
  have ht0 : 0 < t := by linarith
  have hbu0 : 0 < bu := by linarith
  have hbut : b ≤ bu / 20 * t := by nlinarith
  have hw : r * t + b - σ * t = (r - σ) * t + b := by ring
  have hw0 : 0 < (r - σ) * t + b := by nlinarith
  rw [hw, div_le_div_iff₀ (by nlinarith) hw0]
  nlinarith

theorem w3_err {t r σ σ' a b bl A1 A2 c0u : ℝ} (ht : 20 ≤ t) (har : a ≤ r)
    (hσ : 1 ≤ σ) (hσσ : σ ≤ σ') (h3 : 3 * σ' ≤ a) (hbl0 : 0 < bl) (hbl : bl ≤ b)
    (hd : 0 ≤ A2 - A1) (hc0u : A1 * b - (A2 - A1) ≤ c0u) (hc0 : 0 ≤ A1 * b - (A2 - A1)) :
    t * ((A2 - A1) * ((A1 * b - (A2 - A1)) / (σ' * t * (r * t + b - σ * t - σ' * t)))) ≤
      (A2 - A1) * c0u / (σ' * ((a - σ - σ') * 20 + bl)) := by
  have ht0 : 0 < t := by linarith
  have hσ'0 : 0 < σ' := by linarith
  have he0 : 0 < a - σ - σ' := by nlinarith
  set N := (r - σ - σ') * t + b with hN
  have hNe : (a - σ - σ') * 20 + bl ≤ N := by simp only [hN]; nlinarith
  have hN0 : 0 < N := by nlinarith
  have hE : t * ((A2 - A1) * ((A1 * b - (A2 - A1)) / (σ' * t * (r * t + b - σ * t - σ' * t)))) =
      (A2 - A1) * (A1 * b - (A2 - A1)) / (σ' * N) := by
    have e1 : r * t + b - σ * t - σ' * t = N := by simp only [hN]; ring
    rw [e1]
    field_simp
  rw [hE]
  have h1 : (A2 - A1) * (A1 * b - (A2 - A1)) ≤ (A2 - A1) * c0u :=
    mul_le_mul_of_nonneg_left hc0u hd
  have hp : 0 < σ' * ((a - σ - σ') * 20 + bl) := by positivity
  calc (A2 - A1) * (A1 * b - (A2 - A1)) / (σ' * N) ≤ (A2 - A1) * c0u / (σ' * N) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hd (by linarith [mul_nonneg hd hd])) hp
        (mul_le_mul_of_nonneg_left hNe hσ'0.le)

/-- the pointwise numeric reduction of one piece (generic constants): `t * In ≥ J`. -/
theorem w3_In_gen {t r σ σ' a b' b bl bu A1 A2 L : ℝ} (ht : 20 ≤ t) (har : a ≤ r) (hrb : r ≤ b')
    (hσ : 1 ≤ σ) (hσσ : σ ≤ σ') (h3 : 3 * σ' ≤ a) (hbl0 : 0 < bl) (hbl : bl ≤ b) (hbu : b ≤ bu)
    (hA1 : 0 < A1) (hd : 0 ≤ A2 - A1) (hc0 : 0 < A1 * bl - (A2 - A1)) (hL0 : 0 ≤ L)
    (hL : L ≤ Real.log ((a - σ') * (a - σ - σ' + bu / 20) / (σ' * (a + σ' - 2 * σ + 2 * (bu / 20))))) :
    A1 * (A1 * bl - (A2 - A1)) * L / (b' - σ + bu / 20) -
        (A2 - A1) * (A1 * bu - (A2 - A1)) / (σ' * ((a - σ - σ') * 20 + bl)) ≤
      t * (A1 * ((A1 * b - (A2 - A1)) / (r * t + b - σ * t)) *
          Real.log ((r * t + b - b - σ' * t) / 2 * (r * t + b - σ * t - σ' * t) /
            ((r * t + b - σ * t - (r * t + b - b - σ' * t) / 2) * (σ' * t))) -
        (A2 - A1) * ((A1 * b - (A2 - A1)) / (σ' * t * (r * t + b - σ * t - σ' * t)))) := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  have hlogY := w3_Ylog (t := t) (r := r) (σ := σ) (σ' := σ') (a := a) (b := b) (bu := bu) (L := L)
    ht har hσ hσσ h3 hb0 hbu hL
  have hσr : σ < r := by linarith
  have ht1 := w3_tw (t := t) (r := r) (σ := σ) (b' := b') (b := b) (bu := bu) ht hrb hσr hb0 hbu
  have hc0b : A1 * bl - (A2 - A1) ≤ A1 * b - (A2 - A1) := by
    have := mul_le_mul_of_nonneg_left hbl hA1.le; linarith
  have hc0u : A1 * b - (A2 - A1) ≤ A1 * bu - (A2 - A1) := by
    have := mul_le_mul_of_nonneg_left hbu hA1.le; linarith
  have hc0p : 0 < A1 * b - (A2 - A1) := by linarith
  have hE := w3_err (t := t) (r := r) (σ := σ) (σ' := σ') (a := a) (b := b) (bl := bl) (A1 := A1)
    (A2 := A2) (c0u := A1 * bu - (A2 - A1)) ht har hσ hσσ h3 hbl0 hbl hd hc0u hc0p.le
  have hw0 : 0 < r * t + b - σ * t := by nlinarith
  have hLg := hL0.trans hlogY
  have hM1 : A1 * (A1 * bl - (A2 - A1)) * L / (b' - σ + bu / 20) ≤
      t * (A1 * ((A1 * b - (A2 - A1)) / (r * t + b - σ * t)) *
          Real.log ((r * t + b - b - σ' * t) / 2 * (r * t + b - σ * t - σ' * t) /
            ((r * t + b - σ * t - (r * t + b - b - σ' * t) / 2) * (σ' * t)))) := by
    set Lg := Real.log ((r * t + b - b - σ' * t) / 2 * (r * t + b - σ * t - σ' * t) /
            ((r * t + b - σ * t - (r * t + b - b - σ' * t) / 2) * (σ' * t))) with hLgd
    have e : t * (A1 * ((A1 * b - (A2 - A1)) / (r * t + b - σ * t)) * Lg) =
        A1 * (A1 * b - (A2 - A1)) * (t / (r * t + b - σ * t)) * Lg := by
      field_simp
    rw [e]
    have e2 : A1 * (A1 * bl - (A2 - A1)) * L / (b' - σ + bu / 20) =
        A1 * (A1 * bl - (A2 - A1)) * (1 / (b' - σ + bu / 20)) * L := by ring
    rw [e2]
    have hA : A1 * (A1 * bl - (A2 - A1)) ≤ A1 * (A1 * b - (A2 - A1)) :=
      mul_le_mul_of_nonneg_left hc0b hA1.le
    have hA0 : 0 ≤ A1 * (A1 * bl - (A2 - A1)) := mul_nonneg hA1.le hc0.le
    have hp : 0 ≤ 1 / (b' - σ + bu / 20) := by
      apply div_nonneg zero_le_one
      have : 0 < bu := by linarith
      nlinarith
    have hq0 : 0 ≤ t / (r * t + b - σ * t) := by positivity
    calc A1 * (A1 * bl - (A2 - A1)) * (1 / (b' - σ + bu / 20)) * L
        ≤ A1 * (A1 * b - (A2 - A1)) * (t / (r * t + b - σ * t)) * L :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA ht1 hp (by positivity)) hL0
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogY (by positivity)
  rw [mul_sub t]
  linarith

/-- numeric certificate `J` of the inner sum of one piece. -/
def w3J (σ σ' a b' : ℝ) : ℝ :=
  39 / 40 * (39 / 40 * (138629 / 100000) - (10272 / 10000 - 39 / 40)) *
      w20Ser ((a - σ') * (a - σ - σ' + (13863 / 10000) / 20) /
        (σ' * (a + σ' - 2 * σ + 2 * ((13863 / 10000) / 20)))) / (b' - σ + (13863 / 10000) / 20) -
    (10272 / 10000 - 39 / 40) * (39 / 40 * (13863 / 10000) - (10272 / 10000 - 39 / 40)) /
      (σ' * ((a - σ - σ') * 20 + 138629 / 100000))

/-- numeric certificate of one piece (outer sum `S` times inner `J`). -/
def w3V (σ σ' a b' : ℝ) : ℝ :=
  (39 / 40 * w20Ser (σ' / σ) - (10272 / 10000 - 39 / 40) / (20 * σ)) * max 0 (w3J σ σ' a b')

theorem w3_piece_num {t r σ σ' a b' : ℝ} (ht : 20 ≤ t) (har : a ≤ r) (hrb : r ≤ b')
    (hσ : 1 ≤ σ) (hσσ : σ ≤ σ') (h3 : 3 * σ' ≤ a)
    (hS : 0 ≤ 39 / 40 * w20Ser (σ' / σ) - (10272 / 10000 - 39 / 40) / (20 * σ))
    (hY : 1 ≤ (a - σ') * (a - σ - σ' + (13863 / 10000) / 20) /
        (σ' * (a + σ' - 2 * σ + 2 * ((13863 / 10000) / 20)))) :
    w3V σ σ' a b' ≤ t * w3T (39 / 40) (10272 / 10000) (Real.log 4) (r * t + Real.log 4) (σ * t) (σ' * t) := by
  simp only [w3T]
  have ht0 : 0 < t := by linarith
  have hσ0 : 0 < σ := by linarith
  have hl1 : (138629 / 100000 : ℝ) < Real.log 4 := by have := wl_log4_gt; norm_num at this ⊢; linarith
  have hl2 : Real.log 4 < (13863 / 10000 : ℝ) := by have := wh_log4_lt; norm_num at this ⊢; linarith
  have hYpos : 0 ≤ w20Ser ((a - σ') * (a - σ - σ' + (13863 / 10000) / 20) /
        (σ' * (a + σ' - 2 * σ + 2 * ((13863 / 10000) / 20)))) := w20Ser_nonneg hY
  have hJ := w3_In_gen (t := t) (r := r) (σ := σ) (σ' := σ') (a := a) (b' := b') (b := Real.log 4)
    (bl := 138629 / 100000) (bu := 13863 / 10000) (A1 := 39 / 40) (A2 := 10272 / 10000)
    (L := w20Ser ((a - σ') * (a - σ - σ' + (13863 / 10000) / 20) /
        (σ' * (a + σ' - 2 * σ + 2 * ((13863 / 10000) / 20)))))
    ht har hrb hσ hσσ h3 (by norm_num) hl1.le hl2.le (by norm_num) (by norm_num) (by norm_num) hYpos
    (w20Ser_le_log hY)
  set In := (39 / 40 * ((39 / 40 * Real.log 4 - (10272 / 10000 - 39 / 40)) /
            (r * t + Real.log 4 - σ * t)) *
          Real.log ((r * t + Real.log 4 - Real.log 4 - σ' * t) / 2 *
            (r * t + Real.log 4 - σ * t - σ' * t) /
            ((r * t + Real.log 4 - σ * t - (r * t + Real.log 4 - Real.log 4 - σ' * t) / 2) *
              (σ' * t))) -
        (10272 / 10000 - 39 / 40) * ((39 / 40 * Real.log 4 - (10272 / 10000 - 39 / 40)) /
          (σ' * t * (r * t + Real.log 4 - σ * t - σ' * t)))) with hIn
  have hJ' : w3J σ σ' a b' ≤ t * In := hJ
  have hM0 : 0 ≤ t * max 0 In := mul_nonneg ht0.le (le_max_left _ _)
  have hM1 : max 0 (w3J σ σ' a b') ≤ t * max 0 In := by
    apply max_le hM0
    exact hJ'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0.le)
  have hlogS : Real.log (σ' * t / (σ * t)) = Real.log (σ' / σ) := by
    rw [mul_div_mul_right _ _ ht0.ne']
  have hSl : 39 / 40 * w20Ser (σ' / σ) - (10272 / 10000 - 39 / 40) / (20 * σ) ≤
      39 / 40 * Real.log (σ' * t / (σ * t)) - (10272 / 10000 - 39 / 40) / (σ * t) := by
    rw [hlogS]
    have h1 : w20Ser (σ' / σ) ≤ Real.log (σ' / σ) := w20Ser_le_log (by
      rw [le_div_iff₀ hσ0]; linarith)
    have h2 : (10272 / 10000 - 39 / 40 : ℝ) / (σ * t) ≤ (10272 / 10000 - 39 / 40) / (20 * σ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  calc w3V σ σ' a b' = (39 / 40 * w20Ser (σ' / σ) - (10272 / 10000 - 39 / 40) / (20 * σ)) *
        max 0 (w3J σ σ' a b') := rfl
    _ ≤ (39 / 40 * w20Ser (σ' / σ) - (10272 / 10000 - 39 / 40) / (20 * σ)) * (t * max 0 In) :=
        mul_le_mul_of_nonneg_left hM1 hS
    _ ≤ (39 / 40 * Real.log (σ' * t / (σ * t)) - (10272 / 10000 - 39 / 40) / (σ * t)) *
        (t * max 0 In) := mul_le_mul_of_nonneg_right hSl hM0
    _ = _ := by ring

def w3sg (i : ℕ) : ℝ := 1 + (i : ℝ) / 20

def w3ok (a : ℝ) (i : ℕ) : Prop :=
  3 * w3sg (i + 1) ≤ a ∧
  0 ≤ 39 / 40 * w20Ser (w3sg (i + 1) / w3sg i) - (10272 / 10000 - 39 / 40) / (20 * w3sg i) ∧
  1 ≤ (a - w3sg (i + 1)) * (a - w3sg i - w3sg (i + 1) + (13863 / 10000) / 20) /
    (w3sg (i + 1) * (a + w3sg (i + 1) - 2 * w3sg i + 2 * ((13863 / 10000) / 20)))

theorem w3sg_mono : Monotone w3sg := by
  intro i j h
  unfold w3sg
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  linarith

theorem w3_leaf {t r a b' x : ℝ} (K : ℕ) (ht : 20 ≤ t) (ha : 3 < a) (har : a ≤ r) (hrb : r ≤ b')
    (hK : 3 * w3sg K ≤ a)
    (hY1 : 1 ≤ a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))
    (hpc : ∀ i : ℕ, i < K → w3ok a i)
    (hx : 78 / 100 * (1 - x) ≤
      (1 - 1 / (40 * a)) * (2 * (138629 / 100000) / (2 * b' + (138629 / 100000) / 20)) -
        (10272 / 10000 - (1 - 1 / (40 * a))) / a +
      (39 / 40 * (39 / 40 * (138629 / 100000) - (10272 / 10000 - 39 / 40)) *
          w20Ser (a - 1 - 13863 / 10000 * (b' - 2) / (20 * b')) / (b' + (13863 / 10000) / 20) -
        (10272 / 10000 - 39 / 40) * (39 / 40 * (13863 / 10000) - (10272 / 10000 - 39 / 40)) /
          ((a - 1) * 20 + 138629 / 100000)) +
      ∑ i ∈ Finset.range K, w3V (w3sg i) (w3sg (i + 1)) a b') :
    -x ≤ w2D (r * t + Real.log 4) t := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < a := by linarith
  have hl1 : (138629 / 100000 : ℝ) < Real.log 4 := by have := wl_log4_gt; norm_num at this ⊢; linarith
  set A1P : ℝ := 1 - 1 / (40 * a) with hA1P
  have hA1 : A1P * (2 * (20 * a)) ≤ 2 * (20 * a) - 1 := by
    have : A1P * (2 * (20 * a)) = 2 * (20 * a) - 1 := by simp only [hA1P]; field_simp; ring
    linarith
  have hA0 : 0 ≤ A1P := by
    have : 1 / (40 * a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simp only [hA1P]; linarith
  have hd0 : 0 ≤ (10272 / 10000 : ℝ) - A1P := by
    have : 0 < 1 / (40 * a) := by positivity
    simp only [hA1P]; linarith
  have hK3 := w20_K3 (t := t) (r := r) (a := a) (b' := b') (A1P := A1P)
    (L := w20Ser (a - 1 - 13863 / 10000 * (b' - 2) / (20 * b'))) ht (by linarith) har hrb hA0 hd0
    (w20Ser_nonneg hY1) (by linarith) (w20Ser_le_log hY1)
  have hat : 20 * a ≤ r * t := by nlinarith
  have hthP := w20_pair (k := 20 * a) (A := A1P) (by linarith) hA1
  have hyP : Real.exp (20 * a) ≤ Real.exp (r * t + Real.log 4 - Real.log 4) := by
    apply Real.exp_le_exp.2; linarith
  have hmono : Monotone (fun i : ℕ => w3sg i * t) := fun i j h =>
    mul_le_mul_of_nonneg_right (w3sg_mono h) ht0.le
  have hKt : 3 * (w3sg K * t) + Real.log 4 ≤ r * t + Real.log 4 := by
    have : 3 * w3sg K * t ≤ a * t := mul_le_mul_of_nonneg_right hK ht0.le
    nlinarith
  have hH := w3_H_lower (t := t) (z := r * t + Real.log 4) (A1 := 39 / 40) (A2 := 10272 / 10000)
    (A1P := A1P) (A2P := 10272 / 10000) (yP := Real.exp (20 * a)) (fun i : ℕ => w3sg i * t) K ht
    (by nlinarith) (by simp [w3sg]) hmono hKt (by linarith) wj_hth hyP hthP
  have hD := w20_D_of_H ht hH
  have hsum : ∑ i ∈ Finset.range K, w3V (w3sg i) (w3sg (i + 1)) a b' ≤
      t * ∑ i ∈ Finset.range K, w3T (39 / 40) (10272 / 10000) (Real.log 4) (r * t + Real.log 4)
        (w3sg i * t) (w3sg (i + 1) * t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hpc i (Finset.mem_range.1 hi)
    have hi1 : (i : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.1 hi
    have hs1 : 1 ≤ w3sg i := by unfold w3sg; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have hs2 : w3sg i ≤ w3sg (i + 1) := w3sg_mono (Nat.le_succ i)
    exact w3_piece_num ht har hrb hs1 hs2 h1 h2 h3
  have hD' : 1 - x ≤ t * (wlBlo A1P (10272 / 10000) (39 / 40) (10272 / 10000) t (r * t + Real.log 4) +
      ∑ i ∈ Finset.range K, w3T (39 / 40) (10272 / 10000) (Real.log 4) (r * t + Real.log 4)
        (w3sg i * t) (w3sg (i + 1) * t)) / (78 / 100) := by
    rw [le_div_iff₀ (by norm_num), mul_add]
    linarith
  linarith

theorem w20low3X_le {r : ℝ} (_ : 3 ≤ r) (_ : r ≤ 21 / 5) : w20low3X r ≤ w20X r := by
  unfold w20low3X
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem X3_le : ∀ r : ℝ, 3 ≤ r → r ≤ 21 / 5 → w20low3X r ≤ w20X r :=
  fun _ h1 h2 => w20low3X_le h1 h2

theorem w3_n0 {t r : ℝ} (ht : 20 ≤ t) (hl : (80/25 : ℝ) ≤ r) (hr : r ≤ (81/25 : ℝ)) :
    -(477/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (80/25 : ℝ)) (b' := (81/25 : ℝ)) 1 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n1 {t r : ℝ} (ht : 20 ≤ t) (hl : (81/25 : ℝ) ≤ r) (hr : r ≤ (82/25 : ℝ)) :
    -(241/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (81/25 : ℝ)) (b' := (82/25 : ℝ)) 1 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n2 {t r : ℝ} (ht : 20 ≤ t) (hl : (82/25 : ℝ) ≤ r) (hr : r ≤ (83/25 : ℝ)) :
    -(39/400 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (82/25 : ℝ)) (b' := (83/25 : ℝ)) 1 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n3 {t r : ℝ} (ht : 20 ≤ t) (hl : (83/25 : ℝ) ≤ r) (hr : r ≤ (84/25 : ℝ)) :
    -(197/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (83/25 : ℝ)) (b' := (84/25 : ℝ)) 2 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n4 {t r : ℝ} (ht : 20 ≤ t) (hl : (84/25 : ℝ) ≤ r) (hr : r ≤ (85/25 : ℝ)) :
    -(99/1000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (84/25 : ℝ)) (b' := (85/25 : ℝ)) 2 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n5 {t r : ℝ} (ht : 20 ≤ t) (hl : (85/25 : ℝ) ≤ r) (hr : r ≤ (86/25 : ℝ)) :
    -(997/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (85/25 : ℝ)) (b' := (86/25 : ℝ)) 2 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n6 {t r : ℝ} (ht : 20 ≤ t) (hl : (86/25 : ℝ) ≤ r) (hr : r ≤ (87/25 : ℝ)) :
    -(503/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (86/25 : ℝ)) (b' := (87/25 : ℝ)) 2 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n7 {t r : ℝ} (ht : 20 ≤ t) (hl : (87/25 : ℝ) ≤ r) (hr : r ≤ (88/25 : ℝ)) :
    -(253/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (87/25 : ℝ)) (b' := (88/25 : ℝ)) 3 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n8 {t r : ℝ} (ht : 20 ≤ t) (hl : (88/25 : ℝ) ≤ r) (hr : r ≤ (89/25 : ℝ)) :
    -(127/1250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (88/25 : ℝ)) (b' := (89/25 : ℝ)) 3 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n9 {t r : ℝ} (ht : 20 ≤ t) (hl : (89/25 : ℝ) ≤ r) (hr : r ≤ (90/25 : ℝ)) :
    -(1021/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (89/25 : ℝ)) (b' := (90/25 : ℝ)) 3 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n10 {t r : ℝ} (ht : 20 ≤ t) (hl : (90/25 : ℝ) ≤ r) (hr : r ≤ (91/25 : ℝ)) :
    -(1029/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (90/25 : ℝ)) (b' := (91/25 : ℝ)) 4 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n11 {t r : ℝ} (ht : 20 ≤ t) (hl : (91/25 : ℝ) ≤ r) (hr : r ≤ (92/25 : ℝ)) :
    -(1031/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (91/25 : ℝ)) (b' := (92/25 : ℝ)) 4 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n12 {t r : ℝ} (ht : 20 ≤ t) (hl : (92/25 : ℝ) ≤ r) (hr : r ≤ (93/25 : ℝ)) :
    -(207/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (92/25 : ℝ)) (b' := (93/25 : ℝ)) 4 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n13 {t r : ℝ} (ht : 20 ≤ t) (hl : (93/25 : ℝ) ≤ r) (hr : r ≤ (94/25 : ℝ)) :
    -(13/125 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (93/25 : ℝ)) (b' := (94/25 : ℝ)) 4 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n14 {t r : ℝ} (ht : 20 ≤ t) (hl : (94/25 : ℝ) ≤ r) (hr : r ≤ (95/25 : ℝ)) :
    -(523/5000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (94/25 : ℝ)) (b' := (95/25 : ℝ)) 5 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n15 {t r : ℝ} (ht : 20 ≤ t) (hl : (95/25 : ℝ) ≤ r) (hr : r ≤ (96/25 : ℝ)) :
    -(131/1250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (95/25 : ℝ)) (b' := (96/25 : ℝ)) 5 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n16 {t r : ℝ} (ht : 20 ≤ t) (hl : (96/25 : ℝ) ≤ r) (hr : r ≤ (97/25 : ℝ)) :
    -(1051/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (96/25 : ℝ)) (b' := (97/25 : ℝ)) 5 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n17 {t r : ℝ} (ht : 20 ≤ t) (hl : (97/25 : ℝ) ≤ r) (hr : r ≤ (98/25 : ℝ)) :
    -(1057/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (97/25 : ℝ)) (b' := (98/25 : ℝ)) 5 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n18 {t r : ℝ} (ht : 20 ≤ t) (hl : (98/25 : ℝ) ≤ r) (hr : r ≤ (99/25 : ℝ)) :
    -(1061/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (98/25 : ℝ)) (b' := (99/25 : ℝ)) 6 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n19 {t r : ℝ} (ht : 20 ≤ t) (hl : (99/25 : ℝ) ≤ r) (hr : r ≤ (100/25 : ℝ)) :
    -(133/1250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (99/25 : ℝ)) (b' := (100/25 : ℝ)) 6 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n20 {t r : ℝ} (ht : 20 ≤ t) (hl : (100/25 : ℝ) ≤ r) (hr : r ≤ (101/25 : ℝ)) :
    -(267/2500 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (100/25 : ℝ)) (b' := (101/25 : ℝ)) 6 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n21 {t r : ℝ} (ht : 20 ≤ t) (hl : (101/25 : ℝ) ≤ r) (hr : r ≤ (102/25 : ℝ)) :
    -(1073/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (101/25 : ℝ)) (b' := (102/25 : ℝ)) 6 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n22 {t r : ℝ} (ht : 20 ≤ t) (hl : (102/25 : ℝ) ≤ r) (hr : r ≤ (103/25 : ℝ)) :
    -(1077/10000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (102/25 : ℝ)) (b' := (103/25 : ℝ)) 7 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n23 {t r : ℝ} (ht : 20 ≤ t) (hl : (103/25 : ℝ) ≤ r) (hr : r ≤ (104/25 : ℝ)) :
    -(27/250 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (103/25 : ℝ)) (b' := (104/25 : ℝ)) 7 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

theorem w3_n24 {t r : ℝ} (ht : 20 ≤ t) (hl : (104/25 : ℝ) ≤ r) (hr : r ≤ (105/25 : ℝ)) :
    -(217/2000 : ℝ) ≤ w2D (r * t + Real.log 4) t := by
  refine w3_leaf (a := (104/25 : ℝ)) (b' := (105/25 : ℝ)) 7 ht (by norm_num) hl hr (by norm_num [w3sg])
    (by norm_num) (fun i hi => by interval_cases i <;> norm_num [w3ok, w3sg, w20Ser]) ?_
  norm_num [Finset.sum_range_succ, w3V, w3J, w3sg, w20Ser, max_def]

/-- MAIN RESULT: `hD2` on `[3, 21/5]` with the explicit step function `w20low3X`. -/
theorem w20low3_hD2 {t r : ℝ} (ht : 20 ≤ t) (hr1 : 3 ≤ r) (hr2 : r ≤ 21 / 5) :
    -w20low3X r ≤ w2D (r * t + Real.log 4) t := by
  have hold := w20low_hD2 ht (by linarith) hr2
  by_cases h0 : r ≤ 16 / 5
  · have : w20low3X r = w20X r := by simp [w20low3X, h0]
    rw [this]; exact hold
  · have e0 : w20low3X r = min (w20X r) (w3S r) := by simp [w20low3X, h0]
    rw [e0]
    rcases min_choice (w20X r) (w3S r) with hm | hm
    · rw [hm]; exact hold
    · rw [hm]
      by_cases c0 : r ≤ (81/25 : ℝ)
      · have e : w3S r = (477/5000 : ℝ) := by simp only [w3S, h0, c0, ↓reduceIte]
        rw [e]; exact w3_n0 ht (by linarith) c0
      by_cases c1 : r ≤ (82/25 : ℝ)
      · have e : w3S r = (241/2500 : ℝ) := by simp only [w3S, h0, c0, c1, ↓reduceIte]
        rw [e]; exact w3_n1 ht (by linarith) c1
      by_cases c2 : r ≤ (83/25 : ℝ)
      · have e : w3S r = (39/400 : ℝ) := by simp only [w3S, h0, c0, c1, c2, ↓reduceIte]
        rw [e]; exact w3_n2 ht (by linarith) c2
      by_cases c3 : r ≤ (84/25 : ℝ)
      · have e : w3S r = (197/2000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, ↓reduceIte]
        rw [e]; exact w3_n3 ht (by linarith) c3
      by_cases c4 : r ≤ (85/25 : ℝ)
      · have e : w3S r = (99/1000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, ↓reduceIte]
        rw [e]; exact w3_n4 ht (by linarith) c4
      by_cases c5 : r ≤ (86/25 : ℝ)
      · have e : w3S r = (997/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, ↓reduceIte]
        rw [e]; exact w3_n5 ht (by linarith) c5
      by_cases c6 : r ≤ (87/25 : ℝ)
      · have e : w3S r = (503/5000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, ↓reduceIte]
        rw [e]; exact w3_n6 ht (by linarith) c6
      by_cases c7 : r ≤ (88/25 : ℝ)
      · have e : w3S r = (253/2500 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
        rw [e]; exact w3_n7 ht (by linarith) c7
      by_cases c8 : r ≤ (89/25 : ℝ)
      · have e : w3S r = (127/1250 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]
        rw [e]; exact w3_n8 ht (by linarith) c8
      by_cases c9 : r ≤ (90/25 : ℝ)
      · have e : w3S r = (1021/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ↓reduceIte]
        rw [e]; exact w3_n9 ht (by linarith) c9
      by_cases c10 : r ≤ (91/25 : ℝ)
      · have e : w3S r = (1029/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, ↓reduceIte]
        rw [e]; exact w3_n10 ht (by linarith) c10
      by_cases c11 : r ≤ (92/25 : ℝ)
      · have e : w3S r = (1031/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ↓reduceIte]
        rw [e]; exact w3_n11 ht (by linarith) c11
      by_cases c12 : r ≤ (93/25 : ℝ)
      · have e : w3S r = (207/2000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ↓reduceIte]
        rw [e]; exact w3_n12 ht (by linarith) c12
      by_cases c13 : r ≤ (94/25 : ℝ)
      · have e : w3S r = (13/125 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ↓reduceIte]
        rw [e]; exact w3_n13 ht (by linarith) c13
      by_cases c14 : r ≤ (95/25 : ℝ)
      · have e : w3S r = (523/5000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, ↓reduceIte]
        rw [e]; exact w3_n14 ht (by linarith) c14
      by_cases c15 : r ≤ (96/25 : ℝ)
      · have e : w3S r = (131/1250 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, ↓reduceIte]
        rw [e]; exact w3_n15 ht (by linarith) c15
      by_cases c16 : r ≤ (97/25 : ℝ)
      · have e : w3S r = (1051/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, ↓reduceIte]
        rw [e]; exact w3_n16 ht (by linarith) c16
      by_cases c17 : r ≤ (98/25 : ℝ)
      · have e : w3S r = (1057/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, ↓reduceIte]
        rw [e]; exact w3_n17 ht (by linarith) c17
      by_cases c18 : r ≤ (99/25 : ℝ)
      · have e : w3S r = (1061/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, ↓reduceIte]
        rw [e]; exact w3_n18 ht (by linarith) c18
      by_cases c19 : r ≤ (100/25 : ℝ)
      · have e : w3S r = (133/1250 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, ↓reduceIte]
        rw [e]; exact w3_n19 ht (by linarith) c19
      by_cases c20 : r ≤ (101/25 : ℝ)
      · have e : w3S r = (267/2500 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, ↓reduceIte]
        rw [e]; exact w3_n20 ht (by linarith) c20
      by_cases c21 : r ≤ (102/25 : ℝ)
      · have e : w3S r = (1073/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, ↓reduceIte]
        rw [e]; exact w3_n21 ht (by linarith) c21
      by_cases c22 : r ≤ (103/25 : ℝ)
      · have e : w3S r = (1077/10000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, ↓reduceIte]
        rw [e]; exact w3_n22 ht (by linarith) c22
      by_cases c23 : r ≤ (104/25 : ℝ)
      · have e : w3S r = (27/250 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, ↓reduceIte]
        rw [e]; exact w3_n23 ht (by linarith) c23
      by_cases c24 : r ≤ (105/25 : ℝ)
      · have e : w3S r = (217/2000 : ℝ) := by simp only [w3S, h0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, ↓reduceIte]
        rw [e]; exact w3_n24 ht (by linarith) c24
      exfalso; linarith

end
end W3Low


