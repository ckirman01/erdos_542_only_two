import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import parts.R5ChainStep
import parts.R5T1Frame
import parts.R5T1Cost
import parts.R5T1CovSmall
import parts.R5T1Cov1Rest
import parts.R5T1CovRest

/- R5Row1Full (pilot t77, package P1), module parts.r5.R5Row1Full.  Text of the old file parts/RelaxedRow1Full.lean: the 9 scan premises of `row1_full` are discharged by the imported theorems (row1_cost, cov_1ab, cov_1c, cov_2 .. cov_6, covAll_rest, covRestDs: root names, same statements); the frames (table, rcF, chain-step lemmas) are imported; helpers in `namespace R5Row1Full`, `row1_full` at root with the old statement minus the premises. -/

namespace R5Row1Full

/-!
# Table 1 joined: `row1_full`, S <= 1 for every n with 50001 <= n <= 90000 (task t2)

The definitions and helper lemmas are copied from parts/RelaxedScan.lean (no imports between parts/).
No scan is copied: every scan is a NAMED PREMISE of `row1_full`, literally the statement of a theorem
proved in another file of parts/ (named in the comment beside the premise).
`row1_a50` is `row1_a'` of parts/RelaxedScan.lean with the cost premise asked only for
50001 <= n <= 90000 (there: from 16129 on), and the same range for the conclusion.
The premise ranges meet with no gap: a member a <= n gives t = 6n/a >= 6 (no t < 6 is needed);
d > 1 is asked for t <= 540000/d (cov_2..cov_6, covAll_rest: all t >= 6; covRestDs holds 84, 105, 140,
210, 420 too, so the cov_84..cov_420 of RelaxedScan.lean are not needed); d = 1 is asked for t <= 49090
(cov_1ab: 6..40000, cov_1c: 40001..49090).
-/











theorem rc_cor3 (n T P : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (C β : ℚ) (hβ : β ≤ 1)
    (H1 : ∑ m ∈ Finset.Icc 1 n, w m ≤ C)
    (H2 : ∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a w)
    (H3 : ∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a w)
    (a0 : ℕ) (ha0 : 1 ≤ a0) (hgap : (1 - β) / a0 < 1 - C)
    (hD0 : ∀ a ∈ rcD0 n P T A, a0 ≤ a)
    (hn : n ≤ T * T) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  by_contra h
  push Not at h
  have := (rc_lemma2 n T P A hA1 hA2 w hw C β hβ H1 H2 H3 a0 ha0 hgap hD0 h).2
  omega

theorem rc_cor4 (n T P : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (C β : ℚ) (hβ : β ≤ 1)
    (H1 : ∑ m ∈ Finset.Icc 1 n, w m ≤ C)
    (H2 : ∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a w)
    (H3 : ∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a w)
    (a0 : ℕ) (ha0 : 1 ≤ a0) (hgap : (1 - β) / a0 < 1 - C)
    (hD0 : ∀ a ∈ rcD0 n P T A, a0 ≤ a)
    (hs : ∃ s ∈ A, s ≤ T) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  by_contra h
  push Not at h
  obtain ⟨s, hsA, hsT⟩ := hs
  have := (rc_lemma2 n T P A hA1 hA2 w hw C β hβ H1 H2 H3 a0 ha0 hgap hD0 h).1 s hsA
  omega


/-- Lemma 5, second half: a member `≥ 2` coprime to `420` is `≥ 11`. -/
theorem rc_lemma5b (a : ℕ) (h2 : 2 ≤ a) (hc : Nat.Coprime a 420) : 11 ≤ a := by
  by_contra h
  have : a < 11 := by omega
  interval_cases a <;> exact absurd hc (by decide)

/-- So with `P = 420` and `1 ∉ A`, every member of `D0` is `≥ 11`. -/
theorem rc_D0_ge_eleven (n T : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (h1 : 1 ∉ A) :
    ∀ a ∈ rcD0 n 420 T A, 11 ≤ a := by
  intro a ha
  obtain ⟨haA, hc, _⟩ := Finset.mem_filter.1 ha
  have : a ≠ 1 := fun h => h1 (h ▸ haA)
  have := (hA1 a haA).1
  exact rc_lemma5b a (by omega) hc








theorem rc_table_H2 (q P n T : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (C β : ℚ) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hF0 : rcF q P W 1 (q * n) ≤ C)
    (hF1 : ∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → 1 ≤ rcF q P W (Nat.gcd a P) (q * n / a))
    (hFβ : ∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β ≤ rcF q P W 1 (q * n / a)) :
    ∑ m ∈ Finset.Icc 1 n, rcw q P n W m ≤ C ∧
    (∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a (rcw q P n W)) ∧
    (∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a (rcw q P n W)) := by
  refine ⟨by rw [rc_sum_eq_F q P n hq]; exact hF0, ?_, ?_⟩
  · intro a ha hnot
    have ha1 := (hA1 a ha).1
    rw [rc_mult_eq_F q P n a hq ha1]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha1
    exact div_le_div_of_nonneg_right (hF1 a ha hnot) hpos.le
  · intro a ha hc
    have ha1 := (hA1 a ha).1
    rw [rc_mult_eq_F q P n a hq ha1, Nat.Coprime.gcd_eq_one hc.1]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha1
    exact div_le_div_of_nonneg_right (hFβ a ha hc) hpos.le

/-- `row1_a'` with the cost premise (and the conclusion) for `50001 ≤ n ≤ 90000` only. -/
theorem row1_a50 (C : ℚ) (hC : (1 - 979 / 1000 : ℚ) / 11 < 1 - C)
    (hF0 : ∀ n, 50001 ≤ n → n ≤ 90000 → rcF 6 420 Wq 1 (6 * n) ≤ C)
    (hF2 : ∀ d t, d ∣ 420 → 1 < d → 6 ≤ t → t ≤ 540000 / d → 1 ≤ rcF 6 420 Wq d t)
    (hF3a : ∀ t, 6 ≤ t → t < 1800 → 1 ≤ rcF 6 420 Wq 1 t)
    (hF3b : ∀ t, 1800 ≤ t → t ≤ 49090 → 979 / 1000 ≤ rcF 6 420 Wq 1 t)
    (n : ℕ) (hn0 : 50001 ≤ n) (hn1 : n ≤ 90000) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  by_cases h1 : 1 ∈ A
  · exact ((rc_lemma5a n A hA1 hA2 h1).2).le
  · have h11 : ∀ a ∈ A, Nat.Coprime a 420 → 11 ≤ a := by
      intro a ha hc
      have : a ≠ 1 := fun h => h1 (h ▸ ha)
      exact rc_lemma5b a (by have := (hA1 a ha).1; omega) hc
    obtain ⟨H1, H2, H3⟩ := rc_table_H2 6 420 n 300 (by norm_num) Wq C (979 / 1000) A hA1
      (hF0 n hn0 hn1)
      (by
        intro a ha hnot
        obtain ⟨ha1, han⟩ := hA1 a ha
        have hq6 : 6 ≤ 6 * n / a := (Nat.le_div_iff_mul_le (by omega)).2 (by
          calc 6 * a ≤ 6 * n := Nat.mul_le_mul_left 6 han
            _ = 6 * n := rfl)
        by_cases hg1 : Nat.gcd a 420 = 1
        · rw [hg1]
          have hc : Nat.Coprime a 420 := hg1
          have hlt : n < a * 300 := by
            by_contra hh
            exact hnot ⟨hc, by omega⟩
          exact hF3a _ hq6 (by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega)
        · have hgd : Nat.gcd a 420 ∣ 420 := Nat.gcd_dvd_right a 420
          have hgpos : 0 < Nat.gcd a 420 := Nat.gcd_pos_of_pos_right _ (by norm_num)
          have hga : Nat.gcd a 420 ≤ a := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a 420)
          refine hF2 _ _ hgd (by omega) hq6 ?_
          calc 6 * n / a ≤ 6 * n / Nat.gcd a 420 := Nat.div_le_div_left hga hgpos
            _ ≤ 540000 / Nat.gcd a 420 := Nat.div_le_div_right (by omega))
      (by
        intro a ha hc
        obtain ⟨ha1, han⟩ := hA1 a ha
        have h11a := h11 a ha hc.1
        refine hF3b _ ?_ ?_
        · rw [Nat.le_div_iff_mul_le (by omega)]
          have := hc.2
          omega
        · calc 6 * n / a ≤ 6 * n / 11 := Nat.div_le_div_left h11a (by norm_num)
            _ ≤ 49090 := by omega)
    exact (rc_cor3 n 300 420 A hA1 hA2 (rcw 6 420 n Wq)
      (fun m => div_nonneg (Wq_nonneg _ _) (Nat.cast_nonneg m))
      C (979 / 1000) (by norm_num) H1
      (fun a ha => H2 a ha) (fun a ha => H3 a ha)
      11 (by norm_num) (by exact_mod_cast hC) (rc_D0_ge_eleven n 300 A hA1 h1) (by omega)).le



end R5Row1Full

open R5Row1Full

/-- Table 1 joined: the sum is at most 1 for every `n` with `50001 ≤ n ≤ 90000`. -/
theorem row1_full
    (n : ℕ) (A : Finset ℕ) (hn0 : 50001 ≤ n) (hn1 : n ≤ 90000)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  refine row1_a50 (998 / 1000) (by norm_num) row1_cost ?_ ?_ ?_ n hn0 hn1 A hA1 hA2
  · intro d t hd h1d h6 _
    have hd420 : d ≤ 420 := Nat.le_of_dvd (by norm_num) hd
    by_cases h2 : d = 2
    · subst h2; exact cov_2 t h6
    by_cases h3 : d = 3
    · subst h3; exact cov_3 t h6
    by_cases h4 : d = 4
    · subst h4; exact cov_4 t h6
    by_cases h5 : d = 5
    · subst h5; exact cov_5 t h6
    by_cases h6' : d = 6
    · subst h6'; exact cov_6 t h6
    have key : ∀ e ∈ List.range 421, e ∣ 420 → 1 < e → e ≠ 2 → e ≠ 3 → e ≠ 4 → e ≠ 5 → e ≠ 6 →
        e ∈ covRestDs := by
      unfold covRestDs
      decide +kernel
    exact covAll_rest d (key d (List.mem_range.2 (by omega)) hd h1d h2 h3 h4 h5 h6') t h6
  · intro t h6 h
    exact (cov_1ab t h6 (by omega)).1 h
  · intro t h1800 h
    by_cases h4 : t ≤ 40000
    · exact (cov_1ab t (by omega) h4).2 h1800
    · exact cov_1c t (by omega) h
