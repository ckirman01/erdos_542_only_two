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
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import parts.R5Rc
import parts.R5BandFrame
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5WayTwo

/-!
# R5T4bClose (task t99): `t4b_close_small` (the closing instance of way two for table 4b, 2^24 <= n <= 2^96), premises as hypotheses

Source: parts/t4close/T4bAssembly.lean, sections (4) `t4b_h2` checks, (6) the WayTwoStart text (`w2_U_ge` .. `w2_hU_num`, `WindowPrimes`) and (7)
`t4b_rows_all`, `t4b_P7`, `t4b_close_small` (l.509-533, 728-1094); sections (1), (2) are R5WayTwo (`w2_ledger`, `w2_close_small`), section (3) is R5T4bFrame,
section (5) is R5Sharp4bEps (`F1_eps_all`, `Dq`, `cS` ...).  Imports: R5WayTwo, R5T4bFrame (R5BandFrame, R5Rc), R5Sharp4bEps.
Helpers are in `namespace R5T4bClose` (so that no other module of the tree can clash with them); the ONE root export is
`t4b_close_small` (statement unchanged: premises hS hL hSmall hw and the 23 rows hc* stay hypotheses; R5T4bAssembly discharges them).
`w2_prime_mem_free` / `w2Free` of the old section (6) are those of R5WayTwo.
-/

namespace R5T4bClose

-- ===== (4) copied from parts/t4b/T4bSurplus.lean lines 248-272: the small checks h2 =====
theorem t4b_W1_aux : ∀ t, 12 ≤ t → t ≤ 47 → (22:ℚ)/1000 ≤ W4b 1 t := by
  decide +kernel

theorem t4b_F1_aux : ∀ t, 12 ≤ t → t ≤ 47 → 1 + (22:ℚ)/1000 ≤ rcF 6 420 W4b 1 t := by
  decide +kernel


/-- the range: `n < 8 m`, `2 m <= n` give `12 <= 6 n / m <= 47` -/
theorem t4b_range (n m : ℕ) (h8 : n < 8 * m) (h2 : 2 * m ≤ n) :
    12 ≤ 6 * n / m ∧ 6 * n / m ≤ 47 := by
  have hm : 0 < m := by omega
  constructor
  · exact (Nat.le_div_iff_mul_le hm).2 (by omega)
  · have : 6 * n / m < 48 := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
    omega

/-- hypothesis `h2` of w2_close_small / w2_close (q = 6, P = 420, W = W4b, s = 22/1000) -/
theorem t4b_h2 (n : ℕ) : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m 420 →
    (22:ℚ)/1000 ≤ W4b 1 (6 * n / m) ∧ 1 + (22:ℚ)/1000 ≤ rcF 6 420 W4b 1 (6 * n / m) := by
  intro m h8 h2 _
  obtain ⟨hlo, hhi⟩ := t4b_range n m h8 h2
  exact ⟨t4b_W1_aux _ hlo hhi, t4b_F1_aux _ hlo hhi⟩



-- ===== (6) copied from parts/WayTwoStart.lean lines 67-284 (w2Free, w2_prime_mem_free are the copies of (1)) =====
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

/-- `log x / x` is antitone from `3` on. -/
theorem w2_log_div_le (x y : ℝ) (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9
    linarith
  exact Real.log_div_self_antitoneOn he (le_trans he hxy) hxy

/-- (c), with a general `δ`. -/
theorem w2_hKU_delta (n : ℕ) (n0 U k K δ : ℝ) (hn0 : 3 ≤ n0) (hn : n0 ≤ n)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hU : k / Real.log n ≤ U)
    (hnum : K * Real.log n0 < δ * k * n0) :
    K / n < δ * U := by
  have hnR : (3 : ℝ) ≤ n := le_trans hn0 hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0pos : (0 : ℝ) < n0 := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have h1 : K * (Real.log n / n) ≤ K * (Real.log n0 / n0) :=
    mul_le_mul_of_nonneg_left (w2_log_div_le n0 n hn0 hn) hK
  have h2 : K * (Real.log n0 / n0) < δ * k := by
    rw [← mul_div_assoc, div_lt_iff₀ hn0pos]
    exact hnum
  have h3 : K / n < δ * (k / Real.log n) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    have : K / n * Real.log n = K * (Real.log n / n) := by ring
    linarith
  exact lt_of_lt_of_le h3 (mul_le_mul_of_nonneg_left hU hδ.le)

/-- (c) The hypothesis `hKU` of `w2_close`. -/
theorem w2_hKU (n : ℕ) (s eps K : ℚ) (n0 U k t0 c I : ℝ) (hn0 : 3 ≤ n0) (hn : n0 ≤ n)
    (hK : (0 : ℝ) ≤ K) (hδ : 0 < (s : ℝ) - t0 * eps / (c * (1 - I)))
    (hU : k / Real.log n ≤ U)
    (hnum : (K : ℝ) * Real.log n0 < ((s : ℝ) - t0 * eps / (c * (1 - I))) * k * n0) :
    (K : ℝ) / n < ((s : ℝ) - t0 * eps / (c * (1 - I))) * U :=
  w2_hKU_delta n n0 U k K _ hn0 hn hK hδ hU hnum

/-- (d) The hypothesis `hU` of `w2_close_small`. -/
theorem w2_hU (n P : ℕ) (A : Finset ℕ) (s eps K : ℚ) (n0 N1 k : ℝ)
    (hn0 : 3 ≤ n0) (hn : n0 ≤ n) (hN1 : (n : ℝ) ≤ N1)
    (heps : (0 : ℝ) ≤ eps) (hK : (0 : ℝ) ≤ K) (hk : 0 < k)
    (hU : k / Real.log n ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m)
    (hnum : (eps : ℝ) * Real.log N1 + K * Real.log n0 / n0 < s * k) :
    eps + K / n < s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m := by
  have hnR : (3 : ℝ) ≤ n := le_trans hn0 hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hlN : Real.log n ≤ Real.log N1 := Real.log_le_log hnpos hN1
  have hl0 : 0 ≤ Real.log n0 := Real.log_nonneg (by linarith)
  have h1 : (eps : ℝ) * Real.log n ≤ eps * Real.log N1 := mul_le_mul_of_nonneg_left hlN heps
  have h2 : (K : ℝ) * (Real.log n / n) ≤ K * (Real.log n0 / n0) :=
    mul_le_mul_of_nonneg_left (w2_log_div_le n0 n hn0 hn) hK
  have e0 : (K : ℝ) * Real.log n0 / n0 = K * (Real.log n0 / n0) := by ring
  have hsk : 0 < (s : ℝ) * k := by
    have h3 : 0 ≤ (eps : ℝ) * Real.log N1 := mul_nonneg heps (le_trans hl.le hlN)
    have h4 : 0 ≤ (K : ℝ) * Real.log n0 / n0 :=
      div_nonneg (mul_nonneg hK hl0) (by linarith)
    linarith
  have hs : 0 < (s : ℝ) := pos_of_mul_pos_left hsk hk.le
  have h5 : (eps : ℝ) + K / n < s * (k / Real.log n) := by
    rw [← mul_div_assoc, lt_div_iff₀ hl]
    have : ((eps : ℝ) + K / n) * Real.log n = eps * Real.log n + K * (Real.log n / n) := by ring
    linarith
  have h6 : (eps : ℝ) + K / n < s * ∑ m ∈ w2Free n P A, (1 : ℝ) / m :=
    lt_of_lt_of_le h5 (mul_le_mul_of_nonneg_left hU hs.le)
  have h7 : ((eps + K / n : ℚ) : ℝ) < ((s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m : ℚ) : ℝ) := by
    push_cast
    exact h6
  exact Rat.cast_lt.1 h7

/-! ## (e) The instance `k = 104/100` -/

/-- Literally `ThetaBounds.sum_inv_primes_window` (parts/ThetaBounds.lean). -/
def WindowPrimes : Prop :=
  ∀ (n : ℕ) (u v : ℝ), 1 ≤ u → u ≤ v → 16100 ≤ (n : ℝ) / v →
    0.9 * Real.log (0.9 * v / (1.12 * u)) / Real.log n ≤
      ∑ q ∈ Finset.Ioc ⌊(n : ℝ) / v⌋₊ ⌊(n : ℝ) / u⌋₊ with q.Prime, (1 : ℝ) / q

theorem fc_window (hw : WindowPrimes) (n : ℕ) (hn : 128800 ≤ n) :
    (104 / 100 : ℝ) / Real.log n ≤
      ∑ q ∈ (Finset.Ioc (n / 8) (n / 2)).filter (fun q => q.Prime), (1 : ℝ) / q := by
  have hn' : (128800 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hw n 2 8 (by norm_num) (by norm_num) (by linarith)
  rw [Nat.floor_div_ofNat, Nat.floor_div_ofNat, Nat.floor_natCast] at h
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  refine le_trans (div_le_div_of_nonneg_right ?_ hl.le) h
  have h1 : Real.log (16 / 5) ≤ Real.log (0.9 * 8 / (1.12 * 2)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log (16 / 5) = 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]

theorem w2_U_window (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 128800 ≤ n) :
    (104 / 100 : ℝ) / Real.log n ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m :=
  w2_U_ge n P A h1 hP7 (by omega) _ (fc_window hw n hn)

theorem w2_hstart_window (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 128800 ≤ n)
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m)
    (n0 c I C0 : ℝ) (hn0 : 8 < n0) (hnn : n0 ≤ n) (hc : 0 < c) (hI1 : I < 1)
    (hnum : (1 + C0) * (c * (1 - I)) ≤ (104 / 100) * (1 - Real.log 8 / Real.log n0)) :
    1 + C0 ≤ Real.log ((n : ℝ) / 8) * U / (c * (1 - I)) :=
  w2_hstart n n0 U (104 / 100) c I C0 hn0 hnn (hUdef ▸ w2_U_window hw n P A h1 hP7 hn)
    (by norm_num) hc hI1 hnum

theorem w2_hKU_window (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 128800 ≤ n)
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m)
    (s eps K : ℚ) (n0 t0 c I : ℝ) (hn0 : 3 ≤ n0) (hnn : n0 ≤ n)
    (hK : (0 : ℝ) ≤ K) (hδ : 0 < (s : ℝ) - t0 * eps / (c * (1 - I)))
    (hnum : (K : ℝ) * Real.log n0 < ((s : ℝ) - t0 * eps / (c * (1 - I))) * (104 / 100) * n0) :
    (K : ℝ) / n < ((s : ℝ) - t0 * eps / (c * (1 - I))) * U :=
  w2_hKU n s eps K n0 U (104 / 100) t0 c I hn0 hnn hK hδ
    (hUdef ▸ w2_U_window hw n P A h1 hP7 hn) hnum

theorem w2_hU_window (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 128800 ≤ n)
    (s eps K : ℚ) (n0 N1 : ℝ) (hn0 : 3 ≤ n0) (hnn : n0 ≤ n) (hN1 : (n : ℝ) ≤ N1)
    (heps : (0 : ℝ) ≤ eps) (hK : (0 : ℝ) ≤ K)
    (hnum : (eps : ℝ) * Real.log N1 + K * Real.log n0 / n0 < s * (104 / 100)) :
    eps + K / n < s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m :=
  w2_hU n P A s eps K n0 N1 (104 / 100) hn0 hnn hN1 heps hK (by norm_num)
    (w2_U_window hw n P A h1 hP7 hn) hnum

/-! ### The numbers `s=.022, eps=.00028, K=4000, c=.77616, I=.5682, C0=1.5, t0=20` -/

theorem w2_hstart_num (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 128800 ≤ n)
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m) :
    1 + (3 / 2 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77616 / 100000) * (1 - 5682 / 10000)) := by
  have hnR : (128800 : ℝ) ≤ n := by exact_mod_cast hn
  refine w2_hstart_window hw n P A h1 hP7 hn U hUdef (2 ^ 16) _ _ _ (by norm_num)
    (le_trans (by norm_num) hnR) (by norm_num) (by norm_num) ?_
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log 8 / Real.log (2 ^ 16) = 3 / 16 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    push_cast
    field_simp
  rw [e]
  norm_num

theorem w2_hKU_num (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 2 ^ 24 ≤ n)
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m) :
    ((4000 : ℚ) : ℝ) / n <
      (((22 / 1000 : ℚ) : ℝ) - 20 * ((28 / 100000 : ℚ) : ℝ) /
        ((77616 / 100000) * (1 - 5682 / 10000))) * U := by
  have hnR : (2 ^ 24 : ℝ) ≤ n := by exact_mod_cast hn
  refine w2_hKU_window hw n P A h1 hP7 (le_trans (by norm_num) hn) U hUdef _ _ _ (2 ^ 24) _ _ _
    (by norm_num) hnR (by norm_num) (by norm_num) ?_
  have e : Real.log (2 ^ 24) = 24 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  rw [e]
  have := Real.log_two_lt_d9
  push_cast
  norm_num
  linarith

theorem w2_hU_num (hw : WindowPrimes) (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A)
    (hP7 : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) (hn : 2 ^ 24 ≤ n) (hN : n ≤ 2 ^ 96) :
    (28 / 100000 : ℚ) + 4000 / n < (22 / 1000) * ∑ m ∈ w2Free n P A, (1 : ℚ) / m := by
  have hnR : (2 ^ 24 : ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (n : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hN
  refine w2_hU_window hw n P A h1 hP7 (le_trans (by norm_num) hn) _ _ _ (2 ^ 24) (2 ^ 96)
    (by norm_num) hnR hNR (by norm_num) (by norm_num) ?_
  have e1 : Real.log (2 ^ 24) = 24 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have e2 : Real.log (2 ^ 96) = 96 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  rw [e1, e2]
  have := Real.log_two_lt_d9
  push_cast
  norm_num
  linarith

-- ===== (7) new: the closing instance =====

/-! ## The divisors d > 1 of 420: F_d >= 1 from the 23 premises -/

theorem t4b_rows_all
    (hc5 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 5 t)
    (hc7 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 7 t)
    (hc3 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 3 t)
    (hc2 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 2 t)
    (hc21 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 21 t)
    (hc35 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 35 t)
    (hc15 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 15 t)
    (hc105 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 105 t)
    (hc14 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 14 t)
    (hc12 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 12 t)
    (hc10 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 10 t)
    (hc6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 6 t)
    (hc4 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 4 t)
    (hc30 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 30 t)
    (hc28 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 28 t)
    (hc420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 420 t)
    (hc210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 210 t)
    (hc140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 140 t)
    (hc84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 84 t)
    (hc70 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 70 t)
    (hc60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 60 t)
    (hc42 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 42 t)
    (hc20 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 20 t)
    (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (t : ℕ) (ht : 6 ≤ t) : 1 ≤ rcF 6 420 W4b d t := by
  have hdiv : d ∈ Nat.divisors 420 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have hset : Nat.divisors 420 = {1, 2, 3, 4, 5, 6, 7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420} := by decide +kernel
  rw [hset] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hd1
  · exact hc2 t ht
  · exact hc3 t ht
  · exact hc4 t ht
  · exact hc5 t ht
  · exact hc6 t ht
  · exact hc7 t ht
  · exact hc10 t ht
  · exact hc12 t ht
  · exact hc14 t ht
  · exact hc15 t ht
  · exact hc20 t ht
  · exact hc21 t ht
  · exact hc28 t ht
  · exact hc30 t ht
  · exact hc35 t ht
  · exact hc42 t ht
  · exact hc60 t ht
  · exact hc70 t ht
  · exact hc84 t ht
  · exact hc105 t ht
  · exact hc140 t ht
  · exact hc210 t ht
  · exact hc420 t ht

theorem t4b_P7 : ∀ p : ℕ, p.Prime → p ∣ 420 → p ≤ 7 := by
  intro p hp hd
  have h : p ∣ 2 * 2 * 3 * 5 * 7 := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
        · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
      · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)


end R5T4bClose

open R5T4bClose

/-- THE MAIN THEOREM: `w2_close_small` with q = 6, P = 420, W = W4b, s = 22/1000, K = 3640, for `2^24 <= n <= 2^96`
(and a rational `eps` in `[2824/10^7, 2825/10^7]` from `F1_eps_all`, chosen inside the proof).  Every hypothesis of
`w2_close_small` other than the premises is proved here. -/
theorem t4b_close_small
    (hS : SumsTailStmt) (hL : LogSumStmt) (hSmall : SmallStmt) (hw : WindowPrimes)
    (hc5 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 5 t)
    (hc7 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 7 t)
    (hc3 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 3 t)
    (hc2 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 2 t)
    (hc21 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 21 t)
    (hc35 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 35 t)
    (hc15 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 15 t)
    (hc105 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 105 t)
    (hc14 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 14 t)
    (hc12 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 12 t)
    (hc10 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 10 t)
    (hc6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 6 t)
    (hc4 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 4 t)
    (hc30 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 30 t)
    (hc28 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 28 t)
    (hc420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 420 t)
    (hc210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 210 t)
    (hc140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 140 t)
    (hc84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 84 t)
    (hc70 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 70 t)
    (hc60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 60 t)
    (hc42 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 42 t)
    (hc20 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 20 t)
    (n : ℕ) (hn : 2 ^ 24 ≤ n) (hN : n ≤ 2 ^ 96)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1A : 1 ∉ A) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  have hn7 : 10 ^ 7 ≤ n := le_trans (by norm_num) hn
  obtain ⟨eps, he1, he2, hF2, -⟩ := F1_eps_all hS hL hSmall n hn7
  have hnpos : (0 : ℚ) < n := by
    have : 0 < n := lt_of_lt_of_le (by norm_num) hn7
    exact_mod_cast this
  refine w2_close_small 6 420 n (by norm_num) W4b W4b_nonneg (22 / 1000) eps 3640 A hA1 hA2 ?_ ?_ ?_ ?_
  · -- h1
    intro a ha
    obtain ⟨ha1, han⟩ := hA1 a ha
    have hge : 6 ≤ 6 * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    by_cases hg : Nat.gcd a 420 = 1
    · rw [hg]
      by_cases ht : 40268000 ≤ 6 * n / a
      · exact F1_ge_one hS hL _ ht
      · exact hSmall _ hge (by omega)
    · exact t4b_rows_all hc5 hc7 hc3 hc2 hc21 hc35 hc15 hc105 hc14 hc12 hc10 hc6 hc4 hc30 hc28 hc420 hc210 hc140 hc84 hc70 hc60 hc42 hc20 _ (Nat.gcd_dvd_right _ _) hg _ hge
  · exact t4b_h2 n
  · have : (1872 : ℚ) / n ≤ 3640 / n := div_le_div_of_nonneg_right (by norm_num) hnpos.le
    linarith
  · have hnR : (2 ^ 24 : ℝ) ≤ n := by exact_mod_cast hn
    have hNR : (n : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hN
    have heR : (eps : ℝ) ≤ 2825 / 10 ^ 7 := by
      have := (Rat.cast_le (K := ℝ)).2 he2
      simpa using this
    have he0 : (0 : ℝ) ≤ eps := by
      have := (Rat.cast_le (K := ℝ)).2 (le_trans (by norm_num) he1 : (0 : ℚ) ≤ eps)
      simpa using this
    refine w2_hU_window hw n 420 A h1A t4b_P7 (le_trans (by norm_num) hn) (22 / 1000) eps 3640
      (2 ^ 24) (2 ^ 96) (by norm_num) hnR hNR he0 (by norm_num) ?_
    have e1 : Real.log (2 ^ 24) = 24 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    have e2 : Real.log (2 ^ 96) = 96 * Real.log 2 := by
      rw [Real.log_pow]; norm_num
    rw [e1, e2]
    have hl2 := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have key : (eps : ℝ) * (96 * Real.log 2) ≤ 2825 / 10 ^ 7 * (96 * Real.log 2) :=
      mul_le_mul_of_nonneg_right heR (by positivity)
    push_cast
    norm_num at key ⊢
    linarith
