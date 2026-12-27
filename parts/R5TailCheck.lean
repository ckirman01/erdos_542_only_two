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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Cast.Order.Basic
import parts.R5Rc

/-!
# R5TailCheck (task t87)   module `parts.r5tc.R5TailCheck`   imports: Mathlib + `parts.r5.R5Rc` (for the root `rcF`) and nothing else of R5

ONE parameterized tail checker for the table 2 chain (parts/chaint3/Cov2TA..D) and table 3 (parts/covt3r/Cov3A..E).  Both old files had 75 names in
common, 50 with equal text; here the shared text stands once, ALL names in `namespace R5TC` (R5T1Frame owns the root names Fn Phi posT scan BIG IDX Wq:
no clash; a file may import R5T1Frame and R5TailCheck together, see R5TCLeafTest.lean).  `rcF` is the root one of R5Rc (same text as both old files).

SHARED NAMES (R5TC.*), text of Cov2TA l.135-1210 (= Cov3A, same text) with the parameters below:
  log series / Abel / blocks : odd_series log_ratio_bound abelA eta_bound tele cube_sum harm_half block_A block_B Icc_one_eq_Ioc sharp_sum
  step weights               : Dstep Dstep_tele W_steps Dstep_sum_zero rcF_steps per_mod per_reduce Dq Dstep_eq Dstep_per sharp_tail_rcF
  integer loops              : sumTo sumTo_eq mloop cloop Sn Tn Sn_succ Tn_succ mloop_eq cloop_sound  (no parameter)
  logs, rational             : Lk lgQ Ek log_step log_lg Ek_sum lg_err  (no parameter)
  parameterized              : chk1 chkRange chkRange_sound chk1_hyps cq mq Bq Rq E1q E2q numOK tail_gen
STAYS IN THE TABLE'S OWN MODULE (differs between the tables): the data (rt2Table.. / rt3Table.., W2 / W3), `hz2` / `hz3`, `anI` and `Dq_eq`
(they read rt2W resp. Wq), the lists Cl Ml Bl Rl, the scan blocks (table 3 only).

PARAMETERS (what differs; q = 6, P = 420, Hm = 60 and the five blocks of chkRange are fixed, as in both old files):
  W : ℕ → ℕ → ℚ            the weight (W2 / W3)                       DEN : ℚ, hDEN : 0 < DEN   the denominator (10000 / 100000)
  an : ℕ → ℕ → ℕ → ℤ       the integer step `anI d h k` of the table  (read by the kernel loops chk1 / chkRange / numOK)
  hz   : ∀ k s, 60 ≤ s → W (Nat.gcd (d * k) 420) s = 0            (old: hz2 d hd hd1 / hz3 d hd hd1)
  hDq  : ∀ h k, Dq 6 420 W d h k = (an d h k : ℚ) / DEN           (old: Dq_eq h k d  /  Dq_eq d hd hd1 h k)
  The old hypotheses `hd : d ∣ 420`, `hd1 : d ≠ 1` of chk1_hyps / tail_gen are gone: they only served hz and Dq_eq, which are now arguments.
  The lower bound `hN : 240 ≤ N` (N = start of the tail: 19934 for the table 2 chain, 240 / 248 for table 3) stays an argument.

HOW R5ChainFrame (table 2) AND R5T3Sharp (table 3) MUST INSTANTIATE IT (decision below: general form for both):
  import parts.R5TailCheck ; keep hz2/hz3, anI, Dq_eq as in the old file but write `R5TC.Dq 6 420 W2 ..` in Dq_eq (the def is in the namespace);
  per leaf d (Cl Ml Bl Rl as in the old file):
    theorem chkD_1 : R5TC.chkRange anI D ClD MlD BlD RlD 11 6 = true := by decide +kernel      (also 17 28 39 50)
    theorem numD   : R5TC.numOK 10000 ClD BlD RlD 19934 := by unfold R5TC.numOK; decide +kernel     (table 3: 100000, N = 240 / 248)
    theorem cov2t_dD : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 D t :=       -- statement text unchanged
      fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI D (hz2 D (by decide) (by decide)) (fun h k => Dq_eq h k D)
        ClD MlD BlD RlD 19934 (by omega) chkD_1 chkD_2 chkD_3 chkD_4 chkD_5 numD t ht
    table 3: W3 100000 (by norm_num) anI D (hz3 D (by decide) (by decide)) (fun h k => Dq_eq D (by decide) (by decide) h k) ... N (by omega) (by decide +kernel) x5
             (by unfold R5TC.numOK; decide +kernel) t ht       (see R5TCLeafTest3.lean for a compiled example)
  The old names may be kept as abbrevs: `abbrev chkRange := R5TC.chkRange anI` is NOT needed; exported statements mention only rcF/W2/W3.
  `decide +kernel` on `R5TC.chkRange anI ..` unfolds the same terms as the old `chkRange` (an is a variable, instantiated by the kernel): no cost.

COMPILE / BUILD (leanlib_check cannot see `parts.` modules, as in t77): R5Rc and R5TailCheck concatenated into one file (imports merged, import line of R5Rc
dropped) pass `leanlib_check.sh`: exit=0, no sorry warning, `#print axioms R5TC.tail_gen`: propext, Classical.choice, Quot.sound.  As modules:
  . env.sh (R5Final header); lean --root=/work/build/tree -o parts/r5/R5Rc.olean parts/r5/R5Rc.lean; same for parts/r5tc/R5TailCheck.lean (11 s, 3.0 GB).
  R5TCLeafTest.lean also needs R5T1Frame built (2 s, 2.3 GB).

LEAF GUARD (measured in this session, plain `lean --root=/work/build/tree FILE`, 2 vCPU, another worker sharing the host; two runs each, s / peak RSS):
  OLD form = old source up to tail_gen (shared text + data) + the leaf block;  NEW = import R5TailCheck + data + the same leaf block (R5TCLeafTest*.lean).
  Table 2 chain, leaf d = 105 (the heaviest list of Cov2TA; 5 chkRange + numOK at N = 19934):
[line with measured numbers left out]
  Table 3, leaf d = 84 (tail block only, N = 240; prelude = Cov3A l.1-523 with Wq/BIG/IDX):
[line with measured numbers left out]
  far under 5.5 GB.  Each module that holds the shared text saves its 11 s (R5TailCheck is built once, 11 s, 3.0 GB).
DECISION: use the GENERAL checker for BOTH tables (no table keeps the fixed-number form).
-/

namespace R5TC

open Finset

/-! ### logs: `log ((1+y)/(1-y))` by its odd series, two-sided -/

theorem odd_series (y : ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M), (y ^ (i + 1) / (i + 1) - (-y) ^ (i + 1) / (i + 1)) =
      2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h1 : (-y) ^ (2 * M + 1) = -y ^ (2 * M + 1) := Odd.neg_pow ⟨M, rfl⟩ y
    have h2 : (-y) ^ (2 * M + 1 + 1) = y ^ (2 * M + 1 + 1) := Even.neg_pow ⟨M + 1, by ring⟩ y
    rw [h1, h2]
    push_cast
    ring

theorem log_ratio_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (M : ℕ) :
    |Real.log ((1 + y) / (1 - y)) - 2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1)| ≤
      2 * y ^ (2 * M + 1) / (1 - y) := by
  have hya : |y| = y := abs_of_nonneg hy0
  have h1 := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [hya]; exact hy1) (2 * M)
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg, hya]; exact hy1) (2 * M)
  rw [abs_neg, hya] at h2
  rw [hya] at h1
  have e : Real.log ((1 + y) / (1 - y)) = Real.log (1 - -y) - Real.log (1 - y) := by
    rw [← Real.log_div (by linarith) (by linarith)]; congr 1; ring
  have hs := odd_series y M
  rw [Finset.sum_sub_distrib] at hs
  rw [e]
  have key : Real.log (1 - -y) - Real.log (1 - y) - 2 * ∑ i ∈ range M, y ^ (2 * i + 1) / (2 * i + 1) =
      ((∑ i ∈ range (2 * M), (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y)) -
      ((∑ i ∈ range (2 * M), y ^ (i + 1) / (i + 1)) + Real.log (1 - y)) := by
    rw [← hs]; ring
  rw [key]
  have hpos : 0 < 1 - y := by linarith
  have : 2 * y ^ (2 * M + 1) / (1 - y) = y ^ (2 * M + 1) / (1 - y) + y ^ (2 * M + 1) / (1 - y) := by ring
  rw [this]
  calc _ ≤ |(∑ i ∈ range (2 * M), (-y) ^ (i + 1) / (i + 1)) + Real.log (1 - -y)| +
      |(∑ i ∈ range (2 * M), y ^ (i + 1) / (i + 1)) + Real.log (1 - y)| := abs_sub _ _
    _ ≤ _ := add_le_add h2 h1

/-- Abel summation, general weights. -/
theorem abelA (a w : ℕ → ℝ) (K : ℕ) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, a k * w k =
      (∑ j ∈ range N, a (j + 1)) * w (N + 1) - (∑ j ∈ range K, a (j + 1)) * w (K + 1) +
      ∑ k ∈ Ioc K N, (∑ j ∈ range k, a (j + 1)) * (w k - w (k + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, Finset.sum_Ioc_succ_top hN, ih, Finset.sum_range_succ]
    ring

/-- eta: `log ((k+1/2)/(k-1/2)) - 1/k` is between `0` and `1/(8 k^3)`. -/
theorem eta_bound (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k ∧
    Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k ≤ 1 / (8 * (k : ℝ) ^ 3) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hy0 : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
  have hy1 : 1 / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h := log_ratio_bound (1 / (2 * k)) hy0 hy1 2
  have e : (1 + 1 / (2 * (k : ℝ))) / (1 - 1 / (2 * k)) = ((k : ℝ) + 1 / 2) / ((k : ℝ) - 1 / 2) := by
    field_simp
  rw [e, Real.log_div (by linarith) (by linarith)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hy : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set y := 1 / (2 * (k : ℝ)) with hydef
  have hyk : 1 / (k : ℝ) = 2 * y := by rw [hydef]; field_simp
  have hk3 : 1 / (8 * (k : ℝ) ^ 3) = y ^ 3 := by rw [hydef]; field_simp; ring
  have hk3' : 1 / (k : ℝ) ^ 3 ≥ 0 := by positivity
  rw [hyk, hk3]
  have hy2 : 0 ≤ y := hy0
  have herr : 2 * y ^ (2 * 2 + 1) / (1 - y) ≤ y ^ 3 / 6 := by
    rw [div_le_iff₀ (by linarith)]
    have : y ^ (2 * 2 + 1) = y ^ 3 * y ^ 2 := by ring
    rw [this]
    have h2 : y ^ 2 ≤ 1 / 16 := by nlinarith
    have h3 : 0 ≤ y ^ 3 := by positivity
    nlinarith [mul_nonneg h3 hy2]
  have hl := (abs_le.1 h)
  norm_num at hl herr
  constructor
  · have : 0 ≤ y ^ 3 := by positivity
    nlinarith [hl.1, hl.2]
  · nlinarith [hl.1, hl.2]

theorem tele (f : ℕ → ℝ) (K : ℕ) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, (f k - f (k + 1)) = f (K + 1) - f (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [Finset.sum_Ioc_succ_top hN, ih]; ring

theorem cube_sum (K : ℕ) (hK : 1 ≤ K) : ∀ N, K ≤ N →
    ∑ k ∈ Ioc K N, (1 : ℝ) / (k : ℝ) ^ 3 ≤ 1 / (2 * K * (K + 1)) - 1 / (2 * N * (N + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hK hN
    push_cast
    have hNp : (0 : ℝ) < N := by linarith
    have e : 1 / (2 * (N : ℝ) * (N + 1)) - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) =
        1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
      field_simp; ring
    have h2 : (1 : ℝ) / ((N : ℝ) + 1) ^ 3 ≤ 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith


theorem harm_half (K : ℕ) (hK : 1 ≤ K) : ∀ N, K ≤ N →
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 / (16 * (K : ℝ) * (K + 1)) ∧
      ∑ k ∈ Ioc K N, (1 : ℝ) / k = Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2) - e := by
  intro N hN
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2) - 1 / k), ?_, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro k hk
    rw [Finset.mem_Ioc] at hk
    exact (eta_bound k (by omega)).1
  · calc _ ≤ ∑ k ∈ Ioc K N, (1 / 8) * ((1 : ℝ) / (k : ℝ) ^ 3) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ioc] at hk
          have := (eta_bound k (by omega)).2
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          calc _ ≤ _ := this
            _ = _ := by field_simp
      _ = (1 / 8) * ∑ k ∈ Ioc K N, (1 : ℝ) / (k : ℝ) ^ 3 := by rw [Finset.mul_sum]
      _ ≤ (1 / 8) * (1 / (2 * K * (K + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have := cube_sum K hK N hN
          have : (0 : ℝ) ≤ 1 / (2 * (N : ℝ) * (N + 1)) := by positivity
          linarith
      _ = _ := by field_simp; ring
  · have htel : ∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
        Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2) := by
      have := tele (fun k => - Real.log ((k : ℝ) - 1 / 2)) K N hN
      try simp only [] at this
      have e2 : ∑ k ∈ Ioc K N, (Real.log ((k : ℝ) + 1 / 2) - Real.log ((k : ℝ) - 1 / 2)) =
          ∑ k ∈ Ioc K N, (-Real.log (((k : ℕ) : ℝ) - 1 / 2) - -Real.log ((((k + 1 : ℕ)) : ℝ) - 1 / 2)) := by
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        rw [show (k : ℝ) + 1 - 1 / 2 = k + 1 / 2 by ring]
        ring
      rw [e2, this]
      push_cast
      rw [show (K : ℝ) + 1 - 1 / 2 = K + 1 / 2 by ring, show (N : ℝ) + 1 - 1 / 2 = N + 1 / 2 by ring]
      ring
    rw [Finset.sum_sub_distrib, htel]
    ring

/-- the block estimate: `D` has mean `c`, partial sums `S x = ∑_{j<x} (D (j+1) - c)` lie within `B` of `m`,
and the partial sums of `S (j+1) - m` within `R` of `0`. -/
theorem block_A (D : ℕ → ℝ) (c m B R : ℝ)
    (hB : ∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R)
    (K N : ℕ) (hK : 1 ≤ K) (hKN : K ≤ N) :
    |∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - ((∑ j ∈ range K, (D (j + 1) - c)) - m) / (K + 1))|
      ≤ |c| / (16 * (K : ℝ) * (K + 1)) + 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2))
        + B / ((N : ℝ) + 1) + R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
  set S : ℕ → ℝ := fun x => ∑ j ∈ range x, (D (j + 1) - c) with hS
  set Rr : ℕ → ℝ := fun x => ∑ j ∈ range x, (S (j + 1) - m) with hRr
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  -- split
  have hsplit : ∑ k ∈ Ioc K N, D k / k =
      c * ∑ k ∈ Ioc K N, (1 : ℝ) / k + ∑ k ∈ Ioc K N, (D k - c) * (1 / (k : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  have h1 := abelA (fun k => D k - c) (fun k => 1 / (k : ℝ)) K N hKN
  try simp only [] at h1
  have h1' : ∑ k ∈ Ioc K N, (D k - c) * (1 / (k : ℝ)) =
      S N * (1 / (((N + 1 : ℕ)) : ℝ)) - S K * (1 / (((K + 1 : ℕ)) : ℝ)) +
      ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) := h1
  -- shift by m
  have h2 : ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) =
      m * (1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1)) +
      ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) := by
    have ht := tele (fun k => 1 / (k : ℝ)) K N hKN
    try simp only [] at ht
    push_cast at ht
    have : ∑ k ∈ Ioc K N, S k * (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) =
        m * ∑ k ∈ Ioc K N, (1 / (k : ℝ) - 1 / (((k + 1 : ℕ)) : ℝ)) +
        ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      push_cast
      field_simp
      ring
    rw [this]
    push_cast at ht ⊢
    rw [show ∑ k ∈ Ioc K N, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / ((K : ℝ) + 1) - 1 / ((N : ℝ) + 1) from ht]
  have h3 := abelA (fun k => S k - m) (fun k => 1 / ((k : ℝ) * (k + 1))) K N hKN
  try simp only [] at h3
  have h3' : ∑ k ∈ Ioc K N, (S k - m) * (1 / ((k : ℝ) * (k + 1))) =
      Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := h3
  -- bound on the last sum
  have hlast : |∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))|
      ≤ R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
    have hw : ∀ k ∈ Ioc K N, 0 ≤ (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      push_cast
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have ht := tele (fun k => 1 / ((k : ℝ) * (k + 1))) K N hKN
    try simp only [] at ht
    calc _ ≤ ∑ k ∈ Ioc K N, |Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ioc K N, R * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul, abs_of_nonneg (hw k hk)]
          exact mul_le_mul_of_nonneg_right (hR k) (hw k hk)
      _ = R * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)) - 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) := by
          rw [← Finset.mul_sum, ht]
      _ ≤ R * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 2))) := by
          apply mul_le_mul_of_nonneg_left _ hR0
          push_cast
          have : (0 : ℝ) ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1)) := by positivity
          have e : (K : ℝ) + 1 + 1 = (K : ℝ) + 2 := by ring
          rw [e]; linarith
      _ = _ := by ring
  obtain ⟨e, he0, he1, hH⟩ := harm_half K hK N hKN
  -- assemble
  have hmain : ∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (S K - m) / (K + 1)) = - c * e + ((S N - m) / ((N : ℝ) + 1)
        + (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))) := by
    rw [hsplit, h1', h2, h3', hH]
    push_cast
    field_simp
    ring
  rw [hmain]
  have hb1 : |c * e| ≤ |c| / (16 * (K : ℝ) * (K + 1)) := by
    rw [abs_mul, abs_of_nonneg he0]
    calc |c| * e ≤ |c| * (1 / (16 * (K : ℝ) * (K + 1))) := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
      _ = _ := by ring
  have hb2 : |(S N - m) / ((N : ℝ) + 1)| ≤ B / ((N : ℝ) + 1) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    exact div_le_div_of_nonneg_right (hB N) (by positivity)
  have hb3 : |Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)))| ≤ R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)))]
    push_cast
    calc |Rr N| * (1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1))) ≤ R * (1 / (((N : ℝ) + 1) * ((N : ℝ) + 1 + 1))) :=
          mul_le_mul_of_nonneg_right (hR N) (by positivity)
      _ = _ := by rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]; ring
  have hb4 : |Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)))| ≤ R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1)))]
    push_cast
    calc |Rr K| * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 1 + 1))) ≤ R * (1 / (((K : ℝ) + 1) * ((K : ℝ) + 1 + 1))) :=
          mul_le_mul_of_nonneg_right (hR K) (by positivity)
      _ = _ := by rw [show (K : ℝ) + 1 + 1 = (K : ℝ) + 2 by ring]; ring
  have t1 := abs_add_le (-c * e) ((S N - m) / ((N : ℝ) + 1) + (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)))))
  have t2 := abs_add_le ((S N - m) / ((N : ℝ) + 1)) (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))) +
      ∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))
  have t3 := abs_add_le (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))) -
      Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))))
      (∑ k ∈ Ioc K N, Rr k * (1 / ((k : ℝ) * (k + 1)) - 1 / (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))))
  have t4 := abs_sub (Rr N * (1 / (((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1))))
      (Rr K * (1 / (((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) + 1))))
  have hnc : |-c * e| = |c * e| := by rw [neg_mul, abs_neg]
  rw [hnc] at t1
  have e2 : 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) = R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) + R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) := by ring
  rw [e2]
  linarith

/-- block estimate in terms of `t`, `h`, `K = ⌊t/h⌋`, `a = h/t`. -/
theorem block_B (D : ℕ → ℝ) (c m B R : ℝ)
    (hB : ∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R)
    (h t : ℕ) (hh : 1 ≤ h) (ht : 4 * h ≤ t) (N : ℕ) (hN : t / h ≤ N) :
    |-(∑ k ∈ Ioc (t / h) N, D k / k) - (-c * Real.log ((N : ℝ) + 1 / 2) + c * Real.log t - c * Real.log h)|
      ≤ ((h : ℝ) / t) * (|c| / 2 + B) + ((h : ℝ) / t) ^ 2 * (3 * |c| / 8 + 2 * R)
        + B / ((N : ℝ) + 1) + R / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
  set K := t / h with hKdef
  have hK4 : 4 ≤ K := by
    rw [hKdef, Nat.le_div_iff_mul_le (by omega)]; omega
  have hA := block_A D c m B R hB hR K N (by omega) hN
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have htr : (4 : ℝ) * h ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  have hK1 : (K : ℝ) * h ≤ t := by exact_mod_cast Nat.div_mul_le_self t h
  have hK2 : (t : ℝ) < ((K : ℝ) + 1) * h := by
    have := Nat.lt_div_mul_add (a := t) (b := h) (by omega)
    have h' : (t : ℝ) < (K : ℝ) * h + h := by exact_mod_cast this
    linarith
  set a : ℝ := (h : ℝ) / t with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 4 := by
    rw [hadef, div_le_iff₀ htp]; linarith
  have haK1 : a * K ≤ 1 := by
    rw [hadef, div_mul_eq_mul_div, div_le_one htp]; linarith
  have haK2 : 1 < a * (K + 1) := by
    rw [hadef, div_mul_eq_mul_div, one_lt_div htp]; linarith
  set δ : ℝ := ((K : ℝ) + 1 / 2) * a - 1 with hδ
  have hδ1 : |δ| ≤ a / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hδ2 : |δ| ≤ 1 / 8 := by linarith
  have hδ3 : |δ| < 1 := by linarith
  have hlog : Real.log ((K : ℝ) + 1 / 2) - Real.log t + Real.log h = Real.log (1 + δ) := by
    rw [← Real.log_div (by positivity) htp.ne', ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    rw [hδ, hadef]; field_simp; ring
  have hT := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; exact hδ3) 1
  simp only [Finset.sum_range_one, abs_neg] at hT
  have e1 : (1 : ℝ) - -δ = 1 + δ := by ring
  rw [e1] at hT
  have hδsq : |δ| ^ 2 / (1 - |δ|) ≤ 2 / 7 * a ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h0 := abs_nonneg δ
    have h1 : |δ| ^ 2 ≤ a ^ 2 / 4 := by nlinarith
    nlinarith [mul_nonneg h0 h0]
  have hKp : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hinv1 : 1 / ((K : ℝ) + 1) ≤ a := by
    rw [div_le_iff₀ hKp]; nlinarith
  have hSK := hB K
  set SK := ∑ j ∈ range K, (D (j + 1) - c) with hSKdef
  have hfirst : |(SK - m) / ((K : ℝ) + 1)| ≤ B * a := by
    rw [abs_div, abs_of_pos hKp, div_eq_mul_one_div]
    exact mul_le_mul hSK hinv1 (by positivity) hB0
  have hsq : 1 < a ^ 2 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) := by
    have := one_lt_pow₀ haK2 (show (2 : ℕ) ≠ 0 by norm_num)
    have e : (a * ((K : ℝ) + 1)) ^ 2 = a ^ 2 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) := by ring
    linarith
  have hK5 : 1 / (16 * (K : ℝ) * (K + 1)) ≤ 5 / 64 * a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (4 : ℝ) / 5 * (((K : ℝ) + 1) * ((K : ℝ) + 1)) ≤ (K : ℝ) * ((K : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right (show (4 : ℝ) / 5 * ((K : ℝ) + 1) ≤ K by linarith) hKp.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    have e : 5 / 64 * a ^ 2 * (16 * (K : ℝ) * (K + 1)) = 5 / 4 * (a ^ 2 * ((K : ℝ) * ((K : ℝ) + 1))) := by ring
    rw [e]
    linarith
  have hK6 : 1 / (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ a ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((K : ℝ) + 1) * ((K : ℝ) + 1) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hKp.le
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    linarith
  have hcl : 2 * R / (((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ 2 * R * a ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK6 (by positivity)
  have hcc : |c| / (16 * (K : ℝ) * (K + 1)) ≤ |c| * (5 / 64 * a ^ 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hK5 (abs_nonneg _)
  have hT' : |Real.log (1 + δ) - δ| ≤ 2 / 7 * a ^ 2 := by
    have e2 : Real.log (1 + δ) - δ = -δ + Real.log (1 + δ) := by ring
    rw [e2]
    have e3 : (-δ) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) = -δ := by norm_num
    rw [e3] at hT
    have e4 : |-δ| ^ (1 + 1) = |δ| ^ 2 := by rw [abs_neg]
    linarith
  have hcd : |c * (δ + (Real.log (1 + δ) - δ))| ≤ |c| * (a / 2 + 2 / 7 * a ^ 2) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |δ + (Real.log (1 + δ) - δ)| ≤ |δ| + |Real.log (1 + δ) - δ| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hid : -(∑ k ∈ Ioc K N, D k / k) - (-c * Real.log ((N : ℝ) + 1 / 2) + c * Real.log t - c * Real.log h)
      = c * (δ + (Real.log (1 + δ) - δ)) + (SK - m) / ((K : ℝ) + 1)
        - (∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (SK - m) / (K + 1))) := by
    have e5 : Real.log ((K : ℝ) + 1 / 2) = Real.log (1 + δ) + Real.log t - Real.log h := by linarith
    rw [e5]; ring
  rw [hid]
  have u1 := abs_sub (c * (δ + (Real.log (1 + δ) - δ)) + (SK - m) / ((K : ℝ) + 1))
    (∑ k ∈ Ioc K N, D k / k - (c * (Real.log ((N : ℝ) + 1 / 2) - Real.log ((K : ℝ) + 1 / 2))
        - (SK - m) / (K + 1)))
  have u2 := abs_add_le (c * (δ + (Real.log (1 + δ) - δ))) ((SK - m) / ((K : ℝ) + 1))
  have e6 : |c| * (a / 2 + 2 / 7 * a ^ 2) = a * (|c| / 2) + a ^ 2 * (2 / 7 * |c|) := by ring
  have e7 : |c| * (5 / 64 * a ^ 2) = a ^ 2 * (5 / 64 * |c|) := by ring
  have e8 : B * a = a * B := by ring
  have e9 : 2 * R * a ^ 2 = a ^ 2 * (2 * R) := by ring
  have e10 : a * (|c| / 2 + B) + a ^ 2 * (3 * |c| / 8 + 2 * R) =
      a * (|c| / 2) + a * B + a ^ 2 * (3 / 8 * |c|) + a ^ 2 * (2 * R) := by ring
  have hc0 := abs_nonneg c
  have hmono : a ^ 2 * (2 / 7 * |c|) + a ^ 2 * (5 / 64 * |c|) ≤ a ^ 2 * (3 / 8 * |c|) := by
    have : 0 ≤ a ^ 2 * |c| := by positivity
    linarith
  linarith

theorem Icc_one_eq_Ioc (x : ℕ) : Finset.Icc 1 x = Finset.Ioc 0 x := by
  ext y; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- The sum over the steps `h ∈ H`. `D h k` is the step-`h` weight at `k`, `c h` its mean, `m h`, `B h`, `R h` the
centred partial-sum bounds of `block_A`.  Conclusion: `∑_h ∑_{k ≤ t/h} D h k / k` is within
`E1/t + E2/t²` of `-∑ c_h log h`, where `E1 = ∑ h (B_h + |c_h|/2)`, `E2 = ∑ h² (3|c_h|/8 + 2 R_h)`. -/
theorem sharp_sum (H : Finset ℕ) (D : ℕ → ℕ → ℝ) (c m B R : ℕ → ℝ)
    (hh : ∀ h ∈ H, 1 ≤ h)
    (hB : ∀ h ∈ H, ∀ x, |(∑ j ∈ range x, (D h (j + 1) - c h)) - m h| ≤ B h)
    (hR : ∀ h ∈ H, ∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D h (i + 1) - c h)) - m h)| ≤ R h)
    (hD : ∀ k, ∑ h ∈ H, D h k = 0) (hc : ∑ h ∈ H, c h = 0)
    (t : ℕ) (ht0 : 0 < t) (ht : ∀ h ∈ H, 4 * h ≤ t) :
    |(∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h| ≤
      (∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t +
        (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2 := by
  have hB0 : ∀ h ∈ H, 0 ≤ B h := fun h hh' => le_trans (abs_nonneg _) (hB h hh' 0)
  have hR0 : ∀ h ∈ H, 0 ≤ R h := fun h hh' => le_trans (abs_nonneg _) (hR h hh' 0)
  have htle : ∀ h ∈ H, t / h ≤ t := fun h hh' => Nat.div_le_self t h
  -- the finite-N inequality
  have key : ∀ N : ℕ, t ≤ N →
      |(∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h| ≤
        ((∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t +
          (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2) +
        ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / ((N : ℝ) + 1) := by
    intro N hN
    have hsplit : ∀ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k =
        ∑ k ∈ Ioc 0 N, D h k / k - ∑ k ∈ Ioc (t / h) N, D h k / k := by
      intro h hh'
      rw [Icc_one_eq_Ioc, eq_sub_iff_add_eq,
        Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (le_trans (htle h hh') hN)]
    have hzero : ∑ h ∈ H, ∑ k ∈ Ioc 0 N, D h k / k = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k _
      rw [← Finset.sum_div, hD k, zero_div]
    set Y : ℕ → ℝ := fun h => -(∑ k ∈ Ioc (t / h) N, D h k / k) -
      (-c h * Real.log ((N : ℝ) + 1 / 2) + c h * Real.log t - c h * Real.log h) with hY
    have hsumY : (∑ h ∈ H, ∑ k ∈ Finset.Icc 1 (t / h), D h k / k) + ∑ h ∈ H, c h * Real.log h =
        ∑ h ∈ H, Y h := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hzero]
      simp only [hY, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        neg_mul, ← Finset.sum_mul, hc]
      ring
    rw [hsumY]
    have hbd : ∀ h ∈ H, |Y h| ≤ ((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h / ((N : ℝ) + 1) + R h / (((N : ℝ) + 1) * ((N : ℝ) + 2))) := by
      intro h hh'
      have := block_B (D h) (c h) (m h) (B h) (R h) (hB h hh') (hR h hh') h t (hh h hh') (ht h hh') N
        (le_trans (htle h hh') hN)
      simp only [hY]
      linarith
    calc |∑ h ∈ H, Y h| ≤ ∑ h ∈ H, |Y h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ H, (((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h / ((N : ℝ) + 1) + R h / (((N : ℝ) + 1) * ((N : ℝ) + 2)))) := Finset.sum_le_sum hbd
      _ ≤ ∑ h ∈ H, (((h : ℝ) / t) * (|c h| / 2 + B h) + ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h)
        + (B h + R h) / ((N : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro h hh'
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have h2 : R h / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ R h / ((N : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left (hR0 h hh') hN1
            nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
          rw [add_div]
          linarith
      _ = _ := by
          have e1 : ∑ h ∈ H, ((h : ℝ) / t) * (|c h| / 2 + B h) =
              (∑ h ∈ H, (h : ℝ) * (B h + |c h| / 2)) / t := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro h _; ring
          have e2 : ∑ h ∈ H, ((h : ℝ) / t) ^ 2 * (3 * |c h| / 8 + 2 * R h) =
              (∑ h ∈ H, (h : ℝ) ^ 2 * (3 * |c h| / 8 + 2 * R h)) / (t : ℝ) ^ 2 := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro h _; ring
          have e3 : ∑ h ∈ H, (B h + R h) / ((N : ℝ) + 1) =
              ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / ((N : ℝ) + 1) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((((∑ h ∈ H, B h) + ∑ h ∈ H, R h)) / ε)
  have hk := key (max N0 t) (le_max_right _ _)
  have hS : 0 ≤ (∑ h ∈ H, B h) + ∑ h ∈ H, R h :=
    add_nonneg (Finset.sum_nonneg hB0) (Finset.sum_nonneg hR0)
  have hsm : ((∑ h ∈ H, B h) + ∑ h ∈ H, R h) / (((max N0 t : ℕ) : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (N0 : ℝ) ≤ ((max N0 t : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    rw [div_le_iff₀ hε] at hN0
    nlinarith
  linarith

/-! ### the coverage function `rcF` (root, from R5Rc) -/

/-- the step weights of the table: `Dstep q P W d h k = W g h - W g (h-1)` (`W g (q-1)` read as `0`),
`g = gcd (d k) P`. -/
noncomputable def Dstep (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) : ℝ :=
  ((W (Nat.gcd (d * k) P) h : ℚ) : ℝ) - (if q < h then ((W (Nat.gcd (d * k) P) (h - 1) : ℚ) : ℝ) else 0)

theorem Dstep_tele (q : ℕ) (f : ℕ → ℝ) (n : ℕ) (hn : q ≤ n) :
    ∑ h ∈ Finset.Icc q n, (f h - (if q < h then f (h - 1) else 0)) = f n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have : q < n + 1 := by omega
    simp only [this, ite_true, Nat.add_sub_cancel]
    ring

/-- `W g s` as a sum of its steps, for `s ≥ q`, when `W g s = 0` for `s ≥ Hm`. -/
theorem W_steps (q Hm : ℕ) (f : ℕ → ℝ) (hz : ∀ s, Hm ≤ s → f s = 0) (s : ℕ) (hs : q ≤ s) :
    ∑ h ∈ Finset.Icc q Hm, (if h ≤ s then (f h - (if q < h then f (h - 1) else 0)) else 0) = f s := by
  rw [← Finset.sum_filter]
  by_cases hH : Hm < q
  · have : Finset.Icc q Hm = ∅ := by simp; omega
    rw [this]; simp
    exact (hz s (by omega)).symm
  · have hqH : q ≤ Hm := by omega
    have e : (Finset.Icc q Hm).filter (fun h => h ≤ s) = Finset.Icc q (min s Hm) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [e, Dstep_tele q f _ (le_min hs hqH)]
    rcases le_total s Hm with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, hz Hm le_rfl, hz s h1]

theorem Dstep_sum_zero (q P Hm : ℕ) (W : ℕ → ℕ → ℚ) (d : ℕ)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) (k : ℕ) :
    ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k = 0 := by
  by_cases hH : Hm < q
  · have : Finset.Icc q Hm = ∅ := by simp; omega
    rw [this]; simp
  · unfold Dstep
    rw [Dstep_tele q (fun h => ((W (Nat.gcd (d * k) P) h : ℚ) : ℝ)) Hm (by omega)]
    simp [hz k Hm le_rfl]

theorem rcF_steps (q P Hm d t : ℕ) (W : ℕ → ℕ → ℚ) (hq : 1 ≤ q)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) :
    ((rcF q P W d t : ℚ) : ℝ) =
      ∑ h ∈ Finset.Icc q Hm, ∑ k ∈ Finset.Icc 1 (t / h), Dstep q P W d h k / k := by
  unfold rcF
  push_cast
  have h1 : ∀ j ∈ Finset.Icc 1 (t / q),
      ((W (Nat.gcd (d * j) P) (t / j) : ℚ) : ℝ) / j =
      ∑ h ∈ Finset.Icc q Hm, (if h ≤ t / j then Dstep q P W d h j / j else 0) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjq : q ≤ t / j := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q)).1 hj.2
      nlinarith
    have := W_steps q Hm (fun s => ((W (Nat.gcd (d * j) P) s : ℚ) : ℝ))
      (fun s hs => by simp [hz j s hs]) (t / j) hjq
    rw [← this, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    unfold Dstep
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Finset.mem_Icc] at hh
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hj3⟩
    refine ⟨hj1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at hj3 ⊢
    nlinarith
  · rintro ⟨hj1, hj2⟩
    have h2 : j * h ≤ t := (Nat.le_div_iff_mul_le (by omega)).1 hj2
    refine ⟨⟨hj1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    · rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith

theorem per_mod (g : ℕ → ℝ) (P : ℕ) (hg : ∀ x, g (x + P) = g x) : ∀ n x, g (x + n * P) = g x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [Nat.succ_mul, ← add_assoc, hg, ih]

theorem per_reduce (D : ℕ → ℝ) (c m B R : ℝ) (P : ℕ) (hP : 0 < P)
    (hper : ∀ k, D (k + P) = D k)
    (hc : c * P = ∑ k ∈ Finset.Icc 1 P, D k)
    (hm : m * P = ∑ x ∈ range P, ∑ j ∈ range x, (D (j + 1) - c))
    (hB : ∀ x < P, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B)
    (hR : ∀ x < P, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R) :
    (∀ x, |(∑ j ∈ range x, (D (j + 1) - c)) - m| ≤ B) ∧
    (∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (D (i + 1) - c)) - m)| ≤ R) := by
  set S : ℕ → ℝ := fun x => ∑ j ∈ range x, (D (j + 1) - c) with hS
  set Rr : ℕ → ℝ := fun x => ∑ j ∈ range x, (S (j + 1) - m) with hRr
  have hSP : S P = 0 := by
    simp only [hS]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have : ∑ j ∈ range P, D (j + 1) = ∑ k ∈ Finset.Icc 1 P, D k := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => D k) 0 P 1]
      congr 1
    rw [this, ← hc]; ring
  have hSper : ∀ x, S (x + P) = S x := by
    intro x
    simp only [hS]
    rw [add_comm x P, Finset.sum_range_add]
    have h1 : ∑ j ∈ range P, (D (j + 1) - c) = 0 := hSP
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [show P + j + 1 = j + 1 + P by ring, hper]
  have hRP : Rr P = 0 := by
    simp only [hRr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have h1 : ∑ j ∈ range P, S (j + 1) = ∑ x ∈ range P, S x := by
      have a1 := Finset.sum_range_succ' S P
      have a2 := Finset.sum_range_succ S P
      have a3 : S 0 = 0 := by simp [hS]
      rw [a3] at a1
      linarith
    rw [h1, ← hm]; ring
  have hRper : ∀ x, Rr (x + P) = Rr x := by
    intro x
    simp only [hRr]
    rw [add_comm x P, Finset.sum_range_add]
    have h1 : ∑ j ∈ range P, (S (j + 1) - m) = 0 := hRP
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [show P + j + 1 = j + 1 + P by ring, hSper]
  have hSm := per_mod S P hSper
  have hRm := per_mod Rr P hRper
  constructor
  · intro x
    have e : S x = S (x % P) := by
      have := hSm (x / P) (x % P)
      rw [Nat.mod_add_div'] at this
      exact this
    have h2 := hB (x % P) (Nat.mod_lt _ hP)
    show |S x - m| ≤ B
    rw [e]
    exact h2
  · intro x
    have e : Rr x = Rr (x % P) := by
      have := hRm (x / P) (x % P)
      rw [Nat.mod_add_div'] at this
      exact this
    have h2 := hR (x % P) (Nat.mod_lt _ hP)
    show |Rr x| ≤ R
    rw [e]
    exact h2

/-- the same step weights as a rational. -/
def Dq (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) : ℚ :=
  W (Nat.gcd (d * k) P) h - (if q < h then W (Nat.gcd (d * k) P) (h - 1) else 0)

theorem Dstep_eq (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) :
    Dstep q P W d h k = ((Dq q P W d h k : ℚ) : ℝ) := by
  unfold Dstep Dq
  split_ifs <;> push_cast <;> ring

theorem Dstep_per (q P : ℕ) (W : ℕ → ℕ → ℚ) (d h k : ℕ) :
    Dstep q P W d h (k + P) = Dstep q P W d h k := by
  unfold Dstep
  rw [mul_add, mul_comm d P]
  rw [Nat.gcd_add_mul_left_left]

/-- THE LEMMA FOR PART 2.  Table `W` (rational, only `W g s` with `s ≥ q` matters) with `W (gcd (d k) P) s = 0`
for `s ≥ Hm`.  For each step `h ∈ [q, Hm]` let `D h k = Dq q P W d h k` (the step of `W` at `h`; period `P` in `k`),
`c h` its mean over a period, `S_h x = ∑_{j<x} (D h (j+1) - c h)`, `m h` the mean of `S_h` over `x < P`,
`B h ≥ max_{x<P} |S_h x - m h|`, `R h ≥ max_{x<P} |∑_{j<x} (S_h (j+1) - m h)|`.  Then for every `t ≥ 4 Hm`,
`|F(t) + ∑_h c_h log h| ≤ E1/t + E2/t²` with `F = rcF q P W d` and
`E1 = ∑_h h (B_h + |c_h|/2)`, `E2 = ∑_h h² (3|c_h|/8 + 2 R_h)`.  (So `L = -∑ c_h log h`.) -/
theorem sharp_tail_rcF (q P Hm d : ℕ) (W : ℕ → ℕ → ℚ) (hq : 1 ≤ q) (hP : 0 < P)
    (hz : ∀ k s, Hm ≤ s → W (Nat.gcd (d * k) P) s = 0) (c m B R : ℕ → ℚ)
    (hc : ∀ h ∈ Finset.Icc q Hm, c h * P = ∑ k ∈ Finset.Icc 1 P, Dq q P W d h k)
    (hm : ∀ h ∈ Finset.Icc q Hm, m h * P =
      ∑ x ∈ range P, ∑ j ∈ range x, (Dq q P W d h (j + 1) - c h))
    (hB : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |(∑ j ∈ range x, (Dq q P W d h (j + 1) - c h)) - m h| ≤ B h)
    (hR : ∀ h ∈ Finset.Icc q Hm, ∀ x < P,
      |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq q P W d h (i + 1) - c h)) - m h)| ≤ R h)
    (t : ℕ) (ht0 : 0 < t) (ht : 4 * Hm ≤ t) :
    |((rcF q P W d t : ℚ) : ℝ) + ∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ) * Real.log h| ≤
      ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) * (B h + |c h| / 2) : ℚ) : ℝ) / t +
        ((∑ h ∈ Finset.Icc q Hm, (h : ℚ) ^ 2 * (3 * |c h| / 8 + 2 * R h) : ℚ) : ℝ) / (t : ℝ) ^ 2 := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have red : ∀ h ∈ Finset.Icc q Hm,
      (∀ x, |(∑ j ∈ range x, (Dstep q P W d h (j + 1) - ((c h : ℚ) : ℝ))) - ((m h : ℚ) : ℝ)| ≤ ((B h : ℚ) : ℝ)) ∧
      (∀ x, |∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dstep q P W d h (i + 1) - ((c h : ℚ) : ℝ))) -
        ((m h : ℚ) : ℝ))| ≤ ((R h : ℚ) : ℝ)) := by
    intro h hh
    apply per_reduce (Dstep q P W d h) _ _ _ _ P hP (fun k => Dstep_per q P W d h k)
    · have := congrArg (fun r : ℚ => (r : ℝ)) (hc h hh)
      simp only [Dstep_eq]
      push_cast at this
      exact this
    · have := congrArg (fun r : ℚ => (r : ℝ)) (hm h hh)
      simp only [Dstep_eq]
      push_cast at this
      exact this
    · intro x hx
      have := hB h hh x hx
      have h2 : (((|(∑ j ∈ range x, (Dq q P W d h (j + 1) - c h)) - m h| : ℚ)) : ℝ) ≤ ((B h : ℚ) : ℝ) := by
        exact_mod_cast this
      simp only [Dstep_eq]
      push_cast at h2
      exact h2
    · intro x hx
      have := hR h hh x hx
      have h2 : ((|∑ j ∈ range x, ((∑ i ∈ range (j + 1), (Dq q P W d h (i + 1) - c h)) - m h)| : ℚ) : ℝ) ≤
          ((R h : ℚ) : ℝ) := by exact_mod_cast this
      simp only [Dstep_eq]
      push_cast at h2
      exact h2
  have hD : ∀ k, ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k = 0 := fun k => Dstep_sum_zero q P Hm W d hz k
  have hcs : ∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ) = 0 := by
    have h1 : (∑ h ∈ Finset.Icc q Hm, ((c h : ℚ) : ℝ)) * P =
        ∑ k ∈ Finset.Icc 1 P, ∑ h ∈ Finset.Icc q Hm, Dstep q P W d h k := by
      rw [Finset.sum_mul, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      have := congrArg (fun r : ℚ => (r : ℝ)) (hc h hh)
      push_cast at this
      simp only [Dstep_eq]
      exact this
    rw [Finset.sum_congr rfl (fun k _ => hD k)] at h1
    simp only [Finset.sum_const_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 hPr.ne'
  have := sharp_sum (Finset.Icc q Hm) (Dstep q P W d) (fun h => ((c h : ℚ) : ℝ)) (fun h => ((m h : ℚ) : ℝ))
    (fun h => ((B h : ℚ) : ℝ)) (fun h => ((R h : ℚ) : ℝ))
    (fun h hh => by rw [Finset.mem_Icc] at hh; omega)
    (fun h hh => (red h hh).1) (fun h hh => (red h hh).2) hD hcs t ht0
    (fun h hh => by rw [Finset.mem_Icc] at hh; omega)
  rw [← rcF_steps q P Hm d t W hq hz] at this
  push_cast
  convert this using 3



def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f (n + 1)

theorem sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

def mloop (a : ℕ → ℤ) (P Cn : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | n + 1, x, S, acc => mloop a P Cn n (x + 1) (S + P * a (x + 1) - Cn) (acc + S)

def cloop (a : ℕ → ℤ) (P Cn Mn Bn Rn : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, x, S, T =>
    (decide (-Bn ≤ P * S - Mn ∧ P * S - Mn ≤ Bn) && decide (-Rn ≤ T ∧ T ≤ Rn)) &&
      cloop a P Cn Mn Bn Rn n (x + 1) (S + P * a (x + 1) - Cn) (T + P * (S + P * a (x + 1) - Cn) - Mn)

def Sn (a : ℕ → ℤ) (P Cn : ℤ) (x : ℕ) : ℤ := ∑ j ∈ range x, (P * a (j + 1) - Cn)
def Tn (a : ℕ → ℤ) (P Cn Mn : ℤ) (x : ℕ) : ℤ := ∑ j ∈ range x, (P * Sn a P Cn (j + 1) - Mn)

theorem Sn_succ (a : ℕ → ℤ) (P Cn : ℤ) (x : ℕ) : Sn a P Cn (x + 1) = Sn a P Cn x + P * a (x + 1) - Cn := by
  unfold Sn; rw [Finset.sum_range_succ]; ring

theorem Tn_succ (a : ℕ → ℤ) (P Cn Mn : ℤ) (x : ℕ) :
    Tn a P Cn Mn (x + 1) = Tn a P Cn Mn x + P * Sn a P Cn (x + 1) - Mn := by
  unfold Tn; rw [Finset.sum_range_succ]; ring

theorem mloop_eq (a : ℕ → ℤ) (P Cn : ℤ) : ∀ n x S acc, S = Sn a P Cn x →
    mloop a P Cn n x S acc = acc + ∑ i ∈ range n, Sn a P Cn (x + i) := by
  intro n
  induction n with
  | zero => intro x S acc _; simp [mloop]
  | succ n ih =>
    intro x S acc hS
    simp only [mloop]
    rw [ih (x + 1) _ _ (by rw [Sn_succ, hS]), Finset.sum_range_succ']
    simp only [add_zero]
    rw [← hS]
    have : ∀ i, x + 1 + i = x + (i + 1) := fun i => by ring
    simp only [this]
    ring

theorem cloop_sound (a : ℕ → ℤ) (P Cn Mn Bn Rn : ℤ) : ∀ n x S T, S = Sn a P Cn x → T = Tn a P Cn Mn x →
    cloop a P Cn Mn Bn Rn n x S T = true →
    ∀ i < n, (-Bn ≤ P * Sn a P Cn (x + i) - Mn ∧ P * Sn a P Cn (x + i) - Mn ≤ Bn) ∧
      (-Rn ≤ Tn a P Cn Mn (x + i) ∧ Tn a P Cn Mn (x + i) ≤ Rn) := by
  intro n
  induction n with
  | zero => intro x S T _ _ _ i hi; omega
  | succ n ih =>
    intro x S T hS hT hc i hi
    simp only [cloop, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hS' : S + P * a (x + 1) - Cn = Sn a P Cn (x + 1) := by rw [Sn_succ, hS]
    have hT' : T + P * (S + P * a (x + 1) - Cn) - Mn = Tn a P Cn Mn (x + 1) := by
      rw [Tn_succ, hT, hS']
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp only [add_zero]; rw [hS] at h1; rw [hT] at h2; exact ⟨h1, h2⟩
    · have := ih (x + 1) _ _ hS' hT' h3 (i - 1) (by omega)
      rw [show x + 1 + (i - 1) = x + i by omega] at this
      exact this

def chk1 (an : ℕ → ℕ → ℕ → ℤ) (d h : ℕ) (Cn Mn Bn Rn : ℤ) : Bool :=
  decide (0 ≤ Bn ∧ 0 ≤ Rn) && decide (sumTo (an d h) 420 = Cn) &&
    decide (mloop (an d h) 420 Cn 420 0 0 0 = Mn) && cloop (an d h) 420 Cn Mn Bn Rn 420 0 0 0

def chkRange (an : ℕ → ℕ → ℕ → ℤ) (d : ℕ) (Cl Ml Bl Rl : List ℤ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, h0 => chk1 an d h0 (Cl.getD (h0 - 6) 0) (Ml.getD (h0 - 6) 0) (Bl.getD (h0 - 6) 0) (Rl.getD (h0 - 6) 0) &&
      chkRange an d Cl Ml Bl Rl n (h0 + 1)

theorem chkRange_sound (an : ℕ → ℕ → ℕ → ℤ) (d : ℕ) (Cl Ml Bl Rl : List ℤ) : ∀ n h0, chkRange an d Cl Ml Bl Rl n h0 = true →
    ∀ h, h0 ≤ h → h < h0 + n →
      chk1 an d h (Cl.getD (h - 6) 0) (Ml.getD (h - 6) 0) (Bl.getD (h - 6) 0) (Rl.getD (h - 6) 0) = true := by
  intro n
  induction n with
  | zero => intro h0 _ h h1 h2; omega
  | succ n ih =>
    intro h0 hc h h1 h2
    simp only [chkRange, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hc.1
    · exact ih (h0 + 1) hc.2 h e (by omega)

/-- the rational statements for one step `h` from `chk1` -/
theorem chk1_hyps (W : ℕ → ℕ → ℚ) (DEN : ℚ) (hDEN : 0 < DEN) (an : ℕ → ℕ → ℕ → ℤ) (d h : ℕ) (Cn Mn Bn Rn : ℤ)
    (hDq : ∀ k, Dq 6 420 W d h k = (an d h k : ℚ) / DEN)
    (hc : chk1 an d h Cn Mn Bn Rn = true) :
    (0 ≤ (Bn : ℚ) ∧ 0 ≤ (Rn : ℚ)) ∧
    ((Cn : ℚ) / (DEN * 420)) * 420 = ∑ k ∈ Finset.Icc 1 420, Dq 6 420 W d h k ∧
    ((Mn : ℚ) / (DEN * 420 ^ 2)) * 420 =
      ∑ x ∈ range 420, ∑ j ∈ range x, (Dq 6 420 W d h (j + 1) - (Cn : ℚ) / (DEN * 420)) ∧
    (∀ x < 420, |(∑ j ∈ range x, (Dq 6 420 W d h (j + 1) - (Cn : ℚ) / (DEN * 420))) -
        (Mn : ℚ) / (DEN * 420 ^ 2)| ≤ (Bn : ℚ) / (DEN * 420 ^ 2)) ∧
    (∀ x < 420, |∑ j ∈ range x, ((∑ i ∈ range (j + 1),
        (Dq 6 420 W d h (i + 1) - (Cn : ℚ) / (DEN * 420))) - (Mn : ℚ) / (DEN * 420 ^ 2))| ≤
        (Rn : ℚ) / (DEN * 420 ^ 2)) := by
  simp only [chk1, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hBR, hC⟩, hM⟩, hL⟩ := hc
  set a := an d h with ha
  have hCs : Cn = ∑ k ∈ range 420, a (k + 1) := by rw [← hC, sumTo_eq]
  have hMs : Mn = ∑ x ∈ range 420, Sn a 420 Cn x := by
    have := mloop_eq a 420 Cn 420 0 0 0 (by simp [Sn])
    rw [hM] at this; simpa using this
  have hS : ∀ x, (∑ j ∈ range x, (Dq 6 420 W d h (j + 1) - (Cn : ℚ) / (DEN * 420))) =
      (Sn a 420 Cn x : ℚ) / (DEN * 420) := by
    intro x
    unfold Sn
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [hDq]; field_simp
  refine ⟨⟨by exact_mod_cast hBR.1, by exact_mod_cast hBR.2⟩, ?_, ?_, ?_, ?_⟩
  · have e : ∑ k ∈ Finset.Icc 1 420, Dq 6 420 W d h k = ∑ k ∈ range 420, (a (k + 1) : ℚ) / DEN := by
      rw [show Finset.Icc 1 420 = Finset.Ico 1 (420 + 1) by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hDq, add_comm]
    rw [e, ← Finset.sum_div, hCs]; push_cast; field_simp
  · simp only [hS]
    rw [hMs]; push_cast; rw [← Finset.sum_div]; field_simp
  · intro x hx
    have hpos : (0 : ℚ) < DEN * 420 ^ 2 := by positivity
    have := (cloop_sound a 420 Cn Mn Bn Rn 420 0 0 0 (by simp [Sn]) (by simp [Tn]) hL x hx)
    simp only [zero_add] at this
    have h1 := this.1
    have h1a : (-(Bn : ℚ)) ≤ 420 * (Sn a 420 Cn x : ℚ) - Mn := by exact_mod_cast h1.1
    have h1b : 420 * (Sn a 420 Cn x : ℚ) - Mn ≤ Bn := by exact_mod_cast h1.2
    have e : (Sn a 420 Cn x : ℚ) / (DEN * 420) - (Mn : ℚ) / (DEN * 420 ^ 2) =
        (420 * (Sn a 420 Cn x : ℚ) - Mn) / (DEN * 420 ^ 2) := by field_simp <;> ring
    rw [hS x, e, abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [abs_le]; exact ⟨h1a, h1b⟩
  · intro x hx
    have hpos : (0 : ℚ) < DEN * 420 ^ 2 := by positivity
    have := (cloop_sound a 420 Cn Mn Bn Rn 420 0 0 0 (by simp [Sn]) (by simp [Tn]) hL x hx)
    simp only [zero_add] at this
    have h2 := this.2
    have h2a : (-(Rn : ℚ)) ≤ (Tn a 420 Cn Mn x : ℚ) := by exact_mod_cast h2.1
    have h2b : (Tn a 420 Cn Mn x : ℚ) ≤ Rn := by exact_mod_cast h2.2
    have e : ∑ j ∈ range x, ((∑ i ∈ range (j + 1),
        (Dq 6 420 W d h (i + 1) - (Cn : ℚ) / (DEN * 420))) - (Mn : ℚ) / (DEN * 420 ^ 2)) =
        (Tn a 420 Cn Mn x : ℚ) / (DEN * 420 ^ 2) := by
      simp only [hS]
      unfold Tn
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    rw [e, abs_div, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [abs_le]; exact ⟨h2a, h2b⟩


/-! ### logs, rational approximation `lgQ` with error `≤ 1/10^7` -/

def Lk (k : ℕ) : ℚ := 2 * ∑ i ∈ range 8, (1 / (2 * (k : ℚ) - 1)) ^ (2 * i + 1) / (2 * i + 1)
def lgQ (n : ℕ) : ℚ := ∑ k ∈ Icc 2 n, Lk k
def Ek (k : ℕ) : ℚ := 4 / (2 * (k : ℚ) - 1) ^ 17

theorem log_step (k : ℕ) (hk : 2 ≤ k) :
    |Real.log k - Real.log ((k - 1 : ℕ) : ℝ) - ((Lk k : ℚ) : ℝ)| ≤ ((Ek k : ℚ) : ℝ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hy0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) - 1) := by
    apply div_nonneg <;> linarith
  have hy1 : 1 / (2 * (k : ℝ) - 1) ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le <;> linarith
  have h := log_ratio_bound (1 / (2 * (k : ℝ) - 1)) hy0 (by linarith) 8
  have e1 : (1 + 1 / (2 * (k : ℝ) - 1)) / (1 - 1 / (2 * (k : ℝ) - 1)) = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h2k : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
    have hy : 1 / (2 * (k : ℝ) - 1) * (2 * (k : ℝ) - 1) = 1 := by field_simp
    have h1y : (1 - 1 / (2 * (k : ℝ) - 1)) ≠ 0 := by linarith
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [div_eq_div_iff h1y hk1]
    linear_combination hy
  have e2 : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) = Real.log k - Real.log ((k - 1 : ℕ) : ℝ) := by
    apply Real.log_div
    · linarith
    · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  rw [e1, e2] at h
  have hL : ((Lk k : ℚ) : ℝ) = 2 * ∑ i ∈ range 8, (1 / (2 * (k : ℝ) - 1)) ^ (2 * i + 1) / (2 * i + 1) := by
    unfold Lk; push_cast; rfl
  rw [hL]
  refine le_trans h ?_
  have hE : ((Ek k : ℚ) : ℝ) = 4 * (1 / (2 * (k : ℝ) - 1)) ^ 17 := by
    unfold Ek; push_cast; field_simp
  rw [hE]
  have hp : 0 ≤ (1 / (2 * (k : ℝ) - 1)) ^ (2 * 8 + 1) := pow_nonneg hy0 _
  have h1y : (1 : ℝ) / 2 ≤ 1 - 1 / (2 * (k : ℝ) - 1) := by linarith
  rw [div_le_iff₀ (by linarith)]
  have hp17 : 0 ≤ (1 / (2 * (k : ℝ) - 1)) ^ 17 := pow_nonneg hy0 _
  have h17 : (1 / (2 * (k : ℝ) - 1)) ^ (2 * 8 + 1) = (1 / (2 * (k : ℝ) - 1)) ^ 17 := by norm_num
  rw [h17]
  have := mul_le_mul_of_nonneg_left h1y hp17
  linarith

theorem log_lg (n : ℕ) (hn : 1 ≤ n) :
    |Real.log n - ((lgQ n : ℚ) : ℝ)| ≤ ((∑ k ∈ Icc 2 n, Ek k : ℚ) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [lgQ]
  | succ n hn ih =>
    have hs : Icc 2 (n + 1) = insert (n + 1) (Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (n + 1) ∉ Icc 2 n := by simp
    have hn1 : n + 1 - 1 = n := by omega
    have := log_step (n + 1) (by omega)
    rw [hn1] at this
    unfold lgQ at ih ⊢
    rw [hs, Finset.sum_insert hnot, Finset.sum_insert hnot]
    push_cast at ih this ⊢
    rw [abs_le] at *
    constructor <;> linarith [ih.1, ih.2, this.1, this.2]

theorem Ek_sum : ∑ k ∈ Icc 2 60, Ek k ≤ 1 / 10 ^ 7 := by decide +kernel

theorem lg_err (h : ℕ) (h1 : 2 ≤ h) (h2 : h ≤ 60) :
    |Real.log h - ((lgQ h : ℚ) : ℝ)| ≤ 1 / 10 ^ 7 := by
  refine le_trans (log_lg h (by omega)) ?_
  have : (∑ k ∈ Icc 2 h, Ek k) ≤ ∑ k ∈ Icc 2 60, Ek k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro k hk _
      have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast (Finset.mem_Icc.1 (by simpa using hk) : 2 ≤ k ∧ k ≤ 60).1
      unfold Ek
      exact div_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  have h3 := le_trans this Ek_sum
  have h5 : ((∑ k ∈ Icc 2 h, Ek k : ℚ) : ℝ) ≤ ((1 / 10 ^ 7 : ℚ) : ℝ) := Rat.cast_le.2 h3
  have h6 : ((1 / 10 ^ 7 : ℚ) : ℝ) = 1 / 10 ^ 7 := by norm_num
  rw [h6] at h5
  exact h5

/-! ### the final numeric check and the tail theorem -/

def cq (DEN : ℚ) (Cl : List ℤ) (h : ℕ) : ℚ := (Cl.getD (h - 6) 0 : ℚ) / (DEN * 420)
def mq (DEN : ℚ) (Ml : List ℤ) (h : ℕ) : ℚ := (Ml.getD (h - 6) 0 : ℚ) / (DEN * 420 ^ 2)
def Bq (DEN : ℚ) (Bl : List ℤ) (h : ℕ) : ℚ := (Bl.getD (h - 6) 0 : ℚ) / (DEN * 420 ^ 2)
def Rq (DEN : ℚ) (Rl : List ℤ) (h : ℕ) : ℚ := (Rl.getD (h - 6) 0 : ℚ) / (DEN * 420 ^ 2)

def E1q (DEN : ℚ) (Cl Bl : List ℤ) : ℚ := ∑ h ∈ Finset.Icc (6:ℕ) 60, (h : ℚ) * (Bq DEN Bl h + |cq DEN Cl h| / 2)
def E2q (DEN : ℚ) (Cl Rl : List ℤ) : ℚ := ∑ h ∈ Finset.Icc (6:ℕ) 60, (h : ℚ) ^ 2 * (3 * |cq DEN Cl h| / 8 + 2 * Rq DEN Rl h)

def numOK (DEN : ℚ) (Cl Bl Rl : List ℤ) (N : ℕ) : Prop :=
  1 ≤ -(∑ h ∈ Finset.Icc 6 60, cq DEN Cl h * lgQ h) - (1 / 10 ^ 7) * (∑ h ∈ Finset.Icc 6 60, |cq DEN Cl h|)
    - E1q DEN Cl Bl / N - E2q DEN Cl Rl / (N : ℚ) ^ 2

instance (DEN : ℚ) (Cl Bl Rl : List ℤ) (N : ℕ) : Decidable (numOK DEN Cl Bl Rl N) := by unfold numOK; infer_instance

theorem tail_gen (W : ℕ → ℕ → ℚ) (DEN : ℚ) (hDEN : 0 < DEN) (an : ℕ → ℕ → ℕ → ℤ) (d : ℕ)
    (hz : ∀ k s, 60 ≤ s → W (Nat.gcd (d * k) 420) s = 0)
    (hDq : ∀ h k, Dq 6 420 W d h k = (an d h k : ℚ) / DEN)
    (Cl Ml Bl Rl : List ℤ) (N : ℕ) (hN : 240 ≤ N)
    (c1 : chkRange an d Cl Ml Bl Rl 11 6 = true) (c2 : chkRange an d Cl Ml Bl Rl 11 17 = true)
    (c3 : chkRange an d Cl Ml Bl Rl 11 28 = true) (c4 : chkRange an d Cl Ml Bl Rl 11 39 = true)
    (c5 : chkRange an d Cl Ml Bl Rl 11 50 = true) (hnum : numOK DEN Cl Bl Rl N) :
    ∀ t, N ≤ t → 1 ≤ rcF 6 420 W d t := by
  intro t ht
  have hall : ∀ h ∈ Finset.Icc 6 60,
      chk1 an d h (Cl.getD (h - 6) 0) (Ml.getD (h - 6) 0) (Bl.getD (h - 6) 0) (Rl.getD (h - 6) 0) = true := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    by_cases a1 : h < 17
    · exact chkRange_sound an d Cl Ml Bl Rl 11 6 c1 h hh.1 (by omega)
    by_cases a2 : h < 28
    · exact chkRange_sound an d Cl Ml Bl Rl 11 17 c2 h (by omega) (by omega)
    by_cases a3 : h < 39
    · exact chkRange_sound an d Cl Ml Bl Rl 11 28 c3 h (by omega) (by omega)
    by_cases a4 : h < 50
    · exact chkRange_sound an d Cl Ml Bl Rl 11 39 c4 h (by omega) (by omega)
    · exact chkRange_sound an d Cl Ml Bl Rl 11 50 c5 h (by omega) (by omega)
  have H := fun h hh => chk1_hyps W DEN hDEN an d h _ _ _ _ (hDq h) (hall h hh)
  have key := sharp_tail_rcF 6 420 60 d W (by norm_num) (by norm_num) hz (cq DEN Cl) (mq DEN Ml) (Bq DEN Bl) (Rq DEN Rl)
    (fun h hh => (H h hh).2.1) (fun h hh => (H h hh).2.2.1) (fun h hh => (H h hh).2.2.2.1)
    (fun h hh => (H h hh).2.2.2.2) t (by omega) (by omega)
  have hB0 : ∀ h ∈ Finset.Icc 6 60, 0 ≤ Bq DEN Bl h := fun h hh => by
    have := (H h hh).1.1
    unfold Bq; positivity
  have hR0 : ∀ h ∈ Finset.Icc 6 60, 0 ≤ Rq DEN Rl h := fun h hh => by
    have := (H h hh).1.2
    unfold Rq; positivity
  have hE1 : 0 ≤ E1q DEN Cl Bl := Finset.sum_nonneg fun h hh => by
    have := hB0 h hh; positivity
  have hE2 : 0 ≤ E2q DEN Cl Rl := Finset.sum_nonneg fun h hh => by
    have := hR0 h hh; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have htN : (N : ℝ) ≤ t := by exact_mod_cast ht
  have hE1r : (0 : ℝ) ≤ ((E1q DEN Cl Bl : ℚ) : ℝ) := by exact_mod_cast hE1
  have hE2r : (0 : ℝ) ≤ ((E2q DEN Cl Rl : ℚ) : ℝ) := by exact_mod_cast hE2
  have d1 : ((E1q DEN Cl Bl : ℚ) : ℝ) / t ≤ ((E1q DEN Cl Bl : ℚ) : ℝ) / N :=
    div_le_div_of_nonneg_left hE1r hNr htN
  have d2 : ((E2q DEN Cl Rl : ℚ) : ℝ) / (t : ℝ) ^ 2 ≤ ((E2q DEN Cl Rl : ℚ) : ℝ) / (N : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hE2r (by positivity) (by nlinarith)
  -- log replaced by rational
  have hlog : ∑ h ∈ Finset.Icc 6 60, ((cq DEN Cl h : ℚ) : ℝ) * Real.log h ≤
      ∑ h ∈ Finset.Icc 6 60, ((cq DEN Cl h : ℚ) : ℝ) * ((lgQ h : ℚ) : ℝ) +
        (1 / 10 ^ 7) * ∑ h ∈ Finset.Icc 6 60, |((cq DEN Cl h : ℚ) : ℝ)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h hh
    rw [Finset.mem_Icc] at hh
    have := lg_err h (by omega) hh.2
    have e : ((cq DEN Cl h : ℚ) : ℝ) * Real.log h = ((cq DEN Cl h : ℚ) : ℝ) * ((lgQ h : ℚ) : ℝ) +
        ((cq DEN Cl h : ℚ) : ℝ) * (Real.log h - ((lgQ h : ℚ) : ℝ)) := by ring
    rw [e]
    have : ((cq DEN Cl h : ℚ) : ℝ) * (Real.log h - ((lgQ h : ℚ) : ℝ)) ≤ 1 / 10 ^ 7 * |((cq DEN Cl h : ℚ) : ℝ)| := by
      calc _ ≤ |((cq DEN Cl h : ℚ) : ℝ) * (Real.log h - ((lgQ h : ℚ) : ℝ))| := le_abs_self _
        _ = |((cq DEN Cl h : ℚ) : ℝ)| * |Real.log h - ((lgQ h : ℚ) : ℝ)| := abs_mul _ _
        _ ≤ |((cq DEN Cl h : ℚ) : ℝ)| * (1 / 10 ^ 7) := by
          apply mul_le_mul_of_nonneg_left (lg_err h (by omega) hh.2) (abs_nonneg _)
        _ = _ := by ring
    linarith
  have hnumR : (1 : ℝ) ≤ -(∑ h ∈ Finset.Icc 6 60, ((cq DEN Cl h : ℚ) : ℝ) * ((lgQ h : ℚ) : ℝ)) -
      (1 / 10 ^ 7) * (∑ h ∈ Finset.Icc 6 60, |((cq DEN Cl h : ℚ) : ℝ)|) - ((E1q DEN Cl Bl : ℚ) : ℝ) / N -
      ((E2q DEN Cl Rl : ℚ) : ℝ) / (N : ℝ) ^ 2 := by
    have := (show ((1 : ℚ) : ℝ) ≤ _ from Rat.cast_le.2 hnum)
    push_cast at this
    simpa [Rat.cast_abs] using this
  have key' := (abs_le.1 key).1
  have hF : ((rcF 6 420 W d t : ℚ) : ℝ) = ((rcF 6 420 W d t : ℚ) : ℝ) := rfl
  have : (1 : ℝ) ≤ ((rcF 6 420 W d t : ℚ) : ℝ) := by
    simp only [E1q, E2q] at *
    linarith
  exact_mod_cast this

end R5TC
