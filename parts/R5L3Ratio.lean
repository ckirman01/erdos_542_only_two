import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import TauCeti.NumberTheory.Mertens
import parts.R5LocalAF

/-!
# R5L3Ratio (task t97, package P9)   module `parts.r5p9.R5L3Ratio`
namespace JoinP.L3P: PrimeBlocks (t37) + L3Ratio (t46) + `l3_ratio_premise`, `l3_block_premise` (L3Final l.90-1233 without the LocalAF copy l.190-567).
-/

namespace JoinP
namespace L3P
/-!
# L3Ratio (task t46): the prime input of the L3 cell step, `ρ_{N_{i-1}} ≤ R_i ρ_{N_i}`, `i = 7 .. 40`

Self-contained (Mathlib + PaperLib + TauCeti only): the text of parts/primeblocks/PrimeBlocks.lean (t37) VERBATIM, then the section `L3Ratio`
at the end (new in t46).  `s42rho` and `l3N` are the definitions of parts/sieve42L3/L3Cell.lean (same text).
leanlib_check: exit=0, no unproved goal (no warning about unproved goals); the printed dependency list of `l3_ratio`: propext, Classical.choice, Quot.sound only.

## Statement
  `l3_ratio (i : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) : s42rho (l3N (i - 1)) ≤ (l3R i : ℝ) * s42rho (l3N i)`
with `l3R i = 1 + rnum (i-7) / 10^6 : ℚ` (table below).  This is exactly the hypothesis `hR` of `l3_cell_up` / `l3_cell_low` (L3Cell.lean)
for the rows `i = 7 .. 40` (`t_i = 3.5 .. 20`; level N_6 = 20 = ⌊e^3⌋ is the Legendre base).  Block `k = i - 7`: `Nn k = l3N (k+6)`
(`l3r_Nn_eq`), so the primes of the block are the block `k` of t37 (`primeblock_sum_le`).
## Proof
`ρ_b = ρ_a ∏_{a<p≤b} (1-1/p)` (`l3r_split`); `1 ≤ e^{1/(p-1)} (1-1/p)` (from `1+u ≤ e^u`, `l3r_factor`);
`1/(p-1) ≤ (1+1/n)/p` for `p ≥ n+1` (`l3r_inv`); hence `ρ_a ≤ exp((1+1/n) S) ρ_b` when `∑_{a<p≤b} 1/p ≤ S`, `n ≤ a` (`l3r_gen`).
Then `n = nlow k = ⌊(211/128)^(k+6)⌋ ≤ N_k` (`211/128 ≤ e^{1/2}` by the Taylor sum, `l3r_nlow`), `S = qnum k/10^6` (t37),
`exp x ≤ 1 + x + x²/2 + 2x³/9` for `0 ≤ x ≤ 1` (`Real.exp_bound`, `l3r_exp`), and `R_i` = that polynomial rounded UP to 10^-6 (`l3r_num`, norm_num per row).
## The table  R_i = 1 + rnum_{i-7}/10^6  (`rnTab`)
[line with measured numbers left out]
  Compare the true ratio rho_{N_{i-1}}/rho_{N_i} (float): R_i - 1 is 1.00 .. 1.10 times the true value for i <= 25 (kernel blocks of t37),
  1.17 .. 1.29 times for i >= 26 (t37 window blocks).
## STEP 2: the DP with these R_i (python float program /work/build/dp.py, not committed; b0 = 3, h = 1/2, cells as in L3Cell)
 Base row 6: Legendre eps = 4*2^8 e^{-y}/(b rho_20), b = log 4, and trivial (1+4/(b x))/rho_20 - 1.  Row i >= 7: cells j < i exact (-1); j = i: U = min(S_i/(b rho_i) - 1, 1/rho_i - 1),
 L = -1 (S_i = block bound, rho_i = rho_20/prod R); j > i: U = max(0, R(U'+W)-W) (and <= 1/rho_i - 1), L = max(-1, min(0, R(L'-W')+W')) for j >= i+4 else -1.
 f(r) = suffix max over cells of max(U(y), -min(L(y+b))/2.4), r = y/t_i; I = int_{4.2}^inf f dr (cells y <= 240).
[line with measured numbers left out]
 The loss against the true ratios comes from the window blocks i >= 26.  Using n = 20 instead of nlow k (1/n term too coarse) gives I = .041 at row 40: the nlow table matters.
## OPEN (not in this file): the table checker (L3Rows<k>.lean), the base-row lemma (Legendre + trivial bound, rho_20 exact), the cells j = i,
 the analytic decay row for y > 240, the induction for t > 20 (rows i > 40 need ratio bounds beyond e^20; wj_hth gives about 1.11).
-/

/-!
# PrimeBlocks (t37): upper bounds of `∑_{e^a < p ≤ e^b} 1/p` over the 34 blocks of width 1/2 in log scale, `a = 3 .. 19.5`

Sieve L3 input (parts/sieve42L3/ScoutL3.lean, I-B): `R_i = ρ_{N_{i-1}}/ρ_{N_i}` needs these block sums with `(1+θ) h/t_i`, θ ≤ .3, h = 1/2.
Nodes `t_k = 3 + k/2` (`tn k`), `N_k = ⌊e^{t_k}⌋₊` (`Nn k`), block k = primes in `(N_k, N_{k+1}]`.
* k = 0..18 (primes up to N_19 = 268337): KERNEL computation (`decide +kernel`): `M ∑ 1/p ≤ ∑_{n in block, gcd(n, X_n)=1} ⌈M/n⌉`
  (`X_n = (n-1)!` for n ≤ 601, `600!` else; M = 10^12, chunks of 2048 to keep the kernel recursion shallow).  The proved bound is the
  float value rounded up to 10^-6 (the exact kernel value is within 10^-8 of it).
* k = 19..33 (e^12.5 .. e^20): library `E2Bound` (`abs_vonMangoldtErrorTwo_le`) → `|∑_{x<n≤y} Λ n/n - log(y/x)| ≤ 97/1400 + 26/√x`
  (x ≥ 10^5; text of parts/windowjoin/WindowsProved.lean, section E1) and `1/p ≤ Λ p/(p log x)`:  `∑ ≤ (1/2 + 97/1400 + 26/1.284^(6+k)) / t_k`.

Theorems (the printed dependency list: propext, Classical.choice, Quot.sound):
* `blk_k` (k = 0..33): `∑ p ∈ Finset.Ioc (Nn k) (Nn (k+1)) with p.Prime, (1:ℝ)/p ≤ c_k/1000000`
* `primeblock_sum_le (k) (hk : k < 34)`: same with `c_k = qnum k` (table below)
* `primeblock_sum_le_ratio (k) (hk : k < 34)`: `∑ ≤ (13/10) * ((1/2) / tn (k+1))`  (so θ' = .3 for the DP form `(1+θ) h / t_i`, t_i = right node;
  max ratio .. see table: 1.289 at k = 19).
Note: a form `∑_{N_{i-1} < p ≤ N} 1/p ≤ (1+θ) log(t_N/t_{i-1})` for EVERY N in a block is false for N just above N_{i-1} (one prime
1/p ≈ e^-a beats (1+θ)·(log p - a)/a); only whole blocks are bounded.  Sub-blocks: use the block bound.

| block | (a, b] | true float | proved bound | ratio to (1/2)/b | method |
[line with measured numbers left out]

Checked: leanlib_check exit=0 (2 min .. 9 min depending on load).  The same statements are also in PrimeBlocksSmall.lean (k ≤ 18) and PrimeBlocksLarge.lean (k ≥ 19).
-/



open Finset

/-- `t k = 3 + k/2`. -/
noncomputable def tn (k : ℕ) : ℝ := 3 + (k : ℝ) / 2

/-- the node `N_k = ⌊e^{t_k}⌋`. -/
noncomputable def Nn (k : ℕ) : ℕ := ⌊Real.exp (tn k)⌋₊

def PP : ℕ := Nat.factorial 600

def term (M n : ℕ) : ℕ := if Nat.gcd n (if n ≤ 601 then Nat.factorial (n - 1) else PP) = 1 then (M + n - 1) / n else 0

def T (M lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => T M lo k + term M (lo + k + 1)

theorem term_ge {M n : ℕ} (hn : n.Prime) : (1 : ℝ) / n ≤ (term M n : ℝ) / M ∨ M = 0 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · exact Or.inr hM
  left
  have hn2 := hn.two_le
  have hcop : Nat.gcd n (if n ≤ 601 then Nat.factorial (n - 1) else PP) = 1 := by
    have : Nat.Coprime n (if n ≤ 601 then Nat.factorial (n - 1) else PP) := by
      rw [Nat.Prime.coprime_iff_not_dvd hn]
      intro hd
      split_ifs at hd with h
      · have := (Nat.Prime.dvd_factorial hn).1 hd
        omega
      · have := (Nat.Prime.dvd_factorial hn).1 (show n ∣ Nat.factorial 600 from hd)
        omega
    exact this
  simp only [term, hcop, ite_true]
  have h1 : M ≤ n * ((M + n - 1) / n) := by
    have := Nat.div_add_mod (M + n - 1) n
    have := Nat.mod_lt (M + n - 1) (show 0 < n by omega)
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_le_div_iff₀ hnR hMR]
  have : (M : ℝ) ≤ n * (((M + n - 1) / n : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

theorem sum_le_T (M lo : ℕ) (hM : 0 < M) :
    ∀ len : ℕ, ∑ p ∈ Ioc lo (lo + len) with p.Prime, (1 : ℝ) / p ≤ (T M lo len : ℝ) / M := by
  intro len
  induction len with
  | zero => simp [T]
  | succ k ih =>
    rw [Finset.sum_filter] at ih ⊢
    rw [show lo + (k + 1) = (lo + k) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have hT : (T M lo (k + 1) : ℝ) = (T M lo k : ℝ) + (term M (lo + k + 1) : ℝ) := by simp [T]
    rw [hT, add_div]
    have h2 : (if (lo + k + 1).Prime then (1 : ℝ) / ((lo + k + 1 : ℕ) : ℝ) else 0) ≤
        (term M (lo + k + 1) : ℝ) / M := by
      split_ifs with hp
      · rcases term_ge (M := M) hp with h | h
        · exact h
        · omega
      · positivity
    linarith

/-- `c` chunks of length `s` from `lo`, then a rest of length `r` (chunking keeps the kernel recursion shallow). -/
def Tc (M lo s : ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => Tc M lo s c + T M (lo + c * s) s

def TT (M lo s c r : ℕ) : ℕ := Tc M lo s c + T M (lo + c * s) r

theorem sum_le_Tc (M lo s : ℕ) (hM : 0 < M) :
    ∀ c : ℕ, ∑ p ∈ Ioc lo (lo + c * s) with p.Prime, (1 : ℝ) / p ≤ (Tc M lo s c : ℝ) / M := by
  intro c
  induction c with
  | zero => simp [Tc]
  | succ c ih =>
    have hs := sum_le_T M (lo + c * s) hM s
    have hsplit : ∑ p ∈ Ioc lo (lo + (c + 1) * s) with p.Prime, (1 : ℝ) / p =
        ∑ p ∈ Ioc lo (lo + c * s) with p.Prime, (1 : ℝ) / p +
          ∑ p ∈ Ioc (lo + c * s) (lo + c * s + s) with p.Prime, (1 : ℝ) / p := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        show lo + (c + 1) * s = lo + c * s + s by ring]
      exact (Finset.sum_Ioc_consecutive _ (by omega) (by omega)).symm
    have hT : (Tc M lo s (c + 1) : ℝ) = (Tc M lo s c : ℝ) + (T M (lo + c * s) s : ℝ) := by simp [Tc]
    rw [hsplit, hT, add_div]
    linarith

theorem sum_le_TT (M lo s c r : ℕ) (hM : 0 < M) :
    ∑ p ∈ Ioc lo (lo + c * s + r) with p.Prime, (1 : ℝ) / p ≤ (TT M lo s c r : ℝ) / M := by
  have h1 := sum_le_Tc M lo s hM c
  have h2 := sum_le_T M (lo + c * s) hM r
  have hsplit : ∑ p ∈ Ioc lo (lo + c * s + r) with p.Prime, (1 : ℝ) / p =
      ∑ p ∈ Ioc lo (lo + c * s) with p.Prime, (1 : ℝ) / p +
        ∑ p ∈ Ioc (lo + c * s) (lo + c * s + r) with p.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    exact (Finset.sum_Ioc_consecutive _ (by omega) (by omega)).symm
  have hT : (TT M lo s c r : ℝ) = (Tc M lo s c : ℝ) + (T M (lo + c * s) r : ℝ) := by simp [TT]
  rw [hsplit, hT, add_div]
  linarith

theorem exp_half_lo : (1648721270 : ℝ) / 10 ^ 9 ≤ Real.exp (1 / 2) := by
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  have h3 := Real.exp_pos (1 / 2)
  by_contra h
  push Not at h
  nlinarith

theorem exp_half_hi : Real.exp (1 / 2) ≤ (1648721271 : ℝ) / 10 ^ 9 := by
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  by_contra h
  push Not at h
  nlinarith

theorem exp_tn (k : ℕ) : Real.exp (tn k) = Real.exp 3 * Real.exp (1 / 2) ^ k := by
  rw [tn, show (3 : ℝ) + (k : ℝ) / 2 = 3 + (k : ℝ) * (1 / 2) by ring, Real.exp_add, Real.exp_nat_mul]

theorem exp3_lo : ((27182818283 : ℝ) / 10 ^ 10) ^ 3 ≤ Real.exp 3 := by
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith) 3

theorem exp3_hi : Real.exp 3 ≤ ((27182818286 : ℝ) / 10 ^ 10) ^ 3 := by
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) 3

theorem exp_tn_lo (k N : ℕ)
    (h : (N : ℝ) ≤ ((27182818283 : ℝ) / 10 ^ 10) ^ 3 * ((1648721270 : ℝ) / 10 ^ 9) ^ k) :
    N ≤ Nn k := by
  apply Nat.le_floor
  rw [exp_tn]
  refine h.trans (mul_le_mul exp3_lo (pow_le_pow_left₀ (by norm_num) exp_half_lo k) (by positivity)
    (Real.exp_pos 3).le)

theorem exp_tn_hi (k N : ℕ)
    (h : ((27182818286 : ℝ) / 10 ^ 10) ^ 3 * ((1648721271 : ℝ) / 10 ^ 9) ^ k < N + 1) :
    Nn k ≤ N := by
  have h1 : Real.exp (tn k) < N + 1 := by
    rw [exp_tn]
    refine lt_of_le_of_lt ?_ h
    exact mul_le_mul exp3_hi (pow_le_pow_left₀ (Real.exp_pos _).le exp_half_hi k) (by positivity)
      (by positivity)
  have := (Nat.floor_lt (Real.exp_pos _).le).2 (by exact_mod_cast h1)
  unfold Nn
  omega

/-- one block: `lo = N_k`, `hi = N_{k+1}`, `c` a numerator over `10^6`. -/
theorem block_bound (k lo hi c : ℕ)
    (hlo : (lo : ℝ) ≤ ((27182818283 : ℝ) / 10 ^ 10) ^ 3 * ((1648721270 : ℝ) / 10 ^ 9) ^ k)
    (hhi : ((27182818286 : ℝ) / 10 ^ 10) ^ 3 * ((1648721271 : ℝ) / 10 ^ 9) ^ (k + 1) < hi + 1)
    (hT : TT (10 ^ 12) lo 2048 ((hi - lo) / 2048) ((hi - lo) % 2048) ≤ c * 10 ^ 6) (hlh : lo ≤ hi := by norm_num) :
    ∑ p ∈ Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p ≤ (c : ℝ) / 1000000 := by
  have h1 := exp_tn_lo k lo hlo
  have h2 := exp_tn_hi (k + 1) hi hhi
  have hdm : lo + (hi - lo) / 2048 * 2048 + (hi - lo) % 2048 = hi := by
    have := Nat.div_add_mod (hi - lo) 2048
    omega
  have hsub : Ioc (Nn k) (Nn (k + 1)) ⊆ Ioc lo (lo + (hi - lo) / 2048 * 2048 + (hi - lo) % 2048) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    omega
  have hM := sum_le_TT (10 ^ 12) lo 2048 ((hi - lo) / 2048) ((hi - lo) % 2048) (by norm_num)
  have hc : (((10 ^ 12 : ℕ)) : ℝ) = 10 ^ 12 := by norm_num
  rw [hc] at hM
  have hmono : ∑ p ∈ Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p
      ≤ ∑ p ∈ Ioc lo (lo + (hi - lo) / 2048 * 2048 + (hi - lo) % 2048) with p.Prime, (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hsub hn.1, hn.2⟩
    · intros; positivity
  have hT' : (TT (10 ^ 12) lo 2048 ((hi - lo) / 2048) ((hi - lo) % 2048) : ℝ) ≤ c * 10 ^ 6 := by
    exact_mod_cast hT
  have h3 : (TT (10 ^ 12) lo 2048 ((hi - lo) / 2048) ((hi - lo) % 2048) : ℝ) / 10 ^ 12 ≤ (c : ℝ) / 1000000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  exact hmono.trans (hM.trans h3)

/-- [line with measured numbers left out] -/
theorem blk_0 : ∑ p ∈ Finset.Ioc (Nn 0) (Nn 1) with p.Prime, (1 : ℝ) / p ≤ 110220 / 1000000 :=
  block_bound 0 20 33 110220 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_1 : ∑ p ∈ Finset.Ioc (Nn 1) (Nn 2) with p.Prime, (1 : ℝ) / p ≤ 114818 / 1000000 :=
  block_bound 1 33 54 114818 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_2 : ∑ p ∈ Finset.Ioc (Nn 2) (Nn 3) with p.Prime, (1 : ℝ) / p ≤ 111994 / 1000000 :=
  block_bound 2 54 90 111994 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_3 : ∑ p ∈ Finset.Ioc (Nn 3) (Nn 4) with p.Prime, (1 : ℝ) / p ≤ 87290 / 1000000 :=
  block_bound 3 90 148 87290 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_4 : ∑ p ∈ Finset.Ioc (Nn 4) (Nn 5) with p.Prime, (1 : ℝ) / p ≤ 99858 / 1000000 :=
  block_bound 4 148 244 99858 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_5 : ∑ p ∈ Finset.Ioc (Nn 5) (Nn 6) with p.Prime, (1 : ℝ) / p ≤ 81616 / 1000000 :=
  block_bound 5 244 403 81616 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_6 : ∑ p ∈ Finset.Ioc (Nn 6) (Nn 7) with p.Prime, (1 : ℝ) / p ≤ 79760 / 1000000 :=
  block_bound 6 403 665 79760 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_7 : ∑ p ∈ Finset.Ioc (Nn 7) (Nn 8) with p.Prime, (1 : ℝ) / p ≤ 71366 / 1000000 :=
  block_bound 7 665 1096 71366 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_8 : ∑ p ∈ Finset.Ioc (Nn 8) (Nn 9) with p.Prime, (1 : ℝ) / p ≤ 67478 / 1000000 :=
  block_bound 8 1096 1808 67478 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_9 : ∑ p ∈ Finset.Ioc (Nn 9) (Nn 10) with p.Prime, (1 : ℝ) / p ≤ 63844 / 1000000 :=
  block_bound 9 1808 2980 63844 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_10 : ∑ p ∈ Finset.Ioc (Nn 10) (Nn 11) with p.Prime, (1 : ℝ) / p ≤ 58851 / 1000000 :=
  block_bound 10 2980 4914 58851 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_11 : ∑ p ∈ Finset.Ioc (Nn 11) (Nn 12) with p.Prime, (1 : ℝ) / p ≤ 57215 / 1000000 :=
  block_bound 11 4914 8103 57215 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_12 : ∑ p ∈ Finset.Ioc (Nn 12) (Nn 13) with p.Prime, (1 : ℝ) / p ≤ 53951 / 1000000 :=
  block_bound 12 8103 13359 53951 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_13 : ∑ p ∈ Finset.Ioc (Nn 13) (Nn 14) with p.Prime, (1 : ℝ) / p ≤ 50920 / 1000000 :=
  block_bound 13 13359 22026 50920 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_14 : ∑ p ∈ Finset.Ioc (Nn 14) (Nn 15) with p.Prime, (1 : ℝ) / p ≤ 48688 / 1000000 :=
  block_bound 14 22026 36315 48688 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_15 : ∑ p ∈ Finset.Ioc (Nn 15) (Nn 16) with p.Prime, (1 : ℝ) / p ≤ 46603 / 1000000 :=
  block_bound 15 36315 59874 46603 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_16 : ∑ p ∈ Finset.Ioc (Nn 16) (Nn 17) with p.Prime, (1 : ℝ) / p ≤ 44164 / 1000000 :=
  block_bound 16 59874 98715 44164 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_17 : ∑ p ∈ Finset.Ioc (Nn 17) (Nn 18) with p.Prime, (1 : ℝ) / p ≤ 42516 / 1000000 :=
  block_bound 17 98715 162754 42516 (by norm_num) (by norm_num) (by decide +kernel)

/-- [line with measured numbers left out] -/
theorem blk_18 : ∑ p ∈ Finset.Ioc (Nn 18) (Nn 19) with p.Prime, (1 : ℝ) / p ≤ 40776 / 1000000 :=
  block_bound 18 162754 268337 40776 (by norm_num) (by norm_num) (by decide +kernel)


/-- `∑_{x<p≤y} 1/p ≤ (∑_{x<n≤y} Λ n / n) / log x`, `1 < x`. -/
theorem prime_sum_le_window {x y : ℝ} (hx : 1 < x) :
    ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, (1 : ℝ) / p ≤
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ)) / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  rw [Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_Ioc.1 hn
  have hxn : x < n := by
    have := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
    linarith
  split_ifs with hp
  · have hn0 : (0 : ℝ) < n := by linarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlog : Real.log x ≤ Real.log n := Real.log_le_log (by linarith) hxn.le
    rw [div_div, div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  · exact div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)) hlx.le

theorem exp_quarter_lo : (1284 : ℝ) / 1000 ≤ Real.exp (1 / 4) := by
  have h1 : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
  have h2 := exp_half_lo
  have h3 := Real.exp_pos (1 / 4)
  by_contra h
  push Not at h
  nlinarith

theorem exp_twelve_ge : (100000 : ℝ) ≤ Real.exp 12 := by
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h := Real.exp_one_gt_d9
  calc (100000 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 12

/-- the window bound for the block `k ≥ 18` (`x = e^{t_k} ≥ e^12`): the prime sum is at most
`(1/2 + 97/1400 + 26/1.284^{6+k}) / t_k`. -/
theorem win_block (k : ℕ) (hk : 18 ≤ k) :
    ∑ p ∈ Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p ≤
      (1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k)) / (3 + (k : ℝ) / 2) := by
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hx12 : (12 : ℝ) ≤ tn k := by unfold tn; linarith
  have hxe : (100000 : ℝ) ≤ Real.exp (tn k) := exp_twelve_ge.trans (Real.exp_le_exp.2 hx12)
  have hxy : Real.exp (tn k) ≤ Real.exp (tn (k + 1)) := Real.exp_le_exp.2 (by unfold tn; push_cast; linarith)
  have hE : LocalAF.E2Bound := fun {_} hy => PaperLib.ArithmeticFunction.abs_vonMangoldtErrorTwo_le hy
  have hw := LocalAF.window_bound hE hxe hxy
  have hlogr : Real.log (Real.exp (tn (k + 1)) / Real.exp (tn k)) = 1 / 2 := by
    rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    unfold tn; push_cast; ring
  rw [hlogr] at hw
  have hsq : ((1284 : ℝ) / 1000) ^ (6 + k) ≤ Real.sqrt (Real.exp (tn k)) := by
    rw [← Real.exp_half]
    have : Real.exp (tn k / 2) = Real.exp (1 / 4) ^ (6 + k) := by
      rw [← Real.exp_nat_mul]; congr 1; unfold tn; push_cast; ring
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) exp_quarter_lo _
  have hsq0 : 0 < ((1284 : ℝ) / 1000) ^ (6 + k) := by positivity
  have h26 : 26 / Real.sqrt (Real.exp (tn k)) ≤ 26 / ((1284 : ℝ) / 1000) ^ (6 + k) :=
    div_le_div_of_nonneg_left (by norm_num) hsq0 hsq
  have hwin : ∑ n ∈ Ioc ⌊Real.exp (tn k)⌋₊ ⌊Real.exp (tn (k + 1))⌋₊,
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ 1 / 2 + 97 / 1400 + 26 / ((1284 : ℝ) / 1000) ^ (6 + k) := by
    have := (abs_le.1 hw).2
    linarith
  have hx1 : 1 < Real.exp (tn k) := by linarith
  have hmain := prime_sum_le_window (y := Real.exp (tn (k + 1))) hx1
  have hlog : Real.log (Real.exp (tn k)) = 3 + (k : ℝ) / 2 := by rw [Real.log_exp]; rfl
  rw [hlog] at hmain
  have hlpos : 0 < 3 + (k : ℝ) / 2 := by linarith
  unfold Nn
  exact hmain.trans (div_le_div_of_nonneg_right hwin hlpos.le)

/-- [line with measured numbers left out] -/
theorem blk_19 : ∑ p ∈ Finset.Ioc (Nn 19) (Nn 20) with p.Prime, (1 : ℝ) / p ≤ 49561 / 1000000 := by
  refine (win_block 19 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_20 : ∑ p ∈ Finset.Ioc (Nn 20) (Nn 21) with p.Prime, (1 : ℝ) / p ≤ 46800 / 1000000 := by
  refine (win_block 20 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_21 : ∑ p ∈ Finset.Ioc (Nn 21) (Nn 22) with p.Prime, (1 : ℝ) / p ≤ 44426 / 1000000 := by
  refine (win_block 21 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_22 : ∑ p ∈ Finset.Ioc (Nn 22) (Nn 23) with p.Prime, (1 : ℝ) / p ≤ 42358 / 1000000 := by
  refine (win_block 22 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_23 : ∑ p ∈ Finset.Ioc (Nn 23) (Nn 24) with p.Prime, (1 : ℝ) / p ≤ 40536 / 1000000 := by
  refine (win_block 23 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_24 : ∑ p ∈ Finset.Ioc (Nn 24) (Nn 25) with p.Prime, (1 : ℝ) / p ≤ 38912 / 1000000 := by
  refine (win_block 24 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_25 : ∑ p ∈ Finset.Ioc (Nn 25) (Nn 26) with p.Prime, (1 : ℝ) / p ≤ 37452 / 1000000 := by
  refine (win_block 25 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_26 : ∑ p ∈ Finset.Ioc (Nn 26) (Nn 27) with p.Prime, (1 : ℝ) / p ≤ 36126 / 1000000 := by
  refine (win_block 26 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_27 : ∑ p ∈ Finset.Ioc (Nn 27) (Nn 28) with p.Prime, (1 : ℝ) / p ≤ 34915 / 1000000 := by
  refine (win_block 27 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_28 : ∑ p ∈ Finset.Ioc (Nn 28) (Nn 29) with p.Prime, (1 : ℝ) / p ≤ 33799 / 1000000 := by
  refine (win_block 28 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_29 : ∑ p ∈ Finset.Ioc (Nn 29) (Nn 30) with p.Prime, (1 : ℝ) / p ≤ 32767 / 1000000 := by
  refine (win_block 29 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_30 : ∑ p ∈ Finset.Ioc (Nn 30) (Nn 31) with p.Prime, (1 : ℝ) / p ≤ 31806 / 1000000 := by
  refine (win_block 30 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_31 : ∑ p ∈ Finset.Ioc (Nn 31) (Nn 32) with p.Prime, (1 : ℝ) / p ≤ 30908 / 1000000 := by
  refine (win_block 31 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_32 : ∑ p ∈ Finset.Ioc (Nn 32) (Nn 33) with p.Prime, (1 : ℝ) / p ≤ 30065 / 1000000 := by
  refine (win_block 32 (by norm_num)).trans ?_
  norm_num

/-- [line with measured numbers left out] -/
theorem blk_33 : ∑ p ∈ Finset.Ioc (Nn 33) (Nn 34) with p.Prime, (1 : ℝ) / p ≤ 29272 / 1000000 := by
  refine (win_block 33 (by norm_num)).trans ?_
  norm_num



/-- the numerators `c_k` of the proved bounds `c_k / 10^6`. -/
def qnum (k : ℕ) : ℕ := [110220, 114818, 111994, 87290, 99858, 81616, 79760, 71366, 67478, 63844, 58851, 57215, 53951, 50920, 48688, 46603, 44164, 42516, 40776, 49561, 46800, 44426, 42358, 40536, 38912, 37452, 36126, 34915, 33799, 32767, 31806, 30908, 30065, 29272].getD k 0

theorem primeblock_sum_le (k : ℕ) (hk : k < 34) :
    ∑ p ∈ Finset.Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p ≤ (qnum k : ℝ) / 1000000 := by
  interval_cases k
  · simpa [qnum] using blk_0
  · simpa [qnum] using blk_1
  · simpa [qnum] using blk_2
  · simpa [qnum] using blk_3
  · simpa [qnum] using blk_4
  · simpa [qnum] using blk_5
  · simpa [qnum] using blk_6
  · simpa [qnum] using blk_7
  · simpa [qnum] using blk_8
  · simpa [qnum] using blk_9
  · simpa [qnum] using blk_10
  · simpa [qnum] using blk_11
  · simpa [qnum] using blk_12
  · simpa [qnum] using blk_13
  · simpa [qnum] using blk_14
  · simpa [qnum] using blk_15
  · simpa [qnum] using blk_16
  · simpa [qnum] using blk_17
  · simpa [qnum] using blk_18
  · simpa [qnum] using blk_19
  · simpa [qnum] using blk_20
  · simpa [qnum] using blk_21
  · simpa [qnum] using blk_22
  · simpa [qnum] using blk_23
  · simpa [qnum] using blk_24
  · simpa [qnum] using blk_25
  · simpa [qnum] using blk_26
  · simpa [qnum] using blk_27
  · simpa [qnum] using blk_28
  · simpa [qnum] using blk_29
  · simpa [qnum] using blk_30
  · simpa [qnum] using blk_31
  · simpa [qnum] using blk_32
  · simpa [qnum] using blk_33

theorem primeblock_sum_le_ratio (k : ℕ) (hk : k < 34) :
    ∑ p ∈ Finset.Ioc (Nn k) (Nn (k + 1)) with p.Prime, (1 : ℝ) / p ≤ (13 / 10) * ((1 / 2) / tn (k + 1)) := by
  refine (primeblock_sum_le k hk).trans ?_
  unfold tn
  interval_cases k <;> norm_num [qnum]


section L3Ratio
-- ===== new in t46 =====
open Finset

noncomputable section
open Classical

/-- verbatim `s42rho` of parts/sieve42/BuchstabD.lean and parts/sieve42L3/L3Cell.lean. -/
def s42rho (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

theorem s42rho_succ (n : ℕ) :
    s42rho (n + 1) = if (n + 1).Prime then s42rho n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) else s42rho n := by
  unfold s42rho
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  by_cases h : (n + 1).Prime
  · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]
    ring
  · rw [if_neg h, if_neg h]

theorem s42rho_pos (n : ℕ) : 0 < s42rho n := by
  unfold s42rho
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [sub_pos, div_lt_one hp0]
  linarith

/-- the levels `N_i = ⌊e^{i/2}⌋` of L3Cell.lean (verbatim). -/
def l3N (i : ℕ) : ℕ := ⌊Real.exp ((i : ℝ) / 2)⌋₊

/-- `ρ_b = ρ_a ∏_{a < p ≤ b} (1 - 1/p)`. -/
theorem l3r_split (a b : ℕ) (hab : a ≤ b) :
    s42rho b = s42rho a * ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [s42rho_succ, ih]
    have : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [this, Finset.filter_insert]
    by_cases h : (b + 1).Prime
    · rw [if_pos h, if_pos h, Finset.prod_insert (by simp)]; push_cast; ring
    · rw [if_neg h, if_neg h]

/-- one prime: `1 ≤ exp(1/(p-1)) (1 - 1/p)` (from `1 + u ≤ e^u`). -/
theorem l3r_factor (p : ℕ) (hp : 2 ≤ p) : 1 ≤ Real.exp (1 / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) := by
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have h := Real.add_one_le_exp (1 / ((p : ℝ) - 1))
  have hid : (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) = 1 := by
    field_simp; ring
  have hnn : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one h0]; linarith
  calc (1 : ℝ) = (1 / ((p : ℝ) - 1) + 1) * (1 - 1 / (p : ℝ)) := hid.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hnn

/-- `1/(p-1) ≤ (1 + 1/n)/p` for `p - 1 ≥ n ≥ 1`. -/
theorem l3r_inv (p n : ℕ) (hn : 1 ≤ n) (hnp : n + 1 ≤ p) :
    1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < p := by linarith
  have e1 : 1 / ((p : ℝ) - 1) = (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by
    field_simp; ring
  have e2 : 1 / ((p : ℝ) - 1) ≤ 1 / (n : ℝ) :=
    one_div_le_one_div_of_le hn0 (by linarith)
  rw [e1]
  have : (1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ≤ (1 / (p : ℝ)) * (1 + 1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- THE GENERIC RATIO BOUND: if `∑_{a < p ≤ b} 1/p ≤ S` and `n ≤ a`, `1 ≤ n`, then `ρ_a ≤ exp((1+1/n) S) ρ_b`. -/
theorem l3r_gen (a b n : ℕ) (hab : a ≤ b) (hn : 1 ≤ n) (hna : n ≤ a) (S : ℝ)
    (hS : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p ≤ S) :
    s42rho a ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * s42rho b := by
  set F := (Finset.Ioc a b).filter Nat.Prime with hF
  have hmem : ∀ p ∈ F, 2 ≤ p ∧ n + 1 ≤ p := by
    intro p hp
    simp only [hF, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.two_le, by omega⟩
  have hprod : 1 ≤ Real.exp (∑ p ∈ F, 1 / ((p : ℝ) - 1)) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod₀ (fun p hp => l3r_factor p (hmem p hp).1)
  have hsig : ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ (1 + 1 / (n : ℝ)) * S := by
    calc ∑ p ∈ F, 1 / ((p : ℝ) - 1) ≤ ∑ p ∈ F, (1 + 1 / (n : ℝ)) * (1 / (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => l3r_inv p n hn (hmem p hp).2)
      _ = (1 + 1 / (n : ℝ)) * ∑ p ∈ F, (1 : ℝ) / p := by rw [Finset.mul_sum]
      _ ≤ (1 + 1 / (n : ℝ)) * S := mul_le_mul_of_nonneg_left hS (by positivity)
  have hE := Real.exp_le_exp.2 hsig
  have hP : 0 ≤ ∏ p ∈ F, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hq : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).1
    have h0 : (0 : ℝ) < p := by linarith
    rw [sub_nonneg, div_le_one h0]; linarith
  have hr := s42rho_pos a
  rw [l3r_split a b hab]
  have h2 : 1 ≤ Real.exp ((1 + 1 / (n : ℝ)) * S) * ∏ p ∈ F, (1 - 1 / (p : ℝ)) :=
    hprod.trans (mul_le_mul_of_nonneg_right hE hP)
  nlinarith

/-- `exp x ≤ 1 + x + x²/2 + 2x³/9` for `0 ≤ x ≤ 1`. -/
theorem l3r_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h' := (abs_le.1 h).2
  simp [Finset.sum_range_succ, Nat.factorial] at h'
  norm_num at h'
  linarith

-- ===== the table and the link to the blocks of t37 =====

/-- lower bounds `n_k ≤ N_k = ⌊e^{3+k/2}⌋` (`⌊(211/128)^(k+6)⌋`, `211/128 ≤ e^{1/2}`). -/
def nlowTab : List ℕ := [20, 33, 54, 89, 148, 244, 402, 663, 1093, 1803, 2972, 4900, 8078, 13316, 21950, 36184, 59647, 98325, 162083, 267185, 440437, 726034, 1196822, 1972886, 3252179, 5361015, 8837298, 14567734, 24014000, 39585578, 65254352, 107567721, 177318665, 292298738]
/-- `R_{k+7} = 1 + rnum_k / 10^6`. -/
def rnTab : List ℕ := [122773, 125663, 120904, 92320, 105812, 85431, 83269, 74110, 69890, 65978, 60650, 58906, 55449, 52250, 49902, 47713, 45160, 43438, 41623, 50817, 47919, 45433, 43273, 41373, 39683, 38166, 36790, 35534, 34379, 33312, 32319, 31393, 30523, 29706]
def nlow (k : ℕ) : ℕ := nlowTab.getD k 0
def rnum (k : ℕ) : ℕ := rnTab.getD k 0

theorem l3r_Nn_eq (k : ℕ) : Nn k = l3N (k + 6) := by
  unfold Nn l3N tn
  congr 2
  push_cast; ring

theorem l3r_half : (211 / 128 : ℝ) ≤ Real.exp (1 / 2) := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

theorem l3r_nlow (k : ℕ) (hk : k < 34) : nlow k ≤ Nn k := by
  have h1 : tn k = ((k + 6 : ℕ) : ℝ) * (1 / 2) := by unfold tn; push_cast; ring
  have h2 : Real.exp (tn k) = Real.exp (1 / 2) ^ (k + 6) := by rw [h1, Real.exp_nat_mul]
  have h3 : ((211 / 128 : ℝ)) ^ (k + 6) ≤ Real.exp (tn k) := by
    rw [h2]; exact pow_le_pow_left₀ (by norm_num) l3r_half _
  have h4 : (nlow k : ℝ) ≤ (211 / 128 : ℝ) ^ (k + 6) := by
    interval_cases k <;> norm_num [nlow, nlowTab]
  exact Nat.le_floor (h4.trans h3)

theorem l3r_num (k : ℕ) (hk : k < 34) :
    (1 + 1 / (nlow k : ℝ)) * ((qnum k : ℝ) / 1000000) ≤ 1 ∧
    1 + (1 + 1 / (nlow k : ℝ)) * ((qnum k : ℝ) / 1000000) + ((1 + 1 / (nlow k : ℝ)) * ((qnum k : ℝ) / 1000000)) ^ 2 / 2
      + 2 * ((1 + 1 / (nlow k : ℝ)) * ((qnum k : ℝ) / 1000000)) ^ 3 / 9 ≤ 1 + (rnum k : ℝ) / 1000000 := by
  interval_cases k <;> norm_num [nlow, nlowTab, qnum, rnum, rnTab]

/-- **the ratio bound for block `k`**: `ρ_{N_k} ≤ (1 + rnum_k/10^6) ρ_{N_{k+1}}`. -/
theorem l3r_row (k : ℕ) (hk : k < 34) :
    s42rho (Nn k) ≤ (1 + (rnum k : ℝ) / 1000000) * s42rho (Nn (k + 1)) := by
  have hb := primeblock_sum_le k hk
  have hmono : Nn k ≤ Nn (k + 1) := by
    unfold Nn
    apply Nat.floor_mono
    apply Real.exp_le_exp.2
    unfold tn; push_cast; linarith
  have hn1 : 1 ≤ nlow k := by
    interval_cases k <;> norm_num [nlow, nlowTab]
  have h := l3r_gen (Nn k) (Nn (k + 1)) (nlow k) hmono hn1 (l3r_nlow k hk) ((qnum k : ℝ) / 1000000) hb
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (s42rho_pos _).le
  obtain ⟨hx1, hx2⟩ := l3r_num k hk
  have hx0 : 0 ≤ (1 + 1 / (nlow k : ℝ)) * ((qnum k : ℝ) / 1000000) := by positivity
  exact (l3r_exp _ hx0 hx1).trans hx2

/-- the table of ratio bounds `R_i`, `i = 7 .. 40` (rows of L3Cell: `ρ_{N_{i-1}} ≤ R_i ρ_{N_i}`). -/
def l3R (i : ℕ) : ℚ := 1 + (rnum (i - 7) : ℚ) / 1000000

/-- **THE PRIME INPUT of `l3_cell_up` / `l3_cell_low`** (L3Cell.lean), rows `i = 7 .. 40` (`t_i = i/2 = 3.5 .. 20`):
`ρ_{N_{i-1}} ≤ R_i ρ_{N_i}` with `l3N i = ⌊e^{i/2}⌋` and `R_i = l3R i` (table in the header). -/
theorem l3_ratio (i : ℕ) (h7 : 7 ≤ i) (h40 : i ≤ 40) :
    s42rho (l3N (i - 1)) ≤ (l3R i : ℝ) * s42rho (l3N i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 7 := ⟨i - 7, by omega⟩
  have h := l3r_row k (by omega)
  rw [l3r_Nn_eq, l3r_Nn_eq] at h
  have e1 : k + 7 - 1 = k + 6 := by omega
  have e2 : k + 1 + 6 = k + 7 := by omega
  rw [e1]; rw [e2] at h
  unfold l3R
  simpa using h

end
end L3Ratio

-- ===== new in t47: the premises of parts/l3wire/L3Wire.lean =====
section L3Premises
open Finset
noncomputable section
open Classical

theorem l3_ratio_premise :
    ∀ i : ℕ, 7 ≤ i → i ≤ 40 → s42rho (l3N (i - 1)) ≤ (l3R i : ℝ) * s42rho (l3N i) :=
  fun i h7 h40 => l3_ratio i h7 h40

theorem l3_block_premise :
    ∀ i : ℕ, 7 ≤ i → i ≤ 40 →
      ∑ p ∈ (Finset.Ioc (l3N (i - 1)) (l3N i)).filter Nat.Prime, (1 : ℝ) / p ≤ (qnum (i - 7) : ℝ) / 1000000 := by
  intro i h7 h40
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 7 := ⟨i - 7, by omega⟩
  have h := primeblock_sum_le k (by omega)
  rw [l3r_Nn_eq, l3r_Nn_eq] at h
  have e1 : k + 7 - 1 = k + 6 := by omega
  have e2 : k + 1 + 6 = k + 7 := by omega
  have e3 : k + 7 - 7 = k := by omega
  rw [e1, e3]
  rw [e2] at h
  exact h

end
end L3Premises
end L3P
end JoinP

