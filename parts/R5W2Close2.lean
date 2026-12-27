import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import parts.R5Rc
import parts.R5ChainStep
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5WayTwo
import parts.R5T4bClose
import parts.R5Budget20c
import parts.R5WinFrame
import parts.R5WinSteps

/-!
# R5W2Close2 (task t100): the closing step of way two for n >= 2^96 (namespace W2Close2), premises as hypotheses
Source: parts/w2close2/W2Close2.lean Part 6 (l.2747-3047).  Parts 1-5 of the old file are NOT copied: Part 1 = R5WayTwo (w2Free, w2_close, ...), Part 2 = R5T4bFrame,
R5Sharp4bEps, R5T4bClose (t4b_h2, t4b_P7, t4b_rows_all, w2_hstart, w2_hKU; namespace R5T4bClose), Part 3 = R5Budget20c, Part 4 (window step functions fAll fAbel w20X w20low3X) =
R5WinFrame / R5WinSteps, Part 5 (Claim96Stmt, claim_all) is dropped (the join of the tree is R5JoinLow/Mid/Tail).
Differences to the old text: (a) the agreement lemmas 6.1 link R5WinSteps/R5WinFrame (root `fAll` ..., `R1W.*`) to `Budget20c.*`; (b) `R5WayTwo.w2_close` is stated with
`R5WayTwo.w2D / w2rho / H` while the window premises use the root `w2D / w2rho` of R5WinFrame / R5Mertens: `w2D_eq`, `w2rho_eq` are `rfl` bridges;
(c) no `claim_all`.  Statements of PMid, PAbel, PAbel3, PAbel4, PLow, PLow3, PHbr, PStartU, HTailOpen, big_close, big_le_one are the old text.
-/

open R5T4bClose

namespace W2Close2

/-! ### 6.0 the root frame of the windows and that of R5WayTwo agree -/

theorem rough_eq : R5WayTwo.rough = rough := rfl
theorem H_eq : R5WayTwo.H = H := rfl
theorem w2rho_eq : R5WayTwo.w2rho = w2rho := rfl
theorem w2D_eq : R5WayTwo.w2D = w2D := rfl

/-! ### 6.1 agreement of the step functions of Budget20c with those of the proved files -/

theorem midProj_eq : R1W.midProj R1W.midNodes = Budget20c.midProj := by decide +kernel
theorem midProjA_eq : R1W.midProj R1W.midNodesA = Budget20c.midAProj := by decide +kernel
theorem vFirst_eq : R1W.vFirst = Budget20c.vFirst := rfl
theorem vLast_eq : R1W.vLast = Budget20c.vLast := rfl
theorem vLastA_eq : R1W.vLastA = Budget20c.vLastA := rfl
theorem nodes20d_eq : R1W.nodes20d = Budget20c.nodes20d := rfl
theorem w2StepAux_eq : @w2StepAux = @Budget20c.w2StepAux := by
  funext l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    funext a C al x
    simp only [w2StepAux, Budget20c.w2StepAux, ih]

theorem w2Step_eq : @w2Step = @Budget20c.w2Step := by
  funext nodes C al; unfold w2Step Budget20c.w2Step; rw [w2StepAux_eq]

theorem fMid_eq : fMid = Budget20c.fMid := by
  funext x
  simp only [fMid, Budget20c.fMid, midProj_eq, vFirst_eq, vLast_eq, w2StepAux_eq]

theorem fAll_eq : fAll = Budget20c.fAll := by
  funext x
  simp only [fAll, Budget20c.fAll, fMid_eq, nodes20d_eq, vFirst_eq, w2Step_eq]

theorem fAbel_eq : fAbel = Budget20c.fAbel := by
  funext x
  simp only [fAbel, Budget20c.fAbel, midProjA_eq, vLastA_eq, w2StepAux_eq]

theorem w20X_eq : w20X = Budget20c.w20X := rfl
theorem w20low3X_eq : w20low3X = Budget20c.w20low3X := rfl

/-! ### 6.2 the premises, each literally the statement of a proved theorem (with `w2D` of the frame) -/

/-- `w20_mid_hD_d0` (parts/w20mid/W20MidHD.lean). -/
def PMid : Prop :=
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ 3 → w2D (r * t) t ≤ fAll r) ∧
  (∀ r : ℝ, 1 ≤ r → r ≤ 3 →
      w2D (r * 20) 20 ≤ fAll r - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20abel_hD` and `w20abel_hD0` (parts/abeltheta/W20AbelHD.lean). -/
def PAbel : Prop :=
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 2 ≤ r → r ≤ 3 → w2D (r * t) t ≤ fAbel r) ∧
  (∀ r : ℝ, 2 ≤ r → r ≤ 3 →
    w2D (r * 20) 20 ≤ fAbel r - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `abel3all_hD` and `abel3all_hD0` (parts/abel3all/W20Abel3AllG.lean). -/
def PAbel3 : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 3 ≤ r → r ≤ 4 →
    w2D (r * t) t ≤ 1019 / 10000) ∧
  (∀ r : ℝ, 3 ≤ r → r ≤ 4 →
    w2D (r * 20) 20 ≤ 1019 / 10000 - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20l4_hD` and `w20l4_hD0` (parts/abel4/W20Abel4HD.lean). -/
def PAbel4 : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 →
    w2D (r * t) t ≤ 104 / 1000) ∧
  (∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 →
    w2D (r * 20) 20 ≤ 104 / 1000 - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20low_hD2` (parts/w20low/W20LowHD2.lean; there `{t r : ℝ}` are implicit binders). -/
def PLow : Prop :=
  ∀ t r : ℝ, 20 ≤ t → 1 ≤ r → r ≤ 21 / 5 → -w20X r ≤ w2D (r * t + Real.log 4) t

/-- `w20low3_hD2` (parts/w20low3/W20Low3HD2.lean; implicit binders there). -/
def PLow3 : Prop :=
  ∀ t r : ℝ, 20 ≤ t → 3 ≤ r → r ≤ 21 / 5 → -w20low3X r ≤ w2D (r * t + Real.log 4) t

/-- `LibBridge.hbr` (parts/w20mid/W20MidHD.lean, also in the other window files). -/
def PHbr : Prop :=
  ∀ t : ℝ, (20 : ℝ) ≤ t → (77616 / 100000 : ℝ) / t ≤ Real.log 4 * w2rho t

/-- `StartSharp.start_sharp_U` (parts/startsharp/StartSharp.lean; its `w2Free` has the text of the one above). -/
def PStartU : Prop :=
  ∀ (n P : ℕ) (A : Finset ℕ), 1 ∉ A →
    (∀ p : ℕ, p.Prime → p ∣ P → p ≤ 7) → 2 ^ 96 ≤ n →
    ((134 : ℝ) / 100) / Real.log n ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m

/-- THE ONE OPEN PREMISE (not a proved theorem): the sieve for `r > 21/5 = 4.2` at some level `ft`:
an antitone, nonnegative, integrable function on `(4.2, ∞)`, at most `.104` (the level of the last proved window
at `r = 4.2`), with `∫_{(4.2,∞)} ft ≤ .0598`, such that
 (up) `D(r t, t) ≤ ft r` for all `t > 20`, `r > 4.2`; at `t = 20` with the margin `3/100 e^{-20 (r-1)}`;
 (low) `D(r t + log 4, t) ≥ -3.64 ft r` for `t ≥ 20`, `r > 4.2` (the lower window).
(`D = w2D`: `H_t(z)/(log 4 ρ_t) - 1`.)  Numbers: the ledger of Budget20c: body `∫_[1,4.2] f ≤ .6019`, so `I ≤ .6617`
needs tail integral `≤ .0598` (break-even `.0672` for `I` below `L(20) = .66912`; `.0381` is what `start_sharp_hstart`
of StartSharp, i.e. `PStartU` with `C0 = 3.64`, allows).  t46 (parts/sieveL3table) measured `I_tail = .0292`, `f(4.2) ≈ .060`
for rows 20..40 of the table only; the sieve for all `t > 20` and the closure is OPEN (notes t46, t52). -/
def HTailOpen : Prop :=
  ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
    (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
    (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft

theorem pmid : PMid → Budget20c.HMid w2D := by
  intro h; unfold PMid at h; rw [fAll_eq] at h; exact h
theorem pabel : PAbel → Budget20c.HAbel w2D := by
  intro h; unfold PAbel at h; rw [fAbel_eq] at h; exact h
theorem pabel3 : PAbel3 → Budget20c.HAbel3 w2D := fun h => h
theorem pabel4 : PAbel4 → Budget20c.HAbel4 w2D := fun h => h
theorem plow : PLow → Budget20c.HLow w2D := by
  intro h; unfold PLow at h; rw [w20X_eq] at h; exact h
theorem plow3 : PLow3 → Budget20c.HLow3 w2D := by
  intro h; unfold PLow3 at h; rw [w20low3X_eq] at h; exact h


/-! ### 6.3 the closing step for n >= 2^96 -/

theorem hnum_aux (δ N : ℝ) (hN : N = (2 : ℝ) ^ 96) (hδ : 1 / 10 ^ 6 < δ) :
    (3640 : ℝ) * Real.log N < δ * (134 / 100) * N := by
  have hlogN : Real.log N = 96 * Real.log 2 := by rw [hN, Real.log_pow]; norm_num
  have hbig : (10 : ℝ) ^ 28 ≤ N := by rw [hN]; norm_num
  have hl := Real.log_two_lt_d9
  have hp : (0 : ℝ) < N := by linarith [(by positivity : (0:ℝ) < 10 ^ 28)]
  have h1 : (1 / 10 ^ 6 : ℝ) * N < δ * N := mul_lt_mul_of_pos_right hδ hp
  rw [hlogN]
  nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem one_mem_le (n : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1 : 1 ∈ A) : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have hsub : A ⊆ {1} := by
    intro b hb
    by_contra hne
    have hne' : b ≠ 1 := by simpa using hne
    have := hA2 1 h1 b hb (Ne.symm hne')
    rw [Nat.lcm_one_left] at this
    exact absurd (hA1 b hb).2 (not_le.2 this)
  calc ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℚ) / a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = 1 := by simp

theorem hN_facts (N : ℝ) (hN : N = (2 : ℝ) ^ 96) : (8 : ℝ) < N ∧ (3 : ℝ) ≤ N := by
  have : (10 : ℝ) ^ 28 ≤ N := by rw [hN]; norm_num
  constructor <;> nlinarith [this]

theorem log8_div (N : ℝ) (hN : N = (2 : ℝ) ^ 96) : Real.log 8 / Real.log N = 1 / 32 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h96 : Real.log N = 96 * Real.log 2 := by rw [hN, Real.log_pow]; norm_num
  rw [h8, h96]
  field_simp
  norm_num

theorem hstart_aux (n : ℕ) (N U : ℝ) (hN : N = (2 : ℝ) ^ 96) (hnN : N ≤ n)
    (hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U) :
    1 + (91 / 25 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77616 / 100000) * (1 - 6617 / 10000)) := by
  obtain ⟨h8, _⟩ := hN_facts N hN
  refine w2_hstart n N U (134 / 100) _ _ _ h8 hnN hUlow (by norm_num) (by norm_num) (by norm_num) ?_
  rw [log8_div N hN]
  norm_num

theorem hdelta_aux (eps : ℚ) (heR : (eps : ℝ) ≤ 2825 / 10 ^ 7) :
    (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000)) := by
  have : 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000)) ≤
      20 * (2825 / 10 ^ 7) / ((77616 / 100000) * (1 - 6617 / 10000)) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  push_cast
  norm_num at this ⊢
  linarith

theorem hKU_aux (n : ℕ) (eps : ℚ) (N U : ℝ) (hN : N = (2 : ℝ) ^ 96) (hnN : N ≤ n)
    (hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U)
    (hδ : (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000))) :
    ((3640 : ℚ) : ℝ) / n < (((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000))) * U := by
  obtain ⟨_, h3⟩ := hN_facts N hN
  refine w2_hKU n (22 / 1000) eps 3640 N U (134 / 100) 20 (77616 / 100000) (6617 / 10000) h3 hnN
    (by norm_num) (by linarith) hUlow ?_
  have h := hnum_aux _ _ hN hδ
  rw [show ((3640 : ℚ) : ℝ) = 3640 by norm_num]
  exact h

theorem big_close
    (hS : SumsTailStmt) (hL : LogSumStmt) (hSmall : SmallStmt)
    (hcov : ∀ d : ℕ, d ∣ 420 → d ≠ 1 → ∀ t : ℕ, 6 ≤ t → 1 ≤ rcF 6 420 W4b d t)
    (hM : PMid) (hA : PAbel) (h3 : PAbel3) (h4 : PAbel4) (hL1 : PLow) (hL3 : PLow3)
    (hbr : PHbr) (hSU : PStartU) (hT : HTailOpen)
    (n : ℕ) (hn : 2 ^ 96 ≤ n) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1A : 1 ∉ A) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  obtain ⟨ft, hfA, hf0, hfB, hint, hIt, hTail⟩ := hT
  obtain ⟨hfa, hfn, hf1, hI, hD, hD0, hD2⟩ := Budget20c.join_all w2D ft (pmid hM) (pabel hA)
    (pabel3 h3) (pabel4 h4) (plow hL1) (plow3 hL3) hTail hfA hf0 hfB hint (598 / 10000) hIt
  have hn7 : 10 ^ 7 ≤ n := le_trans (by norm_num) hn
  obtain ⟨eps, he1, he2, hF2, h3e⟩ := F1_eps_all hS hL hSmall n hn7
  have hnpos : (0 : ℚ) < n := by
    have : 0 < n := lt_of_lt_of_le (by norm_num) hn7
    exact_mod_cast this
  have hnR : (2 : ℝ) ^ 96 ≤ n := by exact_mod_cast hn
  have heR : (eps : ℝ) ≤ 2825 / 10 ^ 7 := by
    have := (Rat.cast_le (K := ℝ)).2 he2
    simpa using this
  have heL : (2824 / 10 ^ 7 : ℝ) ≤ eps := by
    have := (Rat.cast_le (K := ℝ)).2 he1
    simpa using this
  have he0 : (0 : ℚ) ≤ eps := le_trans (by norm_num) he1
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = ∑ m ∈ w2Free n 420 A, (1 : ℝ) / m := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (2 : ℝ) ^ 96 := ⟨_, rfl⟩
  have hnN : N ≤ n := by rw [hN]; exact hnR
  have hUlow : ((134 : ℝ) / 100) / Real.log n ≤ U := by
    rw [hUdef]; exact hSU n 420 A h1A t4b_P7 hn
  have hstart : 1 + (91 / 25 : ℝ) ≤ Real.log ((n : ℝ) / 8) * U / ((77616 / 100000) * (1 - 6617 / 10000)) :=
    hstart_aux n N U hN hnN hUlow
  have hδ : (1 / 10 ^ 6 : ℝ) < ((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000)) :=
    hdelta_aux eps heR
  have hKU : ((3640 : ℚ) : ℝ) / n < (((22 / 1000 : ℚ) : ℝ) - 20 * (eps : ℝ) / ((77616 / 100000) * (1 - 6617 / 10000))) * U :=
    hKU_aux n eps N U hN hnN hUlow hδ
  have hKk : ((3640 : ℚ) : ℝ) ≤ (3 / 100) * (eps : ℝ) * Real.exp 20 := by
    push_cast; exact Budget20c.hKk_num _ heL
  have hE := Budget20c.exp20_ge
  refine w2_close 6 420 n (by norm_num) W4b W4b_nonneg (22 / 1000) eps 3640 he0 A hA1 hA2 h1A ?_ (t4b_h2 n)
    ?_ ?_ (by norm_num) (by norm_num) 20 ?_ (by linarith) (77616 / 100000) (6617 / 10000) (91 / 25) (3 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Budget20c.fJ ft) hfa hfn hf1
    (fun N r hr hr0 => (hI N r hr hr0).trans (by norm_num)) hD hD0 hD2 hbr U hUdef hstart hKk hKU
  · intro a ha
    obtain ⟨ha1, han⟩ := hA1 a ha
    have hge : 6 ≤ 6 * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left 6 han
    by_cases hg : Nat.gcd a 420 = 1
    · rw [hg]
      by_cases ht : 40268000 ≤ 6 * n / a
      · exact F1_ge_one hS hL _ ht
      · exact hSmall _ hge (by omega)
    · exact hcov _ (Nat.gcd_dvd_right _ _) hg _ hge
  · intro a hcop han
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; norm_num [Nat.Coprime] at hcop
      · exact h
    exact h3e a ha1 han
  · have : (1872 : ℚ) / n ≤ 3640 / n := div_le_div_of_nonneg_right (by norm_num) hnpos.le
    linarith
  · intro p hp hd
    have h7 : (p : ℝ) ≤ 7 := by exact_mod_cast t4b_P7 p hp hd
    linarith

theorem big_le_one
    (hS : SumsTailStmt) (hL : LogSumStmt) (hSmall : SmallStmt)
    (hcov : ∀ d : ℕ, d ∣ 420 → d ≠ 1 → ∀ t : ℕ, 6 ≤ t → 1 ≤ rcF 6 420 W4b d t)
    (hM : PMid) (hA : PAbel) (h3 : PAbel3) (h4 : PAbel4) (hL1 : PLow) (hL3 : PLow3)
    (hbr : PHbr) (hSU : PStartU) (hT : HTailOpen)
    (n : ℕ) (hn : 2 ^ 96 ≤ n) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) : ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  by_cases h1 : 1 ∈ A
  · exact one_mem_le n A hA1 hA2 h1
  · have := big_close hS hL hSmall hcov hM hA h3 h4 hL1 hL3 hbr hSU hT n hn A hA1 hA2 h1
    have h' : ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by push_cast; exact this
    exact (Rat.cast_lt.1 h').le

end W2Close2
