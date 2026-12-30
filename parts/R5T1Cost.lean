module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import parts.R5T1Frame

@[expose] public section


namespace R5T1Cost
/-!
# R5T1Cost
# Row 1, COST part: `F_1(6n) ≤ 998/1000` for `50001 ≤ n ≤ 90000`, no hypotheses
-/











/-! ## Glue: the table as a `ℚ`-valued weight, the scan hypotheses, the conclusions -/





/-! ## The concrete table, packed

`BIG` holds the rows `W g 0 .. W g 63` (20-bit digits, 1280 bits per row, row `r + 1` for the `r`-th divisor);
`IDX` maps `g` to its row (5 bits at position `5 g`; 0 = the empty row 0).  Generated from `tableRanges`;
`Wp_eq` checks `Wp g s = W g s` for all 24 divisors.  Only `Nat.shiftRight`/`Nat.land` are used, which the
kernel evaluates with GMP. -/



























/-! ## STEP 4 (this file): strides of 6 in `t`, upper-bound scan

For `h ≥ 6` at most one multiple of `h` lies in `(t, t+6]`, so `F(t+6) - F(t)` is a sum over the step
ends `h ∈ [6, 60]` with `(t+6) % h < 6`, with the jump of the multiple `m h`, `m = (t+6) / h`. -/

def Psi (W : ℕ → ℕ → ℕ) (d h m : ℕ) : ℚ :=
  ((W (Nat.gcd (m * d) 420) h : ℚ) - (W (Nat.gcd (m * d) 420) (h - 1) : ℚ)) / (100000 * (m : ℚ))

theorem Phi_eq_Psi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hdv : h ∣ N) (hN : 0 < N) :
    Phi W d N (N / h) = Psi W d h (N / h) := by
  have hdd : N / (N / h) = h := Nat.div_div_self hdv (by omega)
  unfold Phi Psi
  rw [hdd]

theorem ite_Phi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hN : 0 < N) :
    (if h ∣ N then Phi W d N (N / h) else 0) = (if h ∣ N then Psi W d h (N / h) else 0) := by
  by_cases hdv : h ∣ N
  · rw [if_pos hdv, if_pos hdv, Phi_eq_Psi W d N h hdv hN]
  · rw [if_neg hdv, if_neg hdv]

theorem sum6 (f : ℕ → ℚ) (h t : ℕ) (hh : 6 ≤ h) :
    (if h ∣ t + 1 then f ((t + 1) / h) else 0) + (if h ∣ t + 2 then f ((t + 2) / h) else 0) +
    (if h ∣ t + 3 then f ((t + 3) / h) else 0) + (if h ∣ t + 4 then f ((t + 4) / h) else 0) +
    (if h ∣ t + 5 then f ((t + 5) / h) else 0) + (if h ∣ t + 6 then f ((t + 6) / h) else 0) =
    if (t + 6) % h < 6 then f ((t + 6) / h) else 0 := by
  have hpos : 0 < h := by omega
  have hdm := Nat.div_add_mod (t + 6) h
  have hlt := Nat.mod_lt (t + 6) hpos
  generalize hq : (t + 6) / h = q at *
  generalize hr : (t + 6) % h = r at *
  have key : ∀ k, 1 ≤ k → k ≤ 6 → (h ∣ t + k ↔ r + k = 6) := by
    intro k hk1 hk2
    constructor
    · rintro ⟨c, hc⟩
      rcases lt_trichotomy c q with hcq | hcq | hcq
      · have : h * (c + 1) ≤ h * q := Nat.mul_le_mul_left h hcq
        rw [Nat.mul_add] at this
        omega
      · subst hcq; omega
      · have : h * (c - 1 + 1) ≤ h * c := Nat.mul_le_mul_left h (by omega)
        have h2 : h * (q + 1) ≤ h * c := Nat.mul_le_mul_left h (by omega)
        rw [Nat.mul_add] at h2
        omega
    · intro hrk
      exact ⟨q, by omega⟩
  have hq' : ∀ k, 1 ≤ k → k ≤ 6 → r + k = 6 → (t + k) / h = q := by
    intro k hk1 hk2 hrk
    have : t + k = h * q := by omega
    rw [this, Nat.mul_div_cancel_left _ hpos]
  have c1 := key 1 (by omega) (by omega)
  have c2 := key 2 (by omega) (by omega)
  have c3 := key 3 (by omega) (by omega)
  have c4 := key 4 (by omega) (by omega)
  have c5 := key 5 (by omega) (by omega)
  have c6 := key 6 (by omega) (by omega)
  by_cases hr6 : r < 6
  · have e1 := hq' 1 (by omega) (by omega)
    have e2 := hq' 2 (by omega) (by omega)
    have e3 := hq' 3 (by omega) (by omega)
    have e4 := hq' 4 (by omega) (by omega)
    have e5 := hq' 5 (by omega) (by omega)
    have e6 := hq' 6 (by omega) (by omega)
    rw [if_pos hr6]
    interval_cases r
    · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega), if_neg (by rw [c3]; omega),
        if_neg (by rw [c4]; omega), if_neg (by rw [c5]; omega), if_pos (c6.2 (by omega))]
      simp
    · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega), if_neg (by rw [c3]; omega),
        if_neg (by rw [c4]; omega), if_pos (c5.2 (by omega)), if_neg (by rw [c6]; omega), e5 rfl]
      simp
    · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega), if_neg (by rw [c3]; omega),
        if_pos (c4.2 (by omega)), if_neg (by rw [c5]; omega), if_neg (by rw [c6]; omega), e4 rfl]
      simp
    · rw [if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega), if_pos (c3.2 (by omega)),
        if_neg (by rw [c4]; omega), if_neg (by rw [c5]; omega), if_neg (by rw [c6]; omega), e3 rfl]
      simp
    · rw [if_neg (by rw [c1]; omega), if_pos (c2.2 (by omega)), if_neg (by rw [c3]; omega),
        if_neg (by rw [c4]; omega), if_neg (by rw [c5]; omega), if_neg (by rw [c6]; omega), e2 rfl]
      simp
    · rw [if_pos (c1.2 (by omega)), if_neg (by rw [c2]; omega), if_neg (by rw [c3]; omega),
        if_neg (by rw [c4]; omega), if_neg (by rw [c5]; omega), if_neg (by rw [c6]; omega), e1 rfl]
      simp
  · rw [if_neg hr6, if_neg (by rw [c1]; omega), if_neg (by rw [c2]; omega), if_neg (by rw [c3]; omega),
      if_neg (by rw [c4]; omega), if_neg (by rw [c5]; omega), if_neg (by rw [c6]; omega)]
    simp

theorem Fn_stride (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 60 ≤ s → W g s = 0) (d t : ℕ) :
    Fn W d (t + 6) = Fn W d t + ∑ i ∈ Finset.range 55,
      (if (t + 6) % (6 + i) < 6 then Psi W d (6 + i) ((t + 6) / (6 + i)) else 0) := by
  have e1 : Fn W d (t + 1) = Fn W d t + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 1) then Phi W d (t + 1) ((t + 1) / (6 + i)) else 0) := Fn_succ W hlo hhi d t
  have e2 : Fn W d (t + 2) = Fn W d (t + 1) + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 2) then Phi W d (t + 2) ((t + 2) / (6 + i)) else 0) := Fn_succ W hlo hhi d (t + 1)
  have e3 : Fn W d (t + 3) = Fn W d (t + 2) + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 3) then Phi W d (t + 3) ((t + 3) / (6 + i)) else 0) := Fn_succ W hlo hhi d (t + 2)
  have e4 : Fn W d (t + 4) = Fn W d (t + 3) + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 4) then Phi W d (t + 4) ((t + 4) / (6 + i)) else 0) := Fn_succ W hlo hhi d (t + 3)
  have e5 : Fn W d (t + 5) = Fn W d (t + 4) + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 5) then Phi W d (t + 5) ((t + 5) / (6 + i)) else 0) := Fn_succ W hlo hhi d (t + 4)
  have e6 : Fn W d (t + 6) = Fn W d (t + 5) + ∑ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 6) then Phi W d (t + 6) ((t + 6) / (6 + i)) else 0) := Fn_succ W hlo hhi d (t + 5)
  rw [e6, e5, e4, e3, e2, e1]
  have hsum : ∀ i ∈ Finset.range 55,
      (if (6 + i) ∣ (t + 1) then Phi W d (t + 1) ((t + 1) / (6 + i)) else 0) +
      (if (6 + i) ∣ (t + 2) then Phi W d (t + 2) ((t + 2) / (6 + i)) else 0) +
      (if (6 + i) ∣ (t + 3) then Phi W d (t + 3) ((t + 3) / (6 + i)) else 0) +
      (if (6 + i) ∣ (t + 4) then Phi W d (t + 4) ((t + 4) / (6 + i)) else 0) +
      (if (6 + i) ∣ (t + 5) then Phi W d (t + 5) ((t + 5) / (6 + i)) else 0) +
      (if (6 + i) ∣ (t + 6) then Phi W d (t + 6) ((t + 6) / (6 + i)) else 0) =
      (if (t + 6) % (6 + i) < 6 then Psi W d (6 + i) ((t + 6) / (6 + i)) else 0) := by
    intro i _
    rw [ite_Phi W d (t + 1) _ (by omega), ite_Phi W d (t + 2) _ (by omega),
      ite_Phi W d (t + 3) _ (by omega), ite_Phi W d (t + 4) _ (by omega),
      ite_Phi W d (t + 5) _ (by omega), ite_Phi W d (t + 6) _ (by omega)]
    exact sum6 (fun q => Psi W d (6 + i) q) (6 + i) t (by omega)
  rw [← Finset.sum_congr rfl hsum]
  simp only [Finset.sum_add_distrib]
  ring

/-- upper bound of a jump, in units of `10^-17`: positive part rounded up. -/
def posU (W : ℕ → ℕ → ℕ) (d N i : ℕ) : ℕ :=
  if N % (6 + i) < 6 then
    (W (Nat.gcd ((N / (6 + i)) * d) 420) (6 + i) * 1000000000000 + (N / (6 + i) - 1)) / (N / (6 + i))
  else 0

/-- negative part rounded down. -/
def negD (W : ℕ → ℕ → ℕ) (d N i : ℕ) : ℕ :=
  if N % (6 + i) < 6 then
    W (Nat.gcd ((N / (6 + i)) * d) 420) (5 + i) * 1000000000000 / (N / (6 + i))
  else 0

noncomputable def stepU (W : ℕ → ℕ → ℕ) (d N V : ℕ) : ℕ :=
  V + sumR (posU W d N) 55 - sumR (negD W d N) 55

theorem term_up (W : ℕ → ℕ → ℕ) (d N i : ℕ) (hN : 60 ≤ N) (hi : i < 55) :
    100000000000000000 * (if N % (6 + i) < 6 then Psi W d (6 + i) (N / (6 + i)) else 0) ≤
      (posU W d N i : ℚ) - (negD W d N i : ℚ) := by
  by_cases hc : N % (6 + i) < 6
  · rw [if_pos hc]
    unfold posU negD
    rw [if_pos hc, if_pos hc]
    have hm : 0 < N / (6 + i) := Nat.div_pos (by omega) (by omega)
    unfold Psi
    have hh : 6 + i - 1 = 5 + i := by omega
    rw [hh]
    set g := Nat.gcd ((N / (6 + i)) * d) 420
    set m := N / (6 + i)
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have p1 := ceil_ge (W g (6 + i) * 1000000000000) m hm
    push_cast at p1
    have p2 : ((W g (5 + i) * 1000000000000 / m : ℕ) : ℚ) ≤ (W g (5 + i) : ℚ) * 1000000000000 / m := by
      have := floor_le (W g (5 + i) * 1000000000000) m hm
      push_cast at this
      exact this
    have e : (100000000000000000 : ℚ) * (((W g (6 + i) : ℚ) - (W g (5 + i) : ℚ)) / (100000 * (m : ℚ))) =
        (W g (6 + i) : ℚ) * 1000000000000 / m - (W g (5 + i) : ℚ) * 1000000000000 / m := by
      field_simp
      ring
    rw [e]
    linarith
  · rw [if_neg hc]
    unfold posU negD
    rw [if_neg hc, if_neg hc]
    simp

theorem stepU_sound (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 60 ≤ s → W g s = 0) (d M V : ℕ) (hM : 54 ≤ M)
    (hV : 100000000000000000 * Fn W d M ≤ (V : ℚ)) :
    100000000000000000 * Fn W d (M + 6) ≤ (stepU W d (M + 6) V : ℚ) := by
  have key : (100000000000000000 : ℚ) * Fn W d (M + 6) = 100000000000000000 * Fn W d M +
      ∑ i ∈ Finset.range 55, 100000000000000000 * (if (M + 6) % (6 + i) < 6 then
        Psi W d (6 + i) ((M + 6) / (6 + i)) else 0) := by
    rw [Fn_stride W hlo hhi d M, ← Finset.mul_sum]; ring
  have hsum : ∑ i ∈ Finset.range 55, 100000000000000000 * (if (M + 6) % (6 + i) < 6 then
        Psi W d (6 + i) ((M + 6) / (6 + i)) else 0) ≤
      (sumR (posU W d (M + 6)) 55 : ℚ) - (sumR (negD W d (M + 6)) 55 : ℚ) := by
    rw [sumR_cast, sumR_cast, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i hi => term_up W d (M + 6) i (by omega) (Finset.mem_range.1 hi))
  have hnn := Fn_nonneg W d (M + 6)
  unfold stepU
  by_cases hle : sumR (negD W d (M + 6)) 55 ≤ V + sumR (posU W d (M + 6)) 55
  · rw [Nat.cast_sub hle, Nat.cast_add]
    linarith
  · exfalso
    have h2 : (V : ℚ) + (sumR (posU W d (M + 6)) 55 : ℚ) < (sumR (negD W d (M + 6)) 55 : ℚ) := by
      exact_mod_cast (by omega : V + sumR (posU W d (M + 6)) 55 < sumR (negD W d (M + 6)) 55)
    linarith

noncomputable def scanS (W : ℕ → ℕ → ℕ) (B d : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, V => some V
  | k + 1, N, V =>
    let V' := stepU W d (N + 6) V
    if V' ≤ B then scanS W B d k (N + 6) V' else none

theorem scanS_sound (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 60 ≤ s → W g s = 0) (B d : ℕ) :
    ∀ k N V V', scanS W B d k N V = some V' → 54 ≤ N → 100000000000000000 * Fn W d N ≤ (V : ℚ) →
      100000000000000000 * Fn W d (N + 6 * k) ≤ (V' : ℚ) ∧
      ∀ i, 1 ≤ i → i ≤ k → 100000000000000000 * Fn W d (N + 6 * i) ≤ (B : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro N V V' h hN hV
    simp only [scanS] at h
    cases h
    exact ⟨by simpa using hV, fun i h1 h2 => by omega⟩
  | succ k ih =>
    intro N V V' h hN hV
    simp only [scanS] at h
    split at h
    · rename_i hle
      have hs := stepU_sound W hlo hhi d N V hN hV
      obtain ⟨h1, h2⟩ := ih (N + 6) _ V' h (by omega) hs
      refine ⟨by rw [show N + 6 * (k + 1) = N + 6 + 6 * k by omega]; exact h1, ?_⟩
      intro i hi1 hi2
      by_cases hi : i = 1
      · subst hi
        exact le_trans hs (by exact_mod_cast hle)
      · have := h2 (i - 1) (by omega) (by omega)
        rwa [show N + 6 + 6 * (i - 1) = N + 6 * i by omega] at this
    · cases h

/-- start value: `10^17 * F(t)` rounded up, as a sum of `t / 6` terms. -/
noncomputable def startV (t : ℕ) : ℕ :=
  sumR (fun j => (Wp (Nat.gcd ((j + 1) * 1) 420) (t / (j + 1)) * 1000000000000 + (j + 1 - 1)) / (j + 1)) (t / 6)

theorem startV_sound (t : ℕ) : 100000000000000000 * Fn Wp 1 t ≤ (startV t : ℚ) := by
  unfold startV Fn
  rw [sumR_cast, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < j + 1 := by omega
  have p := ceil_ge (Wp (Nat.gcd ((j + 1) * 1) 420) (t / (j + 1)) * 1000000000000) (j + 1) hm
  push_cast at p ⊢
  have e : (100000000000000000 : ℚ) * ((Wp (Nat.gcd ((j + 1) * 1) 420) (t / (j + 1)) : ℚ) /
      (100000 * ((j : ℚ) + 1))) = (Wp (Nat.gcd ((j + 1) * 1) 420) (t / (j + 1)) : ℚ) * 1000000000000 / ((j : ℚ) + 1) := by
    field_simp
    ring
  rw [e]
  exact p

theorem start_val : startV 300006 = 99695337654947255 := by decide +kernel

theorem blk_0 : scanS Wp 99800000000000000 1 2000 300006 99695337654947255 = some 99708100480936083 := by decide +kernel
theorem blk_1 : scanS Wp 99800000000000000 1 2000 312006 99708100480936083 = some 99699981532620259 := by decide +kernel
theorem blk_2 : scanS Wp 99800000000000000 1 2000 324006 99699981532620259 = some 99695420473309803 := by decide +kernel
theorem blk_3 : scanS Wp 99800000000000000 1 2000 336006 99695420473309803 = some 99690395302968299 := by decide +kernel
theorem blk_4 : scanS Wp 99800000000000000 1 2000 348006 99690395302968299 = some 99696188812196884 := by decide +kernel
theorem blk_5 : scanS Wp 99800000000000000 1 2000 360006 99696188812196884 = some 99692219162629200 := by decide +kernel
theorem blk_6 : scanS Wp 99800000000000000 1 2000 372006 99692219162629200 = some 99698501134324228 := by decide +kernel
theorem blk_7 : scanS Wp 99800000000000000 1 2000 384006 99698501134324228 = some 99692027479774642 := by decide +kernel
theorem blk_8 : scanS Wp 99800000000000000 1 2000 396006 99692027479774642 = some 99697451766108145 := by decide +kernel
theorem blk_9 : scanS Wp 99800000000000000 1 2000 408006 99697451766108145 = some 99695599788303194 := by decide +kernel
theorem blk_10 : scanS Wp 99800000000000000 1 2000 420006 99695599788303194 = some 99698486757851441 := by decide +kernel
theorem blk_11 : scanS Wp 99800000000000000 1 2000 432006 99698486757851441 = some 99692116354658862 := by decide +kernel
theorem blk_12 : scanS Wp 99800000000000000 1 2000 444006 99692116354658862 = some 99701550281559811 := by decide +kernel
theorem blk_13 : scanS Wp 99800000000000000 1 2000 456006 99701550281559811 = some 99696648128985421 := by decide +kernel
theorem blk_14 : scanS Wp 99800000000000000 1 2000 468006 99696648128985421 = some 99695696717909199 := by decide +kernel
theorem blk_15 : scanS Wp 99800000000000000 1 2000 480006 99695696717909199 = some 99696366868454391 := by decide +kernel
theorem blk_16 : scanS Wp 99800000000000000 1 2000 492006 99696366868454391 = some 99692984964886867 := by decide +kernel
theorem blk_17 : scanS Wp 99800000000000000 1 2000 504006 99692984964886867 = some 99693843398093918 := by decide +kernel
theorem blk_18 : scanS Wp 99800000000000000 1 2000 516006 99693843398093918 = some 99696788828892754 := by decide +kernel
theorem blk_19 : scanS Wp 99800000000000000 1 1999 528006 99696788828892754 = some 99691281899298893 := by decide +kernel

/-- THE COST BOUND: `F_1(6n) ≤ 998/1000` for `50001 ≤ n ≤ 90000`, no hypotheses. -/
theorem row1_cost : ∀ n, 50001 ≤ n → n ≤ 90000 → rcF 6 420 Wq 1 (6 * n) ≤ 998 / 1000 := by
  have hs0 : 100000000000000000 * Fn Wp 1 300006 ≤ ((startV 300006 : ℕ) : ℚ) := startV_sound 300006
  rw [start_val] at hs0
  have hB : ((99800000000000000 : ℕ) : ℚ) = 100000000000000000 * (998 / 1000) := by norm_num
  have hV0 : ((99695337654947255 : ℕ) : ℚ) ≤ ((99800000000000000 : ℕ) : ℚ) := by norm_num
  obtain ⟨v0, c0⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 300006 99695337654947255 99708100480936083 blk_0 (by omega) hs0
  obtain ⟨v1, c1⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 312006 99708100480936083 99699981532620259 blk_1 (by omega) v0
  obtain ⟨v2, c2⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 324006 99699981532620259 99695420473309803 blk_2 (by omega) v1
  obtain ⟨v3, c3⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 336006 99695420473309803 99690395302968299 blk_3 (by omega) v2
  obtain ⟨v4, c4⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 348006 99690395302968299 99696188812196884 blk_4 (by omega) v3
  obtain ⟨v5, c5⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 360006 99696188812196884 99692219162629200 blk_5 (by omega) v4
  obtain ⟨v6, c6⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 372006 99692219162629200 99698501134324228 blk_6 (by omega) v5
  obtain ⟨v7, c7⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 384006 99698501134324228 99692027479774642 blk_7 (by omega) v6
  obtain ⟨v8, c8⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 396006 99692027479774642 99697451766108145 blk_8 (by omega) v7
  obtain ⟨v9, c9⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 408006 99697451766108145 99695599788303194 blk_9 (by omega) v8
  obtain ⟨v10, c10⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 420006 99695599788303194 99698486757851441 blk_10 (by omega) v9
  obtain ⟨v11, c11⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 432006 99698486757851441 99692116354658862 blk_11 (by omega) v10
  obtain ⟨v12, c12⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 444006 99692116354658862 99701550281559811 blk_12 (by omega) v11
  obtain ⟨v13, c13⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 456006 99701550281559811 99696648128985421 blk_13 (by omega) v12
  obtain ⟨v14, c14⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 468006 99696648128985421 99695696717909199 blk_14 (by omega) v13
  obtain ⟨v15, c15⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 480006 99695696717909199 99696366868454391 blk_15 (by omega) v14
  obtain ⟨v16, c16⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 492006 99696366868454391 99692984964886867 blk_16 (by omega) v15
  obtain ⟨v17, c17⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 504006 99692984964886867 99693843398093918 blk_17 (by omega) v16
  obtain ⟨v18, c18⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 2000 516006 99693843398093918 99696788828892754 blk_18 (by omega) v17
  obtain ⟨v19, c19⟩ := scanS_sound Wp Wp_lo' Wp_hi' 99800000000000000 1 1999 528006 99696788828892754 99691281899298893 blk_19 (by omega) v18
  intro n hn1 hn2
  rw [rcF_eq_Fn]
  have key : 100000000000000000 * Fn Wp 1 (6 * n) ≤ ((99800000000000000 : ℕ) : ℚ) := by
    by_cases h0 : n = 50001
    · rw [show 6 * n = 300006 by omega]; linarith
    by_cases h0 : n ≤ 52001
    · have := c0 (n - 50001) (by omega) (by omega)
      rwa [show 300006 + 6 * (n - 50001) = 6 * n by omega] at this
    by_cases h1 : n ≤ 54001
    · have := c1 (n - 52001) (by omega) (by omega)
      rwa [show 312006 + 6 * (n - 52001) = 6 * n by omega] at this
    by_cases h2 : n ≤ 56001
    · have := c2 (n - 54001) (by omega) (by omega)
      rwa [show 324006 + 6 * (n - 54001) = 6 * n by omega] at this
    by_cases h3 : n ≤ 58001
    · have := c3 (n - 56001) (by omega) (by omega)
      rwa [show 336006 + 6 * (n - 56001) = 6 * n by omega] at this
    by_cases h4 : n ≤ 60001
    · have := c4 (n - 58001) (by omega) (by omega)
      rwa [show 348006 + 6 * (n - 58001) = 6 * n by omega] at this
    by_cases h5 : n ≤ 62001
    · have := c5 (n - 60001) (by omega) (by omega)
      rwa [show 360006 + 6 * (n - 60001) = 6 * n by omega] at this
    by_cases h6 : n ≤ 64001
    · have := c6 (n - 62001) (by omega) (by omega)
      rwa [show 372006 + 6 * (n - 62001) = 6 * n by omega] at this
    by_cases h7 : n ≤ 66001
    · have := c7 (n - 64001) (by omega) (by omega)
      rwa [show 384006 + 6 * (n - 64001) = 6 * n by omega] at this
    by_cases h8 : n ≤ 68001
    · have := c8 (n - 66001) (by omega) (by omega)
      rwa [show 396006 + 6 * (n - 66001) = 6 * n by omega] at this
    by_cases h9 : n ≤ 70001
    · have := c9 (n - 68001) (by omega) (by omega)
      rwa [show 408006 + 6 * (n - 68001) = 6 * n by omega] at this
    by_cases h10 : n ≤ 72001
    · have := c10 (n - 70001) (by omega) (by omega)
      rwa [show 420006 + 6 * (n - 70001) = 6 * n by omega] at this
    by_cases h11 : n ≤ 74001
    · have := c11 (n - 72001) (by omega) (by omega)
      rwa [show 432006 + 6 * (n - 72001) = 6 * n by omega] at this
    by_cases h12 : n ≤ 76001
    · have := c12 (n - 74001) (by omega) (by omega)
      rwa [show 444006 + 6 * (n - 74001) = 6 * n by omega] at this
    by_cases h13 : n ≤ 78001
    · have := c13 (n - 76001) (by omega) (by omega)
      rwa [show 456006 + 6 * (n - 76001) = 6 * n by omega] at this
    by_cases h14 : n ≤ 80001
    · have := c14 (n - 78001) (by omega) (by omega)
      rwa [show 468006 + 6 * (n - 78001) = 6 * n by omega] at this
    by_cases h15 : n ≤ 82001
    · have := c15 (n - 80001) (by omega) (by omega)
      rwa [show 480006 + 6 * (n - 80001) = 6 * n by omega] at this
    by_cases h16 : n ≤ 84001
    · have := c16 (n - 82001) (by omega) (by omega)
      rwa [show 492006 + 6 * (n - 82001) = 6 * n by omega] at this
    by_cases h17 : n ≤ 86001
    · have := c17 (n - 84001) (by omega) (by omega)
      rwa [show 504006 + 6 * (n - 84001) = 6 * n by omega] at this
    by_cases h18 : n ≤ 88001
    · have := c18 (n - 86001) (by omega) (by omega)
      rwa [show 516006 + 6 * (n - 86001) = 6 * n by omega] at this
    by_cases h19 : n ≤ 90000
    · have := c19 (n - 88001) (by omega) (by omega)
      rwa [show 528006 + 6 * (n - 88001) = 6 * n by omega] at this
    omega
  rw [hB] at key; linarith
end R5T1Cost

/-- THE COST BOUND: `F_1(6n) ≤ 998/1000` for `50001 ≤ n ≤ 90000`, no hypotheses. -/
theorem row1_cost : ∀ n, 50001 ≤ n → n ≤ 90000 → rcF 6 420 Wq 1 (6 * n) ≤ 998 / 1000 := R5T1Cost.row1_cost

