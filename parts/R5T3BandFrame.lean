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
import parts.R5Rc
import parts.R5T3Frame

/-!
# R5T3BandFrame (task t81, package P3 part 1), module `parts.r5p3a.R5T3BandFrame`   imports R5Rc, R5T3Frame (+ Mathlib)

FRAME of the band bound of row 3 (table 3), text of parts/bandt3/Start.lean l.198-787 (= the shared text of Start, B3, B6, B9, Final) WITHOUT its copy of the data
(`rt3Table .. rt3W`, `W3`, `W3b`, `rcF`, `gcd420_mem`, `mem_divs`, `rangeVal_big`: they are `R5T3Frame` / `R5Rc`).  ALL names are in namespace `R5T3Band`:
`rt3_row_small bandv bandv_lt W3b_eq W3b_nonneg rcF_nonneg jumps dl jsum .. cc SS .. E1 swap_sum GS G_eq GS_sub sumR sumR_cast ceil_ge floor_le .. posT negT evP evN PL NL
posT_ge negT_le .. XW XW_pos XW_end Hs Hs_ok .. F17 window_gen window_sound Bw Bw_le scanL Seg Seg_trans scanL_sound blk_step termS start_sound`.
Band files: R5T3Band0 (`band0_first_file`), R5T3Band1..3 (`band1_seg_file` .. `band3_seg_file`), join R5T3BandFinal (`row3_band`, `open R5T3Band` for the text `Seg`).
Old description (parts/bandt3/Start.lean header):
FRAME of the band bound for the cost of row 3 (table 3): for 6000006 <= t <= 18000000
   rcF 6 420 W3b 1 t <= 659/100000 - 400/t,   W3b g s = if s <= 60 then 0 else W3 g s,  W3 g t = rt3W g t / 100000.
W3b g s is nonzero only for g = 1 and 780 <= s < 25200 (the band `rt3Band`).  With the jumps Hs = jumps rt3Band 0
(proved `Hs_ok`), 1e5 * rcF 6 420 W3b 1 t = sum over e in Hs of dl e * SS (t / e.1)   (`G_eq`, `F17`), SS x = sum of 1/j over
j <= x, gcd j 420 = 1.  So a window (T, T+L] changes rcF by the sum of the jumps in it: `window_gen`.
Units 1e17.  PL T T' / NL T T' = sum of the positive / negative event values (positive rounded up, negative rounded down).
scanL l T V: for each window L, check V + PL <= Bw T (Bw T = floor(1e17 * (659/100000 - 400/T))), continue with V + PL - NL.
  Seg T0 V0 T1 V1 := (1e17 * rcF T0 <= V0) -> (forall t, T0 < t <= T1 -> 1e17 * rcF t <= 1e17 * (659/100000 - 400/t))
                      /\ 1e17 * rcF T1 <= V1.
START: start_sound: 1e17 * rcF 6 420 W3b 1 6000000 <= sumR (termS 6000000) 7692 = 636331086350313 (direct sum of 7692 terms, rounded up).
This file (Frame.lean) proves everything but the blocks; each block file copies this text (imports, data, lemmas) and adds blocks.
Block files: theorem seg_i : Seg T_i V_i T_(i+1) V_(i+1) (blk_step ...), and the last theorem of a file chains them
(`seg_file : Seg ...`; Start.lean: `first_file`, the same with the start value proved).  Final.lean states row3_band from them.
SPLIT TABLE (12 blocks of 32 windows, covers t = 6000001 .. 18000000, no gap):
-- block  0: t in (6000000, 6506101]  windows 32  start V=636331086350313  end V=635170278158161  file parts/bandt3/Start.lean
-- block  1: t in (6506101, 7093284]  windows 32  start V=635170278158161  end V=636225216102427  file parts/bandt3/Start.lean
-- block  2: t in (7093284, 7702941]  windows 32  start V=636225216102427  end V=638378028595813  file parts/bandt3/Start.lean
-- block  3: t in (7702941, 8401363]  windows 32  start V=638378028595813  end V=638174168645634  file parts/bandt3/B3.lean
-- block  4: t in (8401363, 9176051]  windows 32  start V=638174168645634  end V=640694517617983  file parts/bandt3/B3.lean
-- block  5: t in (9176051, 10030624]  windows 32  start V=640694517617983  end V=637381838106449  file parts/bandt3/B3.lean
-- block  6: t in (10030624, 11012760]  windows 32  start V=637381838106449  end V=637318331592548  file parts/bandt3/B6.lean
-- block  7: t in (11012760, 12143164]  windows 32  start V=637318331592548  end V=636937258916423  file parts/bandt3/B6.lean
-- block  8: t in (12143164, 13368893]  windows 32  start V=636937258916423  end V=638378676656233  file parts/bandt3/B6.lean
-- block  9: t in (13368893, 14744057]  windows 32  start V=638378676656233  end V=637421062093432  file parts/bandt3/B9.lean
-- block 10: t in (14744057, 16306861]  windows 32  start V=637421062093432  end V=639544146439410  file parts/bandt3/B9.lean
-- block 11: t in (16306861, 18000000]  windows 32  start V=639544146439410  end V=638073768968546  file parts/bandt3/B9.lean
-/

namespace R5T3Band

theorem rt3_row_small : ∀ g ∈ rt3Divs, ∀ e ∈ rt3RowOf g, e.2.1 < 60 := by decide +kernel

/-- the band value (weight of `g = 1` at `s`, numerator over 100000) -/
def bandv (s : ℕ) : ℕ := rt3BandVal rt3Band s 0

theorem bandv_lt (s : ℕ) (hs : s < 780) : bandv s = 0 := by
  unfold bandv rt3Band
  simp [rt3BandVal, show ¬ (780 ≤ s) by omega]

theorem W3b_eq (g : ℕ) (hg : g ∣ 420) (s : ℕ) :
    W3b g s = if g = 1 then (bandv s : ℚ) / 100000 else 0 := by
  unfold W3b
  by_cases hs : s ≤ 60
  · rw [if_pos hs, bandv_lt s (by omega)]
    split_ifs <;> simp
  · rw [if_neg hs]
    unfold W3 rt3W
    by_cases h1 : g = 1
    · subst h1
      rw [if_pos ⟨rfl, by omega⟩, if_pos rfl]
      rfl
    · rw [if_neg (by tauto), if_neg h1, R5T3.rt3RangeVal_big _ (rt3_row_small g (R5T3.mem_divs g hg)) s (by omega)]
      simp

theorem W3b_nonneg (g s : ℕ) : 0 ≤ W3b g s := by
  unfold W3b W3
  split_ifs <;> positivity

theorem rcF_nonneg (t : ℕ) : 0 ≤ rcF 6 420 W3b 1 t := by
  unfold rcF
  apply Finset.sum_nonneg
  intro j _
  have := W3b_nonneg (Nat.gcd (1 * j) 420) (t / j)
  positivity

/-! ## Jumps of the band -/

def jumps : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | (b, v) :: r, acc => if v = acc then jumps r v else (b, v - acc, acc - v) :: jumps r v

def dl (e : ℕ × ℕ × ℕ) : ℚ := (e.2.1 : ℚ) - (e.2.2 : ℚ)

def jsum (l : List (ℕ × ℕ × ℕ)) (s : ℕ) : ℚ := (l.map (fun e => if e.1 ≤ s then dl e else 0)).sum

theorem jsum_cons (e : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (s : ℕ) :
    jsum (e :: l) s = (if e.1 ≤ s then dl e else 0) + jsum l s := by
  simp [jsum]

theorem jumps_mem : ∀ (l : List (ℕ × ℕ)) (acc : ℕ) (e : ℕ × ℕ × ℕ), e ∈ jumps l acc →
    ∃ x ∈ l, x.1 = e.1 := by
  intro l
  induction l with
  | nil => intro acc e h; simp [jumps] at h
  | cons x r ih =>
    obtain ⟨b, v⟩ := x
    intro acc e h
    unfold jumps at h
    split_ifs at h with hv
    · obtain ⟨y, hy, hy1⟩ := ih v e h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy1⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨(b, v), List.mem_cons_self .., rfl⟩
      · obtain ⟨y, hy, hy1⟩ := ih v e h
        exact ⟨y, List.mem_cons_of_mem _ hy, hy1⟩

theorem jsum_zero (l : List (ℕ × ℕ × ℕ)) (s : ℕ) (h : ∀ e ∈ l, s < e.1) : jsum l s = 0 := by
  induction l with
  | nil => simp [jsum]
  | cons e r ih =>
    rw [jsum_cons, if_neg (by have := h e (List.mem_cons_self ..); omega),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem bv_tele : ∀ (l : List (ℕ × ℕ)), (l.map (·.1)).Pairwise (· < ·) → ∀ (s acc : ℕ),
    (rt3BandVal l s acc : ℚ) = acc + jsum (jumps l acc) s := by
  intro l
  induction l with
  | nil => intro _ s acc; simp [rt3BandVal, jumps, jsum]
  | cons x r ih =>
    obtain ⟨b, v⟩ := x
    intro hp s acc
    rw [List.map_cons, List.pairwise_cons] at hp
    unfold rt3BandVal jumps
    by_cases hb : b ≤ s
    · rw [if_pos hb, ih hp.2 s v]
      by_cases hv : v = acc
      · rw [if_pos hv]; subst hv; ring
      · rw [if_neg hv, jsum_cons, if_pos hb]
        unfold dl
        simp only
        rcases lt_or_gt_of_ne hv with h | h
        · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le]; push_cast; ring
        · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le]; push_cast; ring
    · rw [if_neg hb]
      have hall : ∀ e ∈ jumps r v, s < e.1 := by
        intro e he
        obtain ⟨y, hy, hy1⟩ := jumps_mem r v e he
        have := hp.1 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)
        omega
      have hz : jsum (if v = acc then jumps r v else (b, v - acc, acc - v) :: jumps r v) s = 0 := by
        split_ifs
        · exact jsum_zero _ _ hall
        · apply jsum_zero
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · simp only; omega
          · exact hall e he
      rw [hz]; ring

/-! ## The sums over `j` coprime to 420 -/

def cc (j : ℕ) : ℚ := if Nat.gcd j 420 = 1 then 1 / (j : ℚ) else 0

def SS (x : ℕ) : ℚ := ∑ j ∈ Finset.Ioc 0 x, cc j

theorem cc_nonneg (j : ℕ) : 0 ≤ cc j := by
  unfold cc; split_ifs <;> positivity

theorem E1 (b t : ℕ) (hb : 6 ≤ b) (d : ℚ) :
    ∑ j ∈ Finset.Icc 1 (t / 6), cc j * (if b ≤ t / j then d else 0) = d * SS (t / b) := by
  unfold SS
  have h1 : ∀ j ∈ Finset.Icc 1 (t / 6),
      cc j * (if b ≤ t / j then d else 0) = if j ≤ t / b then d * cc j else 0 := by
    intro j hj
    have hj1 := (Finset.mem_Icc.1 hj).1
    have hiff : b ≤ t / j ↔ j ≤ t / b := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega), mul_comm]
    by_cases h : j ≤ t / b
    · rw [if_pos (hiff.2 h), if_pos h]; ring
    · rw [if_neg (fun hh => h (hiff.1 hh)), if_neg h]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr
  · ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, le_trans h2 (Nat.div_le_div_left hb (by norm_num))⟩, h2⟩
  · intros; rfl

theorem swap_sum (l : List (ℕ × ℕ × ℕ)) (I : Finset ℕ) (c : ℕ → ℚ) (f : ℕ → ℕ × ℕ × ℕ → ℚ) :
    ∑ j ∈ I, c j * (l.map (f j)).sum = (l.map (fun e => ∑ j ∈ I, c j * f j e)).sum := by
  induction l with
  | nil => simp
  | cons e r ih => simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]

def GS (l : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℚ := (l.map (fun e => dl e * SS (t / e.1))).sum

theorem G_eq (l : List (ℕ × ℕ × ℕ)) (hl : ∀ e ∈ l, 6 ≤ e.1)
    (hj : ∀ s, (bandv s : ℚ) = jsum l s) (t : ℕ) :
    100000 * rcF 6 420 W3b 1 t = GS l t := by
  unfold rcF GS
  rw [Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.Icc 1 (t / 6),
      100000 * (W3b (Nat.gcd (1 * j) 420) (t / j) / (j : ℚ)) =
      cc j * (l.map (fun e => if e.1 ≤ t / j then dl e else 0)).sum := by
    intro j hjm
    have hj1 := (Finset.mem_Icc.1 hjm).1
    rw [W3b_eq _ (Nat.gcd_dvd_right _ _), one_mul]
    have := hj (t / j)
    unfold jsum at this
    unfold cc
    have hq : (0 : ℚ) < j := by exact_mod_cast hj1
    by_cases hg : Nat.gcd j 420 = 1
    · rw [if_pos hg, if_pos hg, ← this]; field_simp
    · rw [if_neg hg, if_neg hg]; simp
  rw [Finset.sum_congr rfl h1, swap_sum]
  congr 1
  apply List.map_congr_left
  intro e he
  exact E1 e.1 t (hl e he) (dl e)

theorem GS_sub (l : List (ℕ × ℕ × ℕ)) (hl : ∀ e ∈ l, 0 < e.1) (T t : ℕ) (h : T ≤ t) :
    GS l t - GS l T = (l.map (fun e => dl e * ∑ j ∈ Finset.Ioc (T / e.1) (t / e.1), cc j)).sum := by
  induction l with
  | nil => simp [GS]
  | cons e r ih =>
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    unfold GS at ih' ⊢
    simp only [List.map_cons, List.sum_cons]
    have hs : SS (t / e.1) - SS (T / e.1) = ∑ j ∈ Finset.Ioc (T / e.1) (t / e.1), cc j := by
      unfold SS
      have := Finset.sum_Ioc_consecutive cc (Nat.zero_le (T / e.1)) (Nat.div_le_div_right h : T / e.1 ≤ t / e.1)
      linarith
    rw [← hs]
    linarith

/-! ## Integer event sums (units 1e-17 of `rcF`) -/

noncomputable def sumR (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun k ih => ih + f k) k

theorem sumR_cast (f : ℕ → ℕ) (k : ℕ) : ((sumR f k : ℕ) : ℚ) = ∑ i ∈ Finset.range k, (f i : ℚ) := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    have : sumR f (k + 1) = sumR f k + f k := rfl
    rw [this, Nat.cast_add, ih, Finset.sum_range_succ]

theorem ceil_ge (x m : ℕ) (hm : 0 < m) : (x : ℚ) / m ≤ (((x + (m - 1)) / m : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hm)]
  have h1 : x + (m - 1) < ((x + (m - 1)) / m + 1) * m := by
    have := Nat.lt_mul_div_succ (x + (m - 1)) hm
    nlinarith [this]
  have h2 : x ≤ ((x + (m - 1)) / m) * m := by
    have := Nat.div_add_mod (x + (m - 1)) m
    have := Nat.mod_lt (x + (m - 1)) hm
    have h3 : m * ((x + (m - 1)) / m) = ((x + (m - 1)) / m) * m := mul_comm _ _
    omega
  exact_mod_cast h2

theorem floor_le (a m : ℕ) (hm : 0 < m) : ((a / m : ℕ) : ℚ) ≤ (a : ℚ) / m := by
  rw [le_div_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast Nat.div_mul_le_self a m

theorem sum_Ioc_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ i ∈ Finset.range c, f (a + 1 + i) = ∑ k ∈ Finset.Ioc a (a + c), f k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show a + (c + 1) = (a + c) + 1 by ring,
      Finset.sum_Ioc_succ_top (by omega)]
    rw [show a + 1 + c = a + c + 1 by ring]

theorem sum_Ioc_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.range (b - a), f (a + 1 + i) = ∑ k ∈ Finset.Ioc a b, f k := by
  have := sum_Ioc_shift f a (b - a)
  rwa [show a + (b - a) = b by omega] at this

def posT (pp j : ℕ) : ℕ := if Nat.gcd j 420 = 1 then (pp * 1000000000000 + (j - 1)) / j else 0
def negT (nn j : ℕ) : ℕ := if Nat.gcd j 420 = 1 then nn * 1000000000000 / j else 0

noncomputable def evP (T T' b pp : ℕ) : ℕ := sumR (fun i => posT pp (T / b + 1 + i)) (T' / b - T / b)
noncomputable def evN (T T' b nn : ℕ) : ℕ := sumR (fun i => negT nn (T / b + 1 + i)) (T' / b - T / b)

noncomputable def PL (T T' : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evP T T' e.1 e.2.1 + PL T T' r

noncomputable def NL (T T' : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evN T T' e.1 e.2.2 + NL T T' r

theorem posT_ge (pp j : ℕ) (hj : 0 < j) : 1000000000000 * (pp : ℚ) * cc j ≤ (posT pp j : ℚ) := by
  unfold posT cc
  split_ifs
  · have := ceil_ge (pp * 1000000000000) j hj
    push_cast at this
    have e : 1000000000000 * (pp : ℚ) * (1 / (j : ℚ)) = (pp : ℚ) * 1000000000000 / j := by ring
    rw [e]; exact this
  · simp

theorem negT_le (nn j : ℕ) (hj : 0 < j) : (negT nn j : ℚ) ≤ 1000000000000 * (nn : ℚ) * cc j := by
  unfold negT cc
  split_ifs
  · have := floor_le (nn * 1000000000000) j hj
    push_cast at this
    have e : 1000000000000 * (nn : ℚ) * (1 / (j : ℚ)) = (nn : ℚ) * 1000000000000 / j := by ring
    rw [e]; exact this
  · simp

theorem evP_cast (T T' b pp : ℕ) (h : T ≤ T') :
    (evP T T' b pp : ℚ) = ∑ k ∈ Finset.Ioc (T / b) (T' / b), (posT pp k : ℚ) := by
  unfold evP
  rw [sumR_cast]
  exact sum_Ioc_eq (fun k => (posT pp k : ℚ)) _ _ (Nat.div_le_div_right h)

theorem evN_cast (T T' b nn : ℕ) (h : T ≤ T') :
    (evN T T' b nn : ℚ) = ∑ k ∈ Finset.Ioc (T / b) (T' / b), (negT nn k : ℚ) := by
  unfold evN
  rw [sumR_cast]
  exact sum_Ioc_eq (fun k => (negT nn k : ℚ)) _ _ (Nat.div_le_div_right h)

theorem sigma_nonneg (a b : ℕ) : 0 ≤ ∑ j ∈ Finset.Ioc a b, cc j :=
  Finset.sum_nonneg (fun j _ => cc_nonneg j)

theorem pos_le (T t T' b pp : ℕ) (h1 : T ≤ t) (h2 : t ≤ T') :
    1000000000000 * (pp : ℚ) * ∑ j ∈ Finset.Ioc (T / b) (t / b), cc j ≤ (evP T T' b pp : ℚ) := by
  rw [evP_cast T T' b pp (le_trans h1 h2)]
  calc 1000000000000 * (pp : ℚ) * ∑ j ∈ Finset.Ioc (T / b) (t / b), cc j
      ≤ 1000000000000 * (pp : ℚ) * ∑ j ∈ Finset.Ioc (T / b) (T' / b), cc j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Ioc_subset_Ioc_right (Nat.div_le_div_right h2)
        · intros; exact cc_nonneg _
    _ = ∑ j ∈ Finset.Ioc (T / b) (T' / b), 1000000000000 * (pp : ℚ) * cc j := by
        rw [Finset.mul_sum]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        exact posT_ge pp j (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hj).1)

theorem posneg_le (T T' b pp nn : ℕ) (h : T ≤ T') :
    1000000000000 * ((pp : ℚ) - nn) * ∑ j ∈ Finset.Ioc (T / b) (T' / b), cc j ≤
      (evP T T' b pp : ℚ) - (evN T T' b nn : ℚ) := by
  rw [evP_cast T T' b pp h, evN_cast T T' b nn h, ← Finset.sum_sub_distrib]
  have : 1000000000000 * ((pp : ℚ) - nn) * ∑ j ∈ Finset.Ioc (T / b) (T' / b), cc j =
      ∑ j ∈ Finset.Ioc (T / b) (T' / b), (1000000000000 * (pp : ℚ) * cc j - 1000000000000 * (nn : ℚ) * cc j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [this]
  apply Finset.sum_le_sum
  intro j hj
  have hj0 : 0 < j := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.1 hj).1
  have := posT_ge pp j hj0
  have := negT_le nn j hj0
  linarith

/-- the sum over the list `l` of the exact window increments -/
def XW (l : List (ℕ × ℕ × ℕ)) (T t : ℕ) : ℚ :=
  (l.map (fun e => dl e * ∑ j ∈ Finset.Ioc (T / e.1) (t / e.1), cc j)).sum

theorem XW_pos (l : List (ℕ × ℕ × ℕ)) (T t T' : ℕ) (h1 : T ≤ t) (h2 : t ≤ T') :
    1000000000000 * XW l T t ≤ (PL T T' l : ℚ) := by
  induction l with
  | nil => simp [XW, PL]
  | cons e r ih =>
    unfold XW at ih ⊢
    simp only [List.map_cons, List.sum_cons, PL]
    push_cast
    have h3 := pos_le T t T' e.1 e.2.1 h1 h2
    have h4 := sigma_nonneg (T / e.1) (t / e.1)
    have h5 : 0 ≤ 1000000000000 * (e.2.2 : ℚ) * ∑ j ∈ Finset.Ioc (T / e.1) (t / e.1), cc j := by positivity
    have hd : dl e = (e.2.1 : ℚ) - (e.2.2 : ℚ) := rfl
    rw [hd]
    nlinarith

theorem XW_end (l : List (ℕ × ℕ × ℕ)) (T T' : ℕ) (h : T ≤ T') :
    1000000000000 * XW l T T' ≤ (PL T T' l : ℚ) - (NL T T' l : ℚ) := by
  induction l with
  | nil => simp [XW, PL, NL]
  | cons e r ih =>
    unfold XW at ih ⊢
    simp only [List.map_cons, List.sum_cons, PL, NL]
    push_cast
    have h3 := posneg_le T T' e.1 e.2.1 e.2.2 h
    have hd : dl e = (e.2.1 : ℚ) - (e.2.2 : ℚ) := rfl
    rw [hd]
    nlinarith

/-- DATA: the jumps of the band: `(b, pp, nn)`: `jumps rt3Band 0` (checked in `Hs_ok`) -/
def Hs : List (ℕ × ℕ × ℕ) := [
  (780, 726, 0), (786, 0, 726), (798, 1536, 0), (810, 18, 0), (822, 0, 429), (828, 145, 0),
  (834, 0, 720), (840, 721, 0), (854, 568, 0), (875, 325, 0), (882, 453, 0), (896, 0, 574),
  (910, 0, 662), (917, 72, 0), (924, 154, 0), (945, 0, 806), (952, 629, 0), (959, 234, 0),
  (966, 421, 0), (982, 0, 614), (990, 259, 0), (1006, 13, 0), (1038, 0, 463), (1054, 2, 0),
  (1062, 498, 0), (1078, 0, 175), (1086, 0, 552), (1113, 98, 0), (1122, 434, 0), (1140, 66, 0),
  (1149, 0, 310), (1158, 0, 518), (1176, 318, 0), (1185, 0, 508), (1194, 0, 463), (1213, 87, 0),
  (1223, 228, 0), (1233, 841, 0), (1243, 99, 0), (1253, 518, 0), (1273, 0, 474), (1293, 8, 0),
  (1323, 778, 0), (1345, 127, 0), (1356, 155, 0), (1367, 0, 231), (1378, 0, 426), (1400, 0, 249),
  (1411, 0, 159), (1456, 0, 415), (1468, 349, 0), (1480, 405, 0), (1492, 0, 4), (1504, 44, 0),
  (1516, 13, 0), (1528, 174, 0), (1552, 0, 293), (1564, 236, 0), (1590, 0, 497), (1616, 0, 187),
  (1629, 0, 369), (1655, 74, 0), (1668, 0, 361), (1695, 0, 285), (1709, 0, 265), (1723, 142, 0),
  (1751, 251, 0), (1765, 0, 39), (1779, 0, 47), (1793, 334, 0), (1807, 141, 0), (1822, 265, 0),
  (1837, 0, 19), (1867, 0, 322), (1882, 0, 158), (1912, 41, 0), (1927, 348, 0), (1943, 38, 0),
  (1959, 52, 0), (1991, 0, 56), (2007, 78, 0), (2023, 0, 165), (2039, 205, 0), (2072, 1, 0),
  (2089, 0, 229), (2106, 0, 38), (2123, 0, 191), (2140, 311, 0), (2157, 0, 279), (2174, 0, 46),
  (2192, 88, 0), (2210, 0, 2), (2228, 55, 0), (2246, 0, 129), (2282, 0, 27), (2301, 0, 154),
  (2320, 149, 0), (2339, 88, 0), (2377, 0, 82), (2396, 0, 177), (2415, 0, 84), (2435, 136, 0),
  (2455, 0, 227), (2475, 367, 0), (2495, 309, 0), (2515, 0, 53), (2535, 38, 0), (2556, 47, 0),
  (2598, 0, 383), (2619, 218, 0), (2640, 0, 109), (2662, 0, 143), (2684, 33, 0), (2706, 258, 0),
  (2728, 2, 0), (2750, 0, 219), (2772, 0, 167), (2795, 0, 308), (2818, 0, 233), (2841, 553, 0),
  (2864, 292, 0), (2911, 0, 86), (2935, 16, 0), (2959, 137, 0), (2983, 40, 0), (3007, 0, 178),
  (3032, 0, 113), (3057, 0, 196), (3082, 415, 0), (3107, 9, 0), (3132, 0, 191), (3158, 168, 0),
  (3184, 359, 0), (3210, 0, 13), (3236, 137, 0), (3262, 0, 184), (3289, 0, 140), (3316, 146, 0),
  (3343, 0, 1), (3370, 28, 0), (3398, 0, 108), (3426, 0, 91), (3454, 71, 0), (3482, 10, 0),
  (3511, 120, 0), (3569, 0, 42), (3598, 0, 49), (3627, 0, 154), (3657, 28, 0), (3687, 0, 288),
  (3717, 0, 130), (3747, 112, 0), (3778, 54, 0), (3809, 0, 56), (3840, 90, 0), (3872, 0, 129),
  (3936, 0, 113), (3968, 0, 174), (4001, 255, 0), (4067, 31, 0), (4100, 0, 147), (4134, 145, 0),
  (4168, 0, 3), (4237, 0, 26), (4272, 157, 0), (4342, 23, 0), (4378, 34, 0), (4414, 0, 18),
  (4450, 0, 137), (4487, 0, 13), (4524, 7, 0), (4561, 0, 131), (4599, 250, 0), (4637, 0, 130),
  (4675, 5, 0), (4713, 53, 0), (4752, 0, 19), (4791, 159, 0), (4830, 125, 0), (4870, 0, 135),
  (4910, 52, 0), (4950, 0, 91), (4991, 0, 213), (5032, 82, 0), (5073, 138, 0), (5157, 0, 417),
  (5199, 0, 13), (5242, 132, 0), (5329, 0, 101), (5373, 235, 0), (5417, 93, 0), (5462, 26, 0),
  (5552, 129, 0), (5598, 18, 0), (5644, 0, 20), (5691, 0, 84), (5738, 183, 0), (5785, 0, 12),
  (5833, 0, 199), (5881, 0, 73), (5930, 41, 0), (5979, 58, 0), (6028, 99, 0), (6078, 0, 130),
  (6128, 0, 93), (6179, 3, 0), (6281, 33, 0), (6333, 0, 142), (6385, 0, 187), (6438, 241, 0),
  (6491, 118, 0), (6545, 0, 82), (6599, 0, 274), (6653, 0, 32), (6708, 0, 8), (6819, 94, 0),
  (6875, 190, 0), (6932, 0, 46), (6989, 69, 0), (7047, 174, 0), (7105, 0, 68), (7164, 3, 0),
  (7223, 0, 8), (7283, 0, 2), (7343, 0, 17), (7404, 0, 157), (7465, 97, 0), (7527, 23, 0),
  (7589, 260, 0), (7715, 0, 94), (7779, 0, 155), (7843, 0, 275), (7908, 0, 12), (7973, 0, 34),
  (8039, 179, 0), (8105, 159, 0), (8172, 55, 0), (8240, 0, 82), (8308, 0, 2), (8377, 52, 0),
  (8446, 54, 0), (8516, 18, 0), (8586, 0, 82), (8657, 70, 0), (8729, 0, 114), (8801, 35, 0),
  (8874, 0, 26), (8947, 0, 210), (9021, 0, 21), (9096, 54, 0), (9171, 72, 0), (9247, 25, 0),
  (9324, 0, 24), (9401, 0, 136), (9479, 0, 17), (9557, 39, 0), (9636, 0, 87), (9716, 0, 171),
  (9796, 0, 28), (9877, 126, 0), (9959, 7, 0), (10041, 102, 0), (10124, 32, 0), (10208, 0, 38),
  (10293, 2, 0), (10378, 28, 0), (10464, 0, 66), (10551, 1, 0), (10638, 1, 0), (10726, 37, 0),
  (10905, 17, 0), (10995, 34, 0), (11086, 47, 0), (11178, 73, 0), (11271, 0, 214), (11364, 0, 60),
  (11458, 100, 0), (11553, 112, 0), (11649, 0, 41), (11746, 138, 0), (11843, 6, 0), (11941, 0, 14),
  (12040, 0, 204), (12140, 39, 0), (12241, 0, 35), (12343, 0, 8), (12445, 57, 0), (12548, 0, 43),
  (12652, 8, 0), (12757, 0, 14), (12863, 0, 57), (12970, 78, 0), (13078, 94, 0), (13186, 0, 7),
  (13295, 0, 19), (13516, 0, 42), (13628, 0, 41), (13741, 0, 6), (13855, 0, 37), (13970, 30, 0),
  (14086, 0, 8), (14321, 0, 159), (14560, 0, 66), (14681, 0, 22), (14803, 0, 11), (14926, 89, 0),
  (15050, 210, 0), (15175, 10, 0), (15301, 0, 69), (15428, 103, 0), (15556, 22, 0), (15685, 1, 0),
  (15815, 107, 0), (15946, 0, 30), (16078, 0, 130), (16211, 0, 47), (16346, 0, 145), (16482, 0, 74),
  (16619, 18, 0), (16757, 0, 4), (16896, 0, 112), (17036, 1, 0), (17177, 20, 0), (17320, 0, 6),
  (17464, 10, 0), (17609, 109, 0), (17755, 0, 48), (17902, 109, 0), (18051, 35, 0), (18352, 0, 54),
  (18504, 11, 0), (18658, 48, 0), (18813, 124, 0), (18969, 5, 0), (19127, 0, 42), (19286, 0, 36),
  (19446, 0, 3), (19608, 23, 0), (19771, 3, 0), (19935, 0, 49), (20101, 2, 0), (20268, 0, 3),
  (20436, 40, 0), (20606, 133, 0), (20777, 0, 52), (20950, 0, 61), (21300, 0, 142), (21477, 0, 17),
  (21655, 0, 9), (21835, 12, 0), (22016, 8, 0), (22199, 0, 16), (22383, 0, 30), (22569, 27, 0),
  (22757, 0, 37), (22946, 71, 0), (23137, 10, 0), (23329, 11, 0), (23523, 0, 118), (23719, 8, 0),
  (23916, 99, 0), (24115, 0, 41), (24315, 4, 0), (24517, 0, 10), (24721, 0, 36), (24927, 0, 4),
  (25134, 0, 48), (25200, 0, 165)
]

theorem Hs_ok : Hs = jumps rt3Band 0 := by decide +kernel
theorem rt3_band_sorted : (rt3Band.map (·.1)).Pairwise (· < ·) := by decide +kernel
theorem Hs_ge : ∀ e ∈ Hs, 6 ≤ e.1 := by decide +kernel

theorem bandv_Hs (s : ℕ) : (bandv s : ℚ) = jsum Hs s := by
  rw [Hs_ok]
  have := bv_tele rt3Band rt3_band_sorted s 0
  unfold bandv
  simpa using this

theorem F17 (t : ℕ) : (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t = 1000000000000 * GS Hs t := by
  have := G_eq Hs Hs_ge bandv_Hs t
  linarith

theorem window_gen (l : List (ℕ × ℕ × ℕ)) (hpos : ∀ e ∈ l, 0 < e.1)
    (hF : ∀ t, (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t = 1000000000000 * GS l t)
    (T L V : ℕ) (hV : (100000000000000000 : ℚ) * rcF 6 420 W3b 1 T ≤ (V : ℚ)) :
    (∀ t, T ≤ t → t ≤ T + L →
      (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤ ((V + PL T (T + L) l : ℕ) : ℚ)) ∧
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 (T + L) ≤
      ((V + PL T (T + L) l - NL T (T + L) l : ℕ) : ℚ) := by
  constructor
  · intro t h1 h2
    rw [hF] at hV ⊢
    have h3 := GS_sub l hpos T t h1
    have h4 := XW_pos l T t (T + L) h1 h2
    unfold XW at h4
    push_cast
    linarith
  · have hnn := rcF_nonneg (T + L)
    have e1 := hF (T + L)
    rw [hF] at hV
    have h3 := GS_sub l hpos T (T + L) (by omega)
    have h4 := XW_end l T (T + L) (by omega)
    unfold XW at h4
    by_cases hle : NL T (T + L) l ≤ V + PL T (T + L) l
    · rw [Nat.cast_sub hle, Nat.cast_add, e1]
      linarith
    · exfalso
      have h2 : (V : ℚ) + (PL T (T + L) l : ℚ) < (NL T (T + L) l : ℚ) := by
        exact_mod_cast (by omega : V + PL T (T + L) l < NL T (T + L) l)
      linarith

theorem window_sound (T L V : ℕ) (hV : (100000000000000000 : ℚ) * rcF 6 420 W3b 1 T ≤ (V : ℚ)) :
    (∀ t, T ≤ t → t ≤ T + L →
      (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤ ((V + PL T (T + L) Hs : ℕ) : ℚ)) ∧
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 (T + L) ≤
      ((V + PL T (T + L) Hs - NL T (T + L) Hs : ℕ) : ℚ) :=
  window_gen Hs (fun e he => by have := Hs_ge e he; omega) F17 T L V hV

def Bw (T : ℕ) : ℕ := (659000000000000 * T - 40000000000000000000) / T

theorem Bw_le (T t : ℕ) (hT : 6000000 ≤ T) (ht : T ≤ t) :
    (Bw T : ℚ) ≤ 100000000000000000 * (659 / 100000 - 400 / (t : ℚ)) := by
  have hT0 : (0 : ℚ) < T := by exact_mod_cast (by omega : 0 < T)
  have htq : (T : ℚ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℚ) < t := lt_of_lt_of_le hT0 htq
  have h4 : 40000000000000000000 ≤ 659000000000000 * T := by omega
  have h1 : Bw T * T ≤ 659000000000000 * T - 40000000000000000000 := Nat.div_mul_le_self _ _
  have h2 : ((Bw T : ℕ) : ℚ) * T ≤ 659000000000000 * (T : ℚ) - 40000000000000000000 := by
    have := (Nat.cast_le (α := ℚ)).2 h1
    rw [Nat.cast_mul, Nat.cast_sub h4] at this
    push_cast at this
    exact this
  have h3 : (Bw T : ℚ) ≤ 659000000000000 - 40000000000000000000 / (T : ℚ) := by
    have e : (659000000000000 - 40000000000000000000 / (T : ℚ)) =
        (659000000000000 * (T : ℚ) - 40000000000000000000) / T := by
      field_simp
    rw [e, le_div_iff₀ hT0]
    exact h2
  have h5 : 40000000000000000000 / (t : ℚ) ≤ 40000000000000000000 / (T : ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) hT0 htq
  have e2 : (100000000000000000 : ℚ) * (659 / 100000 - 400 / (t : ℚ)) =
      659000000000000 - 40000000000000000000 / (t : ℚ) := by
    field_simp
    ring
  rw [e2]
  linarith

noncomputable def scanL : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, V => some V
  | L :: ls, T, V =>
    if V + PL T (T + L) Hs ≤ Bw T then
      scanL ls (T + L) (V + PL T (T + L) Hs - NL T (T + L) Hs)
    else none

def Seg (T0 V0 T1 V1 : ℕ) : Prop :=
  (100000000000000000 : ℚ) * rcF 6 420 W3b 1 T0 ≤ (V0 : ℕ) →
    (∀ t, T0 < t → t ≤ T1 → (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤
        100000000000000000 * (659 / 100000 - 400 / (t : ℚ))) ∧
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 T1 ≤ (V1 : ℕ)

theorem Seg_trans {T0 V0 T1 V1 T2 V2 : ℕ} (a : Seg T0 V0 T1 V1) (b : Seg T1 V1 T2 V2) :
    Seg T0 V0 T2 V2 := by
  intro h0
  obtain ⟨a1, a2⟩ := a h0
  obtain ⟨b1, b2⟩ := b a2
  refine ⟨?_, b2⟩
  intro t ht1 ht2
  by_cases h : t ≤ T1
  · exact a1 t ht1 h
  · exact b1 t (by omega) ht2

theorem scanL_sound : ∀ (l : List ℕ) (T V V' : ℕ), 6000000 ≤ T →
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 T ≤ (V : ℚ) → scanL l T V = some V' →
    (∀ t, T < t → t ≤ T + l.sum → (100000000000000000 : ℚ) * rcF 6 420 W3b 1 t ≤
        100000000000000000 * (659 / 100000 - 400 / (t : ℚ))) ∧
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 (T + l.sum) ≤ (V' : ℚ) := by
  intro l
  induction l with
  | nil =>
    intro T V V' hT hV h
    simp only [scanL, Option.some.injEq] at h
    subst h
    simp only [List.sum_nil, Nat.add_zero]
    exact ⟨fun t h1 h2 => by omega, hV⟩
  | cons L ls ih =>
    intro T V V' hT hV h
    simp only [scanL] at h
    split_ifs at h with hc
    obtain ⟨hw1, hw2⟩ := window_sound T L V hV
    obtain ⟨ih1, ih2⟩ := ih (T + L) _ V' (by omega) hw2 h
    rw [List.sum_cons, ← Nat.add_assoc]
    refine ⟨?_, ih2⟩
    intro t ht1 ht2
    by_cases htl : t ≤ T + L
    · have h1 := hw1 t (by omega) htl
      have hc' : ((V + PL T (T + L) Hs : ℕ) : ℚ) ≤ (Bw T : ℚ) := by exact_mod_cast hc
      have := Bw_le T t hT (by omega)
      linarith
    · exact ih1 t (by omega) (by omega)

theorem blk_step (l : List ℕ) (T0 V0 T1 V1 : ℕ) (hT : 6000000 ≤ T0) (hsum : T0 + l.sum = T1)
    (hs : scanL l T0 V0 = some V1) : Seg T0 V0 T1 V1 := by
  intro h0
  subst hsum
  exact scanL_sound l T0 V0 V1 hT h0 hs

/-! ## The start value: `rcF 6 420 W3b 1 6000000` by the direct sum of 7692 terms, rounded up -/

def termS (t j : ℕ) : ℕ :=
  if Nat.gcd j 420 = 1 then (bandv (t / j) * 1000000000000 + (j - 1)) / j else 0

theorem start_sound :
    (100000000000000000 : ℚ) * rcF 6 420 W3b 1 6000000 ≤
      ((sumR (fun i => termS 6000000 (0 + 1 + i)) 7692 : ℕ) : ℚ) := by
  unfold rcF
  have hsub : Finset.Ioc 0 7692 ⊆ Finset.Icc 1 (6000000 / 6) := by
    intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hj ⊢
    omega
  have hI : Finset.Icc 1 7692 = Finset.Ioc 0 7692 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hzero : ∀ j ∈ Finset.Icc 1 (6000000 / 6), j ∉ Finset.Ioc 0 7692 →
      W3b (Nat.gcd (1 * j) 420) (6000000 / j) / (j : ℚ) = 0 := by
    intro j hj hn
    simp only [Finset.mem_Ioc, not_and, not_le] at hn
    have hj1 := (Finset.mem_Icc.1 hj).1
    have h780 : 6000000 / j < 780 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; have := hn (by omega); omega
    rw [W3b_eq _ (Nat.gcd_dvd_right _ _), bandv_lt _ h780]
    split_ifs <;> simp
  have hs := sum_Ioc_shift (fun k => (termS 6000000 k : ℚ)) 0 7692
  simp only [Nat.zero_add] at hs ⊢
  rw [← Finset.sum_subset hsub hzero, sumR_cast, hs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hj : 0 < i := (Finset.mem_Ioc.1 hi).1
  rw [W3b_eq _ (Nat.gcd_dvd_right _ _)]
  unfold termS
  have hq : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hj
  by_cases hg : Nat.gcd (1 * i) 420 = 1
  · have hg' : Nat.gcd i 420 = 1 := by simpa using hg
    rw [if_pos hg, if_pos hg']
    have := ceil_ge (bandv (6000000 / i) * 1000000000000) i hj
    push_cast at this ⊢
    have e : (100000000000000000 : ℚ) * (((bandv (6000000 / i) : ℚ) / 100000) / (i : ℚ)) =
        (bandv (6000000 / i) : ℚ) * 1000000000000 / (i : ℚ) := by
      field_simp
      ring
    rw [e]
    exact this
  · have hg' : ¬ Nat.gcd i 420 = 1 := by simpa using hg
    rw [if_neg hg, if_neg hg']
    simp

end R5T3Band
