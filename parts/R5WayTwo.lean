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
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import parts.R5Rc
import parts.R5ChainStep

/-!
# R5WayTwo (task t99): the way-two ledger, partition, induction and the closing theorems `w2_close_small`, `w2_close`

Text of parts/w2final/W2Final.lean l.133-1142 (= parts/WayTwoClose.lean without its header; Part 1 of W2Final), with these changes:
* `rcw`, `rcF`, `rc_gcd_aux` come from R5Rc; `rcMult`, `rc_sum_eq_F`, `rc_mult_eq_F` from R5ChainStep (identical text; their copies are dropped).
* `rough`, `H`, `w2rho`, `w2D` are defined in `namespace R5WayTwo` (text unchanged), NOT at root: R5Mertens / R5WinFrame own the root
  `w2rho`, `rough`, `H`, `w2D` (they are PaperLib modules; R5WayTwo is Mathlib only).  `w2_partition`, `w2_partition_exp`, `w2_close` are stated with
  `R5WayTwo.H / rough / w2D / w2rho`; whoever instantiates them with the root copies of R5WinFrame closes the gap by `show` / defeq (same text).
* Root names defined here: fc_multiples_le w2Free w2_prime_mem_free w2_ledger w2_partition w2_partition_exp W2Sweep w2_sweep_peel w2_sweep_nonneg w2_abel
  w2_induct w2_rightsum_le_integral w2_rcF_nonneg w2_close_small w2_close.
-/

theorem fc_multiples_le (n : ℕ) (A : Finset ℕ)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (X : Finset ℕ) (hXA : ∀ a ∈ A, ∀ m ∈ X, ¬ a ∣ m) :
    ∑ a ∈ A, rcMult n a w ≤ ∑ m ∈ Finset.Icc 1 n \ X, w m := by
  unfold rcMult
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨a, ha, hm⟩ := hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      rw [Finset.mem_sdiff]
      exact ⟨hm1, fun hx => hXA a ha m hx hm2⟩
    · intro m _ _
      exact hw m
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨_, hm4⟩ := Finset.mem_filter.1 hm'
    rw [Finset.mem_Icc] at hm1
    have hl : Nat.lcm a b ∣ m := Nat.lcm_dvd hm2 hm4
    have := Nat.le_of_dvd (by omega) hl
    have := hA2 a ha b hb hab
    omega


/-- The free points: `m ∈ [1,n]`, `n < 8m`, `2m ≤ n`, coprime to `P`, a multiple of no member except itself. -/
def w2Free (n P : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun m => n < 8 * m ∧ 2 * m ≤ n ∧ Nat.Coprime m P ∧ ∀ a ∈ A, a ∣ m → a = m)

theorem w2_prime_mem_free (n P : ℕ) (A : Finset ℕ) (h1 : 1 ∉ A) (m : ℕ) (hm : m.Prime)
    (h8 : n < 8 * m) (h2 : 2 * m ≤ n) (hP : ¬ m ∣ P) : m ∈ w2Free n P A := by
  unfold w2Free
  rw [Finset.mem_filter, Finset.mem_Icc]
  have := hm.pos
  refine ⟨⟨by omega, by omega⟩, h8, h2, (Nat.Prime.coprime_iff_not_dvd hm).2 hP, ?_⟩
  intro a ha hd
  rcases (Nat.dvd_prime hm).1 hd with h | h
  · exact absurd (h ▸ ha) h1
  · exact h

theorem w2_ledger (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s e K : ℚ)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : ∀ a ∈ A, 1 ≤ rcF q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ rcF q P W 1 (q * n / m))
    (h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n → 1 + e - K * a / n ≤ rcF q P W 1 (q * n / a))
    (L : Finset ℕ) (hLA : L ⊆ A) (hLP : ∀ a ∈ L, Nat.Coprime a P) (hL8 : ∀ a ∈ L, 8 * a ≤ n) :
    ∑ a ∈ A, (1 : ℚ) / a + s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m +
      ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n) ≤ rcF q P W 1 (q * n) := by
  set Fr := w2Free n P A with hFr
  set w := rcw q P n W with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => div_nonneg (hW _ _) (Nat.cast_nonneg m)
  have hFrf : ∀ m ∈ Fr, 1 ≤ m ∧ m ≤ n ∧ n < 8 * m ∧ 2 * m ≤ n ∧ Nat.Coprime m P ∧
      ∀ a ∈ A, a ∣ m → a = m := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨hm3, hm4⟩ := Finset.mem_Icc.1 hm1
    exact ⟨hm3, hm4, hm2⟩
  -- step 1: per member
  have step1 : ∀ a ∈ A, 1 / (a : ℚ) + ((if a ∈ Fr then s / a else 0) +
      (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0)) ≤ rcMult n a w := by
    intro a haA
    obtain ⟨ha1, han⟩ := hA1 a haA
    have hpos : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
    rw [hw, rc_mult_eq_F q P n a hq ha1 W]
    by_cases haL : a ∈ L
    · have haF : a ∉ Fr := by
        intro hF
        have := (hFrf a hF).2.2.1
        have := hL8 a haL
        omega
      have hcop := hLP a haL
      have := h3 a hcop han
      rw [hcop.gcd_eq_one]
      simp only [haF, haL, ite_true, ite_false, zero_add]
      have e1 : 1 / (a : ℚ) + (1 / (a : ℚ)) * (e - K * a / n) = (1 + (e - K * a / n)) / a := by ring
      rw [e1]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · by_cases haF : a ∈ Fr
      · obtain ⟨_, _, hl8, hl2, hcop, _⟩ := hFrf a haF
        have := (h2 a hl8 hl2 hcop).2
        rw [hcop.gcd_eq_one]
        simp only [haF, haL, ite_true, ite_false, add_zero]
        rw [← add_div]
        exact div_le_div_of_nonneg_right this hpos.le
      · simp only [haF, haL, ite_false, add_zero]
        exact div_le_div_of_nonneg_right (h1 a haA) hpos.le
  have s1 : ∑ a ∈ A, (1 : ℚ) / a + (s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m +
      ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n)) ≤ ∑ a ∈ A, rcMult n a w := by
    have hLsum : ∑ a ∈ A, (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0) =
        ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hLA]
    have hFsum : ∑ a ∈ A, (if a ∈ Fr then s / (a : ℚ) else 0) =
        s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m := by
      rw [Finset.sum_ite_mem, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    calc ∑ a ∈ A, (1 : ℚ) / a + (s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m +
          ∑ a ∈ L, (1 / (a : ℚ)) * (e - K * a / n))
        = ∑ a ∈ A, (1 / (a : ℚ) + ((if a ∈ Fr then s / a else 0) +
            (if a ∈ L then (1 / (a : ℚ)) * (e - K * a / n) else 0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hLsum, hFsum]
      _ ≤ _ := Finset.sum_le_sum step1
  -- step 2
  have hXsub : Fr \ A ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨h1', h2', _⟩ := hFrf m hm1
    exact Finset.mem_Icc.2 ⟨h1', h2'⟩
  have hXA : ∀ a ∈ A, ∀ m ∈ Fr \ A, ¬ a ∣ m := by
    intro a ha m hm hdvd
    obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨_, _, _, _, _, hfree⟩ := hFrf m hm1
    exact hm2 (hfree a ha hdvd ▸ ha)
  have s2 := fc_multiples_le n A hA2 w hw0 (Fr \ A) hXA
  have s2' : ∑ m ∈ Finset.Icc 1 n \ (Fr \ A), w m + ∑ m ∈ Fr \ A, w m = ∑ m ∈ Finset.Icc 1 n, w m :=
    Finset.sum_sdiff hXsub
  have s3 : s * ∑ m ∈ Fr \ A, (1 : ℚ) / m ≤ ∑ m ∈ Fr \ A, w m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨hmpos, _, hl8, hl2, hcop, _⟩ := hFrf m hm1
    have hpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [hw]; unfold rcw
    rw [hcop.gcd_eq_one, mul_one_div]
    exact div_le_div_of_nonneg_right (h2 m hl8 hl2 hcop).1 hpos.le
  have s4 := Finset.sum_inter_add_sum_sdiff Fr A (fun m => (1 : ℚ) / m)
  have s5 : ∑ m ∈ Finset.Icc 1 n, w m = rcF q P W 1 (q * n) := rc_sum_eq_F q P n hq W
  rw [Finset.inter_comm] at s4
  have : s * ∑ m ∈ Fr, (1 : ℚ) / m = s * ∑ m ∈ A ∩ Fr, (1 : ℚ) / m + s * ∑ m ∈ Fr \ A, (1 : ℚ) / m := by
    rw [← mul_add, s4]
  linarith

-- ===== copied from parts/WayTwoPartition.lean (t27) =====
section W2Partition
open Finset

noncomputable section
open Classical


namespace R5WayTwo
def rough (T : ℝ) (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → T < (p : ℝ)

def H (T x : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun m : ℕ => x < 4 * (m : ℝ) ∧ rough T m), (1 : ℝ) / m

end R5WayTwo
open R5WayTwo

theorem w2_partition (n : ℕ) (hn : 16 ≤ n) (P : ℕ) (hP : 0 < P) (T : ℝ)
    (hT : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ T) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) :
    H T ((n : ℝ) / 2) ≤ (∑ m ∈ w2Free n P A, (1 : ℝ) / m) +
      ∑ a ∈ A.filter (fun a : ℕ => Nat.Coprime a P ∧ T < (n : ℝ) / (2 * a)),
        (1 / (a : ℝ)) * H T ((n : ℝ) / (2 * a)) := by
  set A' := A.filter (fun a : ℕ => Nat.Coprime a P ∧ T < (n : ℝ) / (2 * a)) with hA'
  set S := (Finset.Icc 2 ⌊(n : ℝ) / 2⌋₊).filter
    (fun m : ℕ => (n : ℝ) / 2 < 4 * (m : ℝ) ∧ rough T m) with hS
  have hnR : (0 : ℝ) < n := by positivity
  -- rough numbers are coprime to P
  have hcop : ∀ m : ℕ, rough T m → Nat.Coprime m P := by
    intro m hm
    apply Nat.coprime_of_dvd
    intro p hp hpm hpP
    have := hm p hp hpm
    have := hT p hp hpP
    linarith
  -- floor characterisation
  have hfl : ∀ m : ℕ, m ∈ Finset.Icc 2 ⌊(n : ℝ) / 2⌋₊ ↔ 2 ≤ m ∧ 2 * m ≤ n := by
    intro m
    rw [Finset.mem_Icc, Nat.le_floor_iff (by positivity)]
    constructor
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_⟩
      have : (2 * m : ℝ) ≤ n := by linarith
      exact_mod_cast this
    · rintro ⟨h2, h⟩
      refine ⟨h2, ?_⟩
      have : (2 * m : ℝ) ≤ n := by exact_mod_cast h
      linarith
  set N := S.filter (fun m => ∃ a ∈ A, a ∣ m ∧ a ≠ m) with hN
  set F := S.filter (fun m => ¬ ∃ a ∈ A, a ∣ m ∧ a ≠ m) with hF
  have hsplit : H T ((n : ℝ) / 2) = ∑ m ∈ F, (1 : ℝ) / m + ∑ m ∈ N, (1 : ℝ) / m := by
    unfold H
    rw [← hS]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m => ¬ ∃ a ∈ A, a ∣ m ∧ a ≠ m)]
    simp only [not_not, hF, hN]
  have hFle : ∑ m ∈ F, (1 : ℝ) / m ≤ ∑ m ∈ w2Free n P A, (1 : ℝ) / m := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [hF, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hm
      obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, hnf⟩ := hm
      unfold w2Free
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_, h2n, hcop m hr, ?_⟩
      · have : (n : ℝ) < 8 * m := by linarith
        exact_mod_cast this
      · intro a ha hdv
        by_contra hne
        exact hnf ⟨a, ha, hdv, hne⟩
    · intros; positivity
  -- non-free part
  let G : ℕ → ℕ := fun m => if h : ∃ a ∈ A', a ∣ m ∧ a < m then h.choose else 0
  have hNmem : ∀ m ∈ N, ∃ a ∈ A', a ∣ m ∧ a < m := by
    intro m hm
    rw [hN, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hm
    obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, a, ha, hdv, hne⟩ := hm
    have hm0 : 0 < m := by omega
    have hale : a ≤ m := Nat.le_of_dvd hm0 hdv
    have hlt : a < m := lt_of_le_of_ne hale hne
    refine ⟨a, ?_, hdv, hlt⟩
    rw [hA', Finset.mem_filter]
    refine ⟨ha, ?_, ?_⟩
    · -- a rough
      have hra : rough T a := fun p hp hpa => hr p hp (hpa.trans hdv)
      exact hcop a hra
    · obtain ⟨j, hj⟩ := hdv
      have ha1 := (hA1 a ha).1
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
      have hj1 : j ≠ 1 := by rintro rfl; simp at hj; omega
      obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd hj1
      have hTp : T < (p : ℝ) := hr p hp (hpj.trans ⟨a, by rw [hj]; ring⟩)
      have hpj' : p ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpj
      have hpjR : (p : ℝ) ≤ j := by exact_mod_cast hpj'
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have hmR : (2 * m : ℝ) ≤ n := by exact_mod_cast h2n
      have hmj : (m : ℝ) = a * j := by rw [hj]; push_cast; ring
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
  have hGmem : ∀ m ∈ N, G m ∈ A' ∧ G m ∣ m ∧ G m < m := by
    intro m hm
    have h := hNmem m hm
    simp only [G, dif_pos h]
    exact h.choose_spec
  have hNle : ∑ m ∈ N, (1 : ℝ) / m ≤
      ∑ a ∈ A', (1 / (a : ℝ)) * H T ((n : ℝ) / (2 * a)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := N) (t := A') (g := G)
      (fun m hm => (hGmem m hm).1)]
    apply Finset.sum_le_sum
    intro a ha
    have ha' := ha
    rw [hA', Finset.mem_filter] at ha'
    obtain ⟨haA, hacop, haT⟩ := ha'
    have ha1 : 1 ≤ a := (hA1 a haA).1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha1
    set Ja := (Finset.Icc 2 ⌊(n : ℝ) / (2 * a)⌋₊).filter
      (fun j : ℕ => (n : ℝ) / (2 * a) < 4 * (j : ℝ) ∧ rough T j) with hJa
    have hsub : N.filter (fun m => G m = a) ⊆ Ja.image (fun j => a * j) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨hmN, hGa⟩ := hm
      obtain ⟨_, hdv, hlt⟩ := hGmem m hmN
      rw [hGa] at hdv hlt
      obtain ⟨j, hj⟩ := hdv
      have hmN' := hmN
      rw [hN, Finset.mem_filter, hS, Finset.mem_filter, hfl] at hmN'
      obtain ⟨⟨⟨h2, h2n⟩, h4, hr⟩, _⟩ := hmN'
      rw [Finset.mem_image]
      refine ⟨j, ?_, hj.symm⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
      have hj1 : j ≠ 1 := by rintro rfl; simp at hj; omega
      have hmR : (2 * m : ℝ) ≤ n := by exact_mod_cast h2n
      have hmj : (m : ℝ) = a * j := by rw [hj]; push_cast; ring
      rw [hJa, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (by positivity)]
      refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · intro p hp hpj
        exact hr p hp (hpj.trans ⟨a, by rw [hj]; ring⟩)
    calc ∑ m ∈ N.filter (fun m => G m = a), (1 : ℝ) / m
        ≤ ∑ m ∈ Ja.image (fun j => a * j), (1 : ℝ) / m := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intros; positivity
      _ = ∑ j ∈ Ja, (1 : ℝ) / ((a * j : ℕ) : ℝ) := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
      _ = (1 / (a : ℝ)) * H T ((n : ℝ) / (2 * a)) := by
          unfold H
          rw [← hJa, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          rw [one_div_mul_one_div]
  rw [hsplit]
  exact add_le_add hFle hNle

theorem w2_partition_exp (n : ℕ) (hn : 16 ≤ n) (P : ℕ) (hP : 0 < P) (t : ℝ)
    (ht : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ Real.exp t) (A : Finset ℕ)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) (z : ℕ → ℝ) (hz : ∀ a ∈ A, z a = Real.log ((n : ℝ) / (2 * a))) :
    H (Real.exp t) ((n : ℝ) / 2) ≤ (∑ m ∈ w2Free n P A, (1 : ℝ) / m) +
      ∑ a ∈ A.filter (fun a : ℕ => Nat.Coprime a P ∧ t < z a),
        (1 / (a : ℝ)) * H (Real.exp t) (Real.exp (z a)) := by
  have h := w2_partition n hn P hP (Real.exp t) ht A hA1 hA2 h1
  have hpos : ∀ a ∈ A, (0 : ℝ) < (n : ℝ) / (2 * a) := by
    intro a ha
    have : (1 : ℝ) ≤ a := by exact_mod_cast (hA1 a ha).1
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hfil : A.filter (fun a : ℕ => Nat.Coprime a P ∧ Real.exp t < (n : ℝ) / (2 * a)) =
      A.filter (fun a : ℕ => Nat.Coprime a P ∧ t < z a) := by
    apply Finset.filter_congr
    intro a ha
    rw [hz a ha, ← Real.lt_log_iff_exp_lt (hpos a ha)]
  rw [hfil] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mem_filter] at ha
  rw [hz a ha.1, Real.exp_log (hpos a ha.1)]

end

end W2Partition


-- ===== copied from parts/WayTwoInduct.lean (t28) =====



/-- Right-endpoint sums of monotone sequences starting at `s` are `≤ J`. -/
def W2Sweep (f : ℝ → ℝ) (s J : ℝ) : Prop :=
  ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = s →
    ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ J

theorem w2_sweep_peel (f : ℝ → ℝ) {s r1 J : ℝ} (h : W2Sweep f s J) (hs : s ≤ r1) :
    W2Sweep f r1 (J - (r1 - s) * f r1) := by
  intro N r hr hr0
  have hmono : Monotone (fun j : ℕ => if j = 0 then s else r (j - 1)) := by
    apply monotone_nat_of_le_succ
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hr0, hs]
    · have : j ≠ 0 := by omega
      simp only [this, if_false, Nat.succ_ne_zero]
      have : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [this]
      exact hr (Nat.le_succ _)
  have := h (N + 1) _ hmono (by simp)
  rw [Finset.sum_range_succ'] at this
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_add, if_true] at this
  simp only [hr0] at this
  linarith

theorem w2_sweep_nonneg (f : ℝ → ℝ) {s J : ℝ} (h : W2Sweep f s J) : 0 ≤ J := by
  have := h 0 (fun _ => s) monotone_const rfl
  simpa using this

theorem w2_abel {ι : Type*} [DecidableEq ι] (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1))
    (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (m : ℝ) (hm : 0 ≤ m) (r ν : ι → ℝ) :
    ∀ (n : ℕ) (P : Finset ι), P.card = n → ∀ (s H J : ℝ), 1 ≤ s → (∀ a ∈ P, s ≤ r a) →
      (∀ a ∈ P, 0 ≤ ν a) → W2Sweep f s J →
      (∀ a ∈ P, ∑ b ∈ P.filter (fun b => r b ≤ r a), ν b ≤ H + m * (r a - s)) →
      ∀ a0 ∈ P, (∀ b ∈ P, r a0 ≤ r b) →
        ∑ a ∈ P, ν a * f (r a) ≤ f (r a0) * H + m * J := by
  intro n
  induction n with
  | zero =>
    intro P hP s H J _ _ _ _ _ a0 ha0
    simp [Finset.card_eq_zero.mp hP] at ha0
  | succ n ih =>
    intro P hP s H J hs1 hsr hν hsw hF a0 ha0 hmin
    set P' := P.erase a0 with hP'
    have hcard : P'.card = n := by
      rw [hP', Finset.card_erase_of_mem ha0, hP]; rfl
    have hr0 : s ≤ r a0 := hsr a0 ha0
    set H' := H + m * (r a0 - s) - ν a0 with hH'
    set J' := J - (r a0 - s) * f (r a0) with hJ'
    have hsw' : W2Sweep f (r a0) J' := w2_sweep_peel f hsw hr0
    have hJ'0 : 0 ≤ J' := w2_sweep_nonneg f hsw'
    have hf0a : 0 ≤ f (r a0) := hf0 _ (le_trans hs1 hr0)
    have hH'0 : 0 ≤ H' := by
      have h1 := hF a0 ha0
      have h2 : ν a0 ≤ ∑ b ∈ P.filter (fun b => r b ≤ r a0), ν b :=
        Finset.single_le_sum (f := ν) (fun b hb => hν b (Finset.mem_filter.mp hb).1)
          (Finset.mem_filter.mpr ⟨ha0, le_rfl⟩)
      rw [hH']; linarith
    have key : ∑ a ∈ P', ν a * f (r a) ≤ f (r a0) * H' + m * J' := by
      rcases P'.eq_empty_or_nonempty with he | hne
      · rw [he]
        simp only [Finset.sum_empty]
        have := mul_nonneg hf0a hH'0
        have := mul_nonneg hm hJ'0
        linarith
      · obtain ⟨a1, ha1, ha1min⟩ := Finset.exists_min_image P' r hne
        have ha1P : a1 ∈ P := Finset.mem_of_mem_erase ha1
        have := ih P' hcard (r a0) H' J' (le_trans hs1 hr0)
          (fun a ha => hmin a (Finset.mem_of_mem_erase ha))
          (fun a ha => hν a (Finset.mem_of_mem_erase ha)) hsw' ?_ a1 ha1 ha1min
        · have hle : f (r a1) ≤ f (r a0) :=
            hf (Set.mem_Ici.mpr (le_trans hs1 hr0))
              (Set.mem_Ici.mpr (le_trans hs1 (hsr a1 ha1P))) (hmin a1 ha1P)
          have := mul_le_mul_of_nonneg_right hle hH'0
          linarith
        · intro a ha
          have haP : a ∈ P := Finset.mem_of_mem_erase ha
          have hra : r a0 ≤ r a := hmin a haP
          have h1 := hF a haP
          have e1 : P'.filter (fun b => r b ≤ r a) = (P.filter (fun b => r b ≤ r a)).erase a0 := by
            rw [hP', Finset.filter_erase]
          have h0mem : a0 ∈ P.filter (fun b => r b ≤ r a) := Finset.mem_filter.mpr ⟨ha0, hra⟩
          have e2 := Finset.add_sum_erase _ ν h0mem
          rw [e1]
          rw [hH']
          linarith
    have e3 := Finset.add_sum_erase P (fun a => ν a * f (r a)) ha0
    rw [← e3]
    have : ν a0 * f (r a0) + (f (r a0) * H' + m * J') = f (r a0) * H + m * J := by
      rw [hH', hJ']; ring
    linarith

theorem w2_induct (L : Finset ℕ) (mu : ℕ → ℝ) (hmu : ∀ a ∈ L, 0 ≤ mu a) (z : ℕ → ℝ)
    (t0 w U c I C0 : ℝ) (ht0 : 0 < t0) (htw : t0 < w) (hU : 0 ≤ U) (hc : 0 < c)
    (hI0 : 0 ≤ I) (hI1 : I < 1) (hC0 : 0 ≤ C0)
    (f R : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1)) (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hf1 : f 1 ≤ 1)
    (hR : ∀ t, 0 ≤ R t)
    (hz : ∀ a ∈ L, z a < w)
    (hI : ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ I)
    (hstart : 1 + C0 ≤ w * U / (c * (1 - I)))
    (hstep : ∀ t, t0 ≤ t → t < w →
      (1 - ∑ a ∈ L.filter (fun a => t < z a), mu a) + R t ≤
        t * U / c + ∑ a ∈ L.filter (fun a => t < z a), mu a * f (z a / t) + C0 * f (w / t)) :
    (1 - ∑ a ∈ L.filter (fun a => t0 < z a), mu a) + R t0 / 2 ≤ t0 * U / (c * (1 - I)) := by
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  have key : ∀ n : ℕ, ∀ t : ℝ, t0 ≤ t → t < w → (L.filter (fun a => t < z a)).card = n →
      (1 - ∑ a ∈ L.filter (fun a => t < z a), mu a) + R t / 2 ≤ t * U / (c * (1 - I)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t ht htw' hn
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    set Lt := L.filter (fun a => t < z a) with hLt
    set m := t * U / (c * (1 - I)) with hm
    have hm0 : 0 ≤ m := by positivity
    set S := ∑ a ∈ Lt, mu a with hS
    -- induction hypothesis for the levels above t
    have hIH : ∀ a ∈ Lt, 1 - ∑ b ∈ L.filter (fun b => z a < z b), mu b
        ≤ z a * U / (c * (1 - I)) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hsub : L.filter (fun b => z a < z b) ⊂ Lt := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨a, ha, by simp⟩
        · intro b hb
          have hb' := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hb'.1, lt_trans ha'.2 hb'.2⟩
      have := ih _ (hn ▸ Finset.card_lt_card hsub) (z a) (le_trans ht ha'.2.le) (hz a ha'.1) rfl
      have := hR (z a)
      linarith
    -- the data for the abstract lemma
    let P : Finset (Option ℕ) := Finset.insertNone Lt
    let r : Option ℕ → ℝ := fun o => o.elim (w / t) (fun a => z a / t)
    let ν : Option ℕ → ℝ := fun o => o.elim C0 (fun a => mu a)
    have hLtL : ∀ a ∈ Lt, a ∈ L ∧ t < z a := fun a ha => Finset.mem_filter.mp ha
    have hnone : (none : Option ℕ) ∈ P := by simp [P]
    have hPmem : ∀ a ∈ Lt, (some a : Option ℕ) ∈ P := by
      intro a ha; simp [P, ha]
    have hr1 : ∀ o ∈ P, 1 ≤ r o := by
      intro o ho
      cases o with
      | none =>
        show 1 ≤ w / t
        rw [le_div_iff₀ htpos]; linarith
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        show 1 ≤ z a / t
        rw [le_div_iff₀ htpos]; linarith [(hLtL a ha).2]
    have hν : ∀ o ∈ P, 0 ≤ ν o := by
      intro o ho
      cases o with
      | none => exact hC0
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        exact hmu a (hLtL a ha).1
    have hPsum : ∀ g : Option ℕ → ℝ, ∑ o ∈ P, g o = g none + ∑ a ∈ Lt, g (some a) := by
      intro g; exact Finset.sum_insertNone _ _
    have hmw : m * (w / t) = w * U / (c * (1 - I)) := by
      rw [hm]; field_simp
    have hF : ∀ o ∈ P, ∑ b ∈ P.filter (fun b => r b ≤ r o), ν b ≤
        (m - (1 - S)) + m * (r o - 1) := by
      intro o ho
      cases o with
      | none =>
        have h1 : ∑ b ∈ P.filter (fun b => r b ≤ r none), ν b ≤ ∑ b ∈ P, ν b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b hb _ => hν b hb)
        rw [hPsum] at h1
        have h2 : ν none = C0 := rfl
        have h3 : r none = w / t := rfl
        have h4 : ∑ a ∈ Lt, ν (some a) = S := rfl
        rw [h2, h4] at h1
        have h5 : m * (r none - 1) = m * (w / t) - m := by rw [h3]; ring
        rw [h5]
        have : m * (w / t) = w * U / (c * (1 - I)) := hmw
        linarith
      | some a =>
        have ha : a ∈ Lt := by simpa [P] using ho
        have hat := hLtL a ha
        -- split S
        have hsplit : S = ∑ b ∈ L.filter (fun b => z a < z b), mu b +
            ∑ b ∈ L, (if t < z b ∧ z b ≤ z a then mu b else 0) := by
          rw [hS, hLt, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          by_cases h1 : t < z b <;> by_cases h2 : z a < z b <;> simp [h1, h2] <;> linarith
        have hfilt : ∑ b ∈ P.filter (fun b => r b ≤ r (some a)), ν b =
            ∑ b ∈ L, (if t < z b ∧ z b ≤ z a then mu b else 0) := by
          rw [Finset.sum_filter, hPsum]
          have hn0 : ¬ (r none ≤ r (some a)) := by
            show ¬ (w / t ≤ z a / t)
            rw [not_le]
            exact div_lt_div_of_pos_right (hz a hat.1) htpos
          rw [if_neg hn0, zero_add, hLt, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro b _
          by_cases h1 : t < z b
          · have : (r (some b) ≤ r (some a)) ↔ z b ≤ z a := by
              show z b / t ≤ z a / t ↔ _
              exact div_le_div_iff_of_pos_right htpos
            simp only [h1, if_true, this, true_and]
            rfl
          · simp [h1]
        rw [hfilt]
        have h5 := hIH a ha
        have h6 : r (some a) = z a / t := rfl
        have h7 : m * (z a / t) = z a * U / (c * (1 - I)) := by
          rw [hm]; field_simp
        rw [h6]
        have : m * (z a / t - 1) = z a * U / (c * (1 - I)) - m := by rw [mul_sub, h7]; ring
        rw [this]
        linarith
    have hsw : W2Sweep f 1 I := hI
    obtain ⟨a0, ha0, ha0min⟩ := Finset.exists_min_image P r ⟨none, hnone⟩
    have habel := w2_abel f hf hf0 m hm0 r ν _ P rfl 1 (m - (1 - S)) I le_rfl hr1 hν hsw
      (by intro o ho; have := hF o ho; linarith) a0 ha0 ha0min
    have hsumP : ∑ a ∈ P, ν a * f (r a) = C0 * f (w / t) + ∑ a ∈ Lt, mu a * f (z a / t) := by
      rw [hPsum]
      rfl
    rw [hsumP] at habel
    have hst := hstep t ht htw'
    have htU : t * U / c = (1 - I) * m := by
      rw [hm]; field_simp
    have hfa0 := hf0 _ (hr1 a0 ha0)
    have hfa1 : f (r a0) ≤ 1 :=
      le_trans (hf (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hr1 a0 ha0)) (hr1 a0 ha0)) hf1
    have hR0 := hR t
    set φ := f (r a0) with hφ
    set e := 1 - S with he
    have hmain : e + R t ≤ m + φ * (m - e) := by
      have : (1 - I) * m + (φ * (m - e) + m * I) = m + φ * (m - e) := by ring
      rw [htU] at hst
      linarith
    have hem : e ≤ m := by
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_nonneg hfa0 (sub_nonneg.mpr hcon.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hfa1) (sub_nonneg.mpr hem)]
  exact key _ t0 le_rfl htw rfl

/-- (I) with `I = ∫_{(1,∞)} f` for `f` antitone, nonnegative and integrable on `[1,∞)`. -/
theorem w2_rightsum_le_integral (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1))
    (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hint : MeasureTheory.IntegrableOn f (Set.Ici 1)) :
    ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
  intro N r hr hr0
  have hr1 : ∀ j, 1 ≤ r j := fun j => hr0 ▸ hr (Nat.zero_le j)
  have hII : ∀ j, IntervalIntegrable f MeasureTheory.volume (r j) (r (j + 1)) := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hr (Nat.le_succ j))]
    refine hint.mono_set ?_
    intro x hx
    exact Set.mem_Ici.mpr (le_trans (hr1 j) hx.1.le)
  have hterm : ∀ j ∈ Finset.range N,
      (r (j + 1) - r j) * f (r (j + 1)) ≤ ∫ x in (r j)..(r (j + 1)), f x := by
    intro j _
    have h1 : ∫ _ in (r j)..(r (j + 1)), f (r (j + 1)) = (r (j + 1) - r j) * f (r (j + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← h1]
    apply intervalIntegral.integral_mono_on (hr (Nat.le_succ j)) intervalIntegrable_const (hII j)
    intro x hx
    exact hf (Set.mem_Ici.mpr (le_trans (hr1 j) hx.1)) (Set.mem_Ici.mpr (hr1 (j + 1))) hx.2
  calc ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1))
      ≤ ∑ j ∈ Finset.range N, ∫ x in (r j)..(r (j + 1)), f x := Finset.sum_le_sum hterm
    _ = ∫ x in (r 0)..(r N), f x :=
        intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hII k)
    _ = ∫ x in Set.Ioc 1 (r N), f x := by
        rw [intervalIntegral.integral_of_le (hr (Nat.zero_le N)), hr0]
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
        apply MeasureTheory.setIntegral_mono_set (hint.mono_set Set.Ioi_subset_Ici_self)
        · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall (fun x hx => hf0 x (le_of_lt hx)))
        · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)


-- ===== new in t29: the closing theorems =====

theorem w2_rcF_nonneg (q P : ℕ) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t) (d t : ℕ) :
    0 ≤ rcF q P W d t := by
  unfold rcF
  exact Finset.sum_nonneg (fun j _ => div_nonneg (hW _ _) (Nat.cast_nonneg j))

namespace R5WayTwo
/-- `rho_t = ∏_{p ≤ e^t prime} (1 - 1/p)`. -/
noncomputable def w2rho (t : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- `D(z,t) = H_t(z)/(b rho_t) - 1`, `b = log 4`; `H_t(z) = H (exp t) (exp z)`
(`m ≥ 2`, `e^(z-b) < m ≤ e^z`, all primes of `m` `> e^t`). -/
noncomputable def w2D (z t : ℝ) : ℝ :=
  H (Real.exp t) (Real.exp z) / (Real.log 4 * w2rho t) - 1

end R5WayTwo
open R5WayTwo

/-- Small case: no windows.  `s U > eps + K/n` closes by the ledger with `L` empty. -/
theorem w2_close_small (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s eps K : ℚ)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : ∀ a ∈ A, 1 ≤ rcF q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ rcF q P W 1 (q * n / m))
    (hF : rcF q P W 1 (q * n) ≤ 1 + eps + K / n)
    (hU : eps + K / n < s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m) :
    ∑ a ∈ A, (1 : ℚ) / a < 1 := by
  have h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n →
      1 + (-1) - 0 * a / n ≤ rcF q P W 1 (q * n / a) := by
    intro a _ _
    have := w2_rcF_nonneg q P W hW 1 (q * n / a)
    simpa using this
  have := w2_ledger q P n hq W hW s (-1) 0 A hA1 hA2 h1 h2 h3 ∅ (Finset.empty_subset _)
    (by simp) (by simp)
  simp only [Finset.sum_empty, add_zero] at this
  linarith

theorem w2_close
    (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (s eps K : ℚ) (heps : 0 ≤ eps)
    (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1A : 1 ∉ A)
    -- table facts
    (h1 : ∀ a ∈ A, 1 ≤ rcF q P W (Nat.gcd a P) (q * n / a))
    (h2 : ∀ m : ℕ, n < 8 * m → 2 * m ≤ n → Nat.Coprime m P →
      s ≤ W 1 (q * n / m) ∧ 1 + s ≤ rcF q P W 1 (q * n / m))
    (h3 : ∀ a : ℕ, Nat.Coprime a P → a ≤ n → 1 + eps - K * a / n ≤ rcF q P W 1 (q * n / a))
    (hF : rcF q P W 1 (q * n) ≤ 1 + eps + K / n)
    -- what P and t0 must satisfy
    (hP : 0 < P) (hP6 : 6 ∣ P) (t0 : ℝ)
    (ht0P : ∀ p : ℕ, p.Prime → p ∣ P → (p : ℝ) ≤ Real.exp t0) (ht4 : 4 ≤ Real.exp t0)
    -- constants
    (c I C0 kappa : ℝ) (hc : 0 < c) (hI0 : 0 ≤ I) (hI1 : I < 1) (hC0 : 0 ≤ C0)
    (hkappa : 0 ≤ kappa)
    (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1)) (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hf1 : f 1 ≤ 1)
    (hI : ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ I)
    -- windows
    (hD : ∀ t, t0 < t → ∀ r, 1 ≤ r → w2D (r * t) t ≤ f r)
    (hD0 : ∀ r, 1 ≤ r → w2D (r * t0) t0 ≤ f r - kappa * Real.exp (-(t0 * (r - 1))))
    (hD2 : ∀ t, t0 ≤ t → ∀ r, 1 ≤ r → -C0 * f r ≤ w2D (r * t + Real.log 4) t)
    (hbr : ∀ t, t0 ≤ t → c / t ≤ Real.log 4 * w2rho t)
    -- start, numbers
    (U : ℝ) (hUdef : U = ∑ m ∈ w2Free n P A, (1 : ℝ) / m)
    (hstart : 1 + C0 ≤ Real.log ((n : ℝ) / 8) * U / (c * (1 - I)))
    (hKk : (K : ℝ) ≤ kappa * eps * Real.exp t0)
    (hKU : (K : ℝ) / n < ((s : ℝ) - t0 * eps / (c * (1 - I))) * U) :
    ∑ a ∈ A, (1 : ℝ) / a < 1 := by
  classical
  have ht0pos : 0 < t0 := by
    by_contra h
    push_neg at h
    have := Real.exp_le_one_iff.2 h
    linarith
  have hU0 : 0 ≤ U := by
    rw [hUdef]; exact Finset.sum_nonneg (fun m _ => by positivity)
  have h1I : 0 < 1 - I := by linarith
  have hcI : 0 < c * (1 - I) := mul_pos hc h1I
  by_cases hw : t0 < Real.log ((n : ℝ) / 8)
  · -- main case
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hw
        linarith
      · exact h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hexpw : Real.exp (Real.log ((n : ℝ) / 8)) = n / 8 := Real.exp_log (by positivity)
    have h32 : (32 : ℝ) < n := by
      have : Real.exp t0 < Real.exp (Real.log ((n : ℝ) / 8)) := Real.exp_lt_exp.2 hw
      rw [hexpw] at this
      linarith
    have hn16 : 16 ≤ n := by
      have : (16 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = Real.log ((n : ℝ) / 8) := ⟨_, rfl⟩
    rw [← hwdef] at hw hstart
    have hexpw' : Real.exp w = n / 8 := by rw [hwdef]; exact hexpw
    obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, ∀ a, z a = Real.log ((n : ℝ) / (2 * a)) := ⟨_, fun _ => rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : Finset ℕ, L = A.filter (fun a => Nat.Coprime a P ∧ t0 < z a) :=
      ⟨_, rfl⟩
    have hLmem : ∀ a ∈ L, a ∈ A ∧ Nat.Coprime a P ∧ t0 < z a := by
      intro a ha
      rw [hL, Finset.mem_filter] at ha
      exact ha
    have hLA : L ⊆ A := fun a ha => (hLmem a ha).1
    have hLP : ∀ a ∈ L, Nat.Coprime a P := fun a ha => (hLmem a ha).2.1
    have hapos : ∀ a ∈ A, (0 : ℝ) < a := by
      intro a ha
      have := (hA1 a ha).1
      exact_mod_cast (by omega : 0 < a)
    have hexpz : ∀ a ∈ A, Real.exp (z a) = n / (2 * a) := by
      intro a ha
      have := hapos a ha
      rw [hz a]
      exact Real.exp_log (by positivity)
    have ha4 : ∀ a ∈ L, 4 < a := by
      intro a ha
      obtain ⟨haA, hcop, _⟩ := hLmem a ha
      have ha1 := (hA1 a haA).1
      have hne : a ≠ 1 := fun h => h1A (h ▸ haA)
      by_contra hcon
      push_neg at hcon
      have h2P : 2 ∣ P := dvd_trans (by norm_num) hP6
      have h3P : 3 ∣ P := dvd_trans (by norm_num) hP6
      have hg := hcop.gcd_eq_one
      have : a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl
      · have := Nat.dvd_gcd (dvd_refl 2) h2P; rw [hg] at this; omega
      · have := Nat.dvd_gcd (dvd_refl 3) h3P; rw [hg] at this; omega
      · have := Nat.dvd_gcd (by norm_num : 2 ∣ 4) h2P; rw [hg] at this; omega
    have hL8 : ∀ a ∈ L, 8 * a ≤ n := by
      intro a ha
      obtain ⟨haA, _, hlt⟩ := hLmem a ha
      have hp := hapos a haA
      have h := Real.exp_lt_exp.2 hlt
      rw [hexpz a haA] at h
      have h' : 4 < (n : ℝ) / (2 * a) := lt_of_le_of_lt ht4 h
      rw [lt_div_iff₀ (by positivity)] at h'
      have : (8 * a : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hzw : ∀ a ∈ L, z a < w := by
      intro a ha
      have hp := hapos a (hLA ha)
      have h4 : (4 : ℝ) < a := by exact_mod_cast ha4 a ha
      rw [hz a, hwdef]
      apply Real.log_lt_log (by positivity)
      exact div_lt_div_of_pos_left hnR (by norm_num) (by linarith)
    -- the correction term
    obtain ⟨R, hRdef⟩ : ∃ R : ℝ → ℝ, ∀ t, R t =
        if t = t0 then kappa * ∑ a ∈ L, (1 / (a : ℝ)) * Real.exp (-(z a - t0)) else 0 :=
      ⟨_, fun _ => rfl⟩
    have hR : ∀ t, 0 ≤ R t := by
      intro t
      rw [hRdef]
      split_ifs
      · exact mul_nonneg hkappa (Finset.sum_nonneg (fun a _ => by positivity))
      · exact le_rfl
    -- the window for members
    have hDa : ∀ a ∈ L, ∀ t, t0 ≤ t → t < z a →
        w2D (z a) t ≤ f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0) := by
      intro a ha t ht hlt
      have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
      have hr : 1 ≤ z a / t := (one_le_div htpos).2 hlt.le
      have hzt : z a / t * t = z a := div_mul_cancel₀ _ htpos.ne'
      rcases eq_or_lt_of_le ht with h | h
      · subst h
        have := hD0 (z a / t0) hr
        rw [hzt] at this
        have e : -(t0 * (z a / t0 - 1)) = -(z a - t0) := by field_simp
        rw [e] at this
        simpa using this
      · have := hD t h (z a / t) hr
        rw [hzt] at this
        rw [if_neg (ne_of_gt h)]
        linarith
    have hstep : ∀ t, t0 ≤ t → t < w →
        (1 - ∑ a ∈ L.filter (fun a => t < z a), (fun a : ℕ => 1 / (a : ℝ)) a) + R t ≤
          t * U / c + ∑ a ∈ L.filter (fun a => t < z a),
            (fun a : ℕ => 1 / (a : ℝ)) a * f (z a / t) + C0 * f (w / t) := by
      intro t ht htw
      have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.log 4 * w2rho t := ⟨_, rfl⟩
      have hB' : c / t ≤ B := hB ▸ hbr t ht
      have hBpos : 0 < B := lt_of_lt_of_le (div_pos hc htpos) hB'
      have hBt : c ≤ B * t := (div_le_iff₀ htpos).1 hB'
      have hpart := w2_partition_exp n hn16 P hP t
        (fun p hp hpP => le_trans (ht0P p hp hpP) (Real.exp_le_exp.2 ht)) A hA1 hA2 h1A z
        (fun a _ => hz a)
      have hfil : A.filter (fun a => Nat.Coprime a P ∧ t < z a) = L.filter (fun a => t < z a) := by
        ext a
        rw [hL]
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hc', hlt⟩
          exact ⟨⟨ha, hc', lt_of_le_of_lt ht hlt⟩, hlt⟩
        · rintro ⟨⟨ha, hc', _⟩, hlt⟩
          exact ⟨ha, hc', hlt⟩
      rw [hfil, ← hUdef] at hpart
      -- lower bound for the left side
      have hn2 : (n : ℝ) / 2 = Real.exp (w + Real.log 4) := by
        rw [Real.exp_add, hexpw', Real.exp_log (by norm_num)]
        ring
      have hr1 : 1 ≤ w / t := (one_le_div htpos).2 htw.le
      have hD2' := hD2 t ht (w / t) hr1
      rw [div_mul_cancel₀ _ htpos.ne'] at hD2'
      unfold w2D at hD2'
      rw [← hB] at hD2'
      have hHlow : (1 - C0 * f (w / t)) * B ≤ H (Real.exp t) ((n : ℝ) / 2) := by
        rw [hn2]
        exact (le_div_iff₀ hBpos).1 (by linarith)
      -- upper bound for each member
      have hmem : ∀ a ∈ L.filter (fun a => t < z a),
          (1 / (a : ℝ)) * H (Real.exp t) (Real.exp (z a)) ≤
            B * ((1 / (a : ℝ)) * (1 + f (z a / t) -
              (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0))) := by
        intro a ha
        obtain ⟨haL, hlt⟩ := Finset.mem_filter.1 ha
        have hp := hapos a (hLA haL)
        have h := hDa a haL t ht hlt
        unfold w2D at h
        rw [← hB] at h
        have h' : H (Real.exp t) (Real.exp (z a)) ≤
            (1 + f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) * B :=
          (div_le_iff₀ hBpos).1 (by linarith)
        have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
        calc (1 / (a : ℝ)) * H (Real.exp t) (Real.exp (z a))
            ≤ (1 / (a : ℝ)) * ((1 + f (z a / t) -
              (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) * B) :=
              mul_le_mul_of_nonneg_left h' this
          _ = _ := by ring
      have hsum := Finset.sum_le_sum hmem
      rw [← Finset.mul_sum] at hsum
      have hRsum : ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) *
          (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0) = R t := by
        rw [hRdef]
        by_cases h : t = t0
        · subst h
          rw [Finset.filter_true_of_mem (fun a ha => (hLmem a ha).2.2)]
          simp only [if_true]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
        · simp [h]
      have hexp : ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) *
          (1 + f (z a / t) - (if t = t0 then kappa * Real.exp (-(z a - t0)) else 0)) =
          ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) +
          ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) * f (z a / t) - R t := by
        rw [← hRsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hexp] at hsum
      have hUB : U ≤ B * (t * U / c) := by
        have : B * (t * U / c) - U = U * (B * t - c) / c := by field_simp
        have h0 : 0 ≤ U * (B * t - c) / c :=
          div_nonneg (mul_nonneg hU0 (by linarith)) hc.le
        linarith
      simp only []
      set S1 := ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) with hS1
      set S2 := ∑ a ∈ L.filter (fun a => t < z a), (1 / (a : ℝ)) * f (z a / t) with hS2
      have hBY : B * ((1 - S1) + R t - (t * U / c + S2 + C0 * f (w / t))) ≤ 0 := by
        nlinarith
      by_contra hcon
      push_neg at hcon
      have := mul_pos hBpos (sub_pos.2 hcon)
      linarith
    have hind := w2_induct L (fun a : ℕ => 1 / (a : ℝ)) (fun a _ => by positivity) z t0 w U c I C0
      ht0pos hw hU0 hc hI0 hI1 hC0 f R hf hf0 hf1 hR hzw hI hstart hstep
    have hfilL : L.filter (fun a => t0 < z a) = L :=
      Finset.filter_true_of_mem (fun a ha => (hLmem a ha).2.2)
    rw [hfilL] at hind
    try simp only [] at hind
    have hRval : R t0 = 2 * kappa * Real.exp t0 * L.card / n := by
      rw [hRdef, if_pos rfl, Finset.mul_sum]
      have key : ∀ a ∈ L, kappa * ((1 / (a : ℝ)) * Real.exp (-(z a - t0))) =
          kappa * Real.exp t0 * 2 / n := by
        intro a ha
        have hp := hapos a (hLA ha)
        have e : Real.exp (-(z a - t0)) = Real.exp t0 * (2 * a / n) := by
          rw [show -(z a - t0) = t0 + -(z a) by ring, Real.exp_add, Real.exp_neg,
            hexpz a (hLA ha)]
          field_simp
        rw [e]
        field_simp
      rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
      ring
    -- the ledger
    have hled := w2_ledger q P n hq W hW s eps K A hA1 hA2 h1 h2 h3 L hLA hLP hL8
    have hled' : ((∑ a ∈ A, (1 : ℚ) / a + s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m +
        ∑ a ∈ L, (1 / (a : ℚ)) * (eps - K * a / n) : ℚ) : ℝ) ≤ ((1 + eps + K / n : ℚ) : ℝ) :=
      Rat.cast_le.2 (hled.trans hF)
    push_cast at hled'
    rw [← hUdef] at hled'
    have hLsum : ∑ a ∈ L, (1 / (a : ℝ)) * ((eps : ℝ) - (K : ℝ) * a / n) =
        eps * ∑ a ∈ L, (1 / (a : ℝ)) - K * L.card / n := by
      have key : ∀ a ∈ L, (1 / (a : ℝ)) * ((eps : ℝ) - (K : ℝ) * a / n) =
          eps * (1 / (a : ℝ)) - K / n := by
        intro a ha
        have hp := hapos a (hLA ha)
        field_simp
      rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
      ring
    rw [hLsum] at hled'
    -- arithmetic
    have e1 : ((s : ℝ) - t0 * eps / (c * (1 - I))) * U =
        s * U - eps * (t0 * U / (c * (1 - I))) := by ring
    rw [e1] at hKU
    have hcard : (0 : ℝ) ≤ L.card / n := by positivity
    have h4 : (eps : ℝ) * ((1 - ∑ a ∈ L, 1 / (a : ℝ)) + R t0 / 2) ≤
        eps * (t0 * U / (c * (1 - I))) :=
      mul_le_mul_of_nonneg_left hind (by exact_mod_cast heps)
    have h5 : (K : ℝ) * (L.card / n) ≤ kappa * eps * Real.exp t0 * (L.card / n) :=
      mul_le_mul_of_nonneg_right hKk hcard
    rw [hRval] at h4
    have h6 : (eps : ℝ) * (2 * kappa * Real.exp t0 * L.card / n / 2) =
        kappa * eps * Real.exp t0 * (L.card / n) := by ring
    have h7 : (K : ℝ) * L.card / n = K * (L.card / n) := by ring
    rw [h7] at hled'
    linarith
  · push_neg at hw
    have hY : 1 ≤ t0 * U / (c * (1 - I)) := by
      have h2 : Real.log ((n : ℝ) / 8) * U / (c * (1 - I)) ≤ t0 * U / (c * (1 - I)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hU0) hcI.le
      linarith
    have hUq : eps + K / n < s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m := by
      have : ((eps + K / n : ℚ) : ℝ) < ((s * ∑ m ∈ w2Free n P A, (1 : ℚ) / m : ℚ) : ℝ) := by
        push_cast
        rw [← hUdef]
        have e1 : ((s : ℝ) - t0 * eps / (c * (1 - I))) * U =
            s * U - eps * (t0 * U / (c * (1 - I))) := by ring
        rw [e1] at hKU
        have : (eps : ℝ) ≤ eps * (t0 * U / (c * (1 - I))) :=
          le_mul_of_one_le_right (by exact_mod_cast heps) hY
        linarith
      exact_mod_cast this
    have := w2_close_small q P n hq W hW s eps K A hA1 hA2 h1 h2 hF hUq
    have h' : ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.2 this
    push_cast at h'
    exact h'


/-! # Part 2: table 4b and the ledger of the small range (copied from parts/t4close/T4bClose.lean) -/

