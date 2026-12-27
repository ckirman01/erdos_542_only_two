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
import parts.R5Rc

/- R5ChainStep (pilot t77, P1), module parts.r5.R5ChainStep: text of ChainStepFix.lean; rcw, rcF, rc_gcd_aux (l.253-268) moved to parts/r5/R5Rc.lean (imported). Exports at root: rc_chain_step_gt', rc_chain_step_t', rc_chain_step_tM', rc_chain_step_all (statements unchanged). -/

/-!
# Repaired chain step: `hchain` with `1 ∉ B`  (rc_chain_step_t', rc_chain_step_gt', rc_chain_step_tM')

Everything is proved in Lean below; the file compiles alone (lemmas copied unchanged from
parts/RelaxedChainStep.lean: `rcD0`, `rcMult`, `rc_multiples_le`, `rc_lemma1`, `rc_lemma2`, `rcw`, `rcF`,
`rc_gcd_aux`, `rc_sum_eq_F`, `rc_mult_eq_F`; `rc_lemma5a` copied from RelaxedCover.lean).

## 1. The old premise is false (checked here: `rc_hchain_old_false`)

Old premise of `rc_chain_step`, `_gt`, `_t`, `_tM`:
    hchain : ∀ B, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < lcm a b) →
             (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, 1/a < 1.
For `n ≥ 1`, `T1 ≥ 1` take `B = {1}`: valid (no two different members), `1 ≤ T1`, sum `= 1`, not `< 1`.
So the old theorems are vacuous for every such (n, T1).  (`rc_hchain_old_false`.)

## 2. The repaired premise (the weakest repair that is right)

    hchain' : ∀ B, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < lcm a b) →
              1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, 1/a < 1.

and the conclusion of the first half also gets `1 ∉ B` (otherwise it is false for the same reason):

  (I)  ∀ B valid for n, 1 ∉ B → (∃ s ∈ B, s ≤ T2) → ∑ 1/a < 1        -- hchain' for T2, feeds the next row
  (II) n ≤ T2*T2 → ∀ B valid for n, (1 ∉ B → ∑ 1/a < 1) ∧ ∑ 1/a ≤ 1

(II) covers EVERY admissible A, with no extra hypothesis: if `1 ∈ A` then the lcm condition forces
`A = {1}` (`rc_lemma5a`: any other member `a ≤ n` has `lcm a 1 = a ≤ n`), and `S = 1 ≤ 1`.
If `1 ∉ A` the original argument gives `S < 1`.  So the claim `S ≤ 1` holds for every valid A with `n ≤ T2²`.

Why the original proof survives: it argues by contradiction about one set `B` with `∑ 1/a ≥ 1`.
Such a `B` with `1 ∈ B` is `{1}`, handled by `rc_lemma5a`; if `1 ∉ B` the premise `hchain'` gives
all members `> T1` exactly as before (`rc_lemma6'`).  Nothing else changes (coverage H2/H3 for `T1 < a ≤ n`).

## 3. Why `hchain'` is satisfiable

* `T1 = 0`: no member is `≤ 0`, so `hchain'` holds for every n (`rc_hchain_zero`).
* `n = 1` (any T1): `1 ∉ B` and `B ⊆ [1,1]` force `B = ∅`, sum 0 (`rc_hchain_one`).
* In general `hchain' (n, T1)` is the statement "valid sets without 1 having a member `≤ T1` have sum < 1",
  which is the true `claim` restricted to such sets; it is proved by the previous row (row1_all for T1 = 300)
  and then by this theorem for T1 -> T2 (row 2 gives T2 = 1000 for T1 = 300, row 3 T2 = 4200 for T1 = 1000).
  Nothing is circular: the chain starts from a row whose cost and coverage premises are proved scans.

## 4. Later joins that use it (open-tasks.md of the last run; each states hchain with `1 ∉ B`)

* old t75 (row1_all, n ≥ 50001, T1 = 300): its theorem IS `hchain'` for T1 = 300 at every n ≥ 50001
  (`1 ∉ A`, a member ≤ 300 → sum < 1); it should be proved by `rc_chain_step_t'` from T1 = 10 (C = 99808/100000,
  β = 979/1000), the first row starting from `hchain'` for T1 = 0 / small members, and `rc_lemma5b` (members
  coprime to 420, ≠ 1, are ≥ 11).
* old t58 (row2_full, 90001 ≤ n ≤ 10^6, T1 = 300, T2 = 1000, C = 99995/100000, β = 99/100): use
  `rc_chain_step_tM'` (M = 19933) with hchain' for T1 = 300 from row1_all; conclusion (II) gives
  `∑ ≤ 1` for all A and `< 1` without 1 (n ≤ 10^6 = T2²).  `1 ∈ A` needs no separate treatment any more.
* old t88 / old t67 step A (every n ≥ 1000001): conclusion (I) with T2 = 1000 (needs coverage t > 19933).
* old t67 step B (row 3, T1 = 1000, T2 = 4200, β = 951/1000, n ≤ 17640000 = 4200²): hchain' for T1 = 1000
  is conclusion (I) of step A; conclusion (II) with T2 = 4200 is the result.
Coverage hypotheses and `hgap`, `hF0`, `hF1`, `hFβ` are exactly those of RelaxedChainStep.lean: unchanged.
-/

def rcD0 (n P T : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => Nat.Coprime a P ∧ a * T ≤ n)

/-- the sum of `w m` over the multiples `m ≤ n` of `a`. -/
def rcMult (n a : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ m ∈ (Finset.Icc 1 n).filter (fun m => a ∣ m), w m

theorem rc_multiples_le (n : ℕ) (A : Finset ℕ)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m) :
    ∑ a ∈ A, rcMult n a w ≤ ∑ m ∈ Finset.Icc 1 n, w m := by
  unfold rcMult
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨a, _, ha⟩ := hm
      exact (Finset.mem_filter.1 ha).1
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

theorem rc_lemma1 (n T P : ℕ) (A : Finset ℕ)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (C β : ℚ)
    (H1 : ∑ m ∈ Finset.Icc 1 n, w m ≤ C)
    (H2 : ∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a w)
    (H3 : ∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a w) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ C + (1 - β) * ∑ a ∈ rcD0 n P T A, (1 : ℚ) / a := by
  have key : ∑ a ∈ A, (1 : ℚ) / a ≤
      ∑ a ∈ A, (rcMult n a w + if (Nat.Coprime a P ∧ a * T ≤ n) then (1 - β) * (1 / (a : ℚ)) else 0) := by
    apply Finset.sum_le_sum
    intro a ha
    by_cases h : (Nat.Coprime a P ∧ a * T ≤ n)
    · have := H3 a ha h
      rw [if_pos h]
      have e : (1 : ℚ) / a = β / a + (1 - β) * (1 / (a : ℚ)) := by ring
      linarith
    · have := H2 a ha h
      rw [if_neg h]
      linarith
  have e2 : ∑ a ∈ A, (rcMult n a w + if (Nat.Coprime a P ∧ a * T ≤ n) then (1 - β) * (1 / (a : ℚ)) else 0)
      = ∑ a ∈ A, rcMult n a w + (1 - β) * ∑ a ∈ rcD0 n P T A, (1 : ℚ) / a := by
    rw [Finset.sum_add_distrib, rcD0, ← Finset.sum_filter, Finset.mul_sum]
  have := rc_multiples_le n A hA2 w hw
  linarith

theorem rc_lemma2 (n T P : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m)
    (C β : ℚ) (hβ : β ≤ 1)
    (H1 : ∑ m ∈ Finset.Icc 1 n, w m ≤ C)
    (H2 : ∀ a ∈ A, ¬ (Nat.Coprime a P ∧ a * T ≤ n) → (1 : ℚ) / a ≤ rcMult n a w)
    (H3 : ∀ a ∈ A, (Nat.Coprime a P ∧ a * T ≤ n) → β / a ≤ rcMult n a w)
    (a0 : ℕ) (ha0 : 1 ≤ a0) (hgap : (1 - β) / a0 < 1 - C)
    (hD0 : ∀ a ∈ rcD0 n P T A, a0 ≤ a)
    (hsum : 1 ≤ ∑ a ∈ A, (1 : ℚ) / a) :
    (∀ s ∈ A, T < s) ∧ T * T < n := by
  have L1 := rc_lemma1 n T P A hA2 w hw C β H1 H2 H3
  have hpos : (0 : ℚ) < a0 := by exact_mod_cast ha0
  -- D0 has two different members
  have two : ∃ a ∈ rcD0 n P T A, ∃ b ∈ rcD0 n P T A, a ≠ b := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ a ∈ rcD0 n P T A, (1 : ℚ) / a ≤ 1 / a0 := by
      by_cases hne : (rcD0 n P T A).Nonempty
      · obtain ⟨x, hx⟩ := hne
        have : rcD0 n P T A = {x} := by
          ext y
          simp only [Finset.mem_singleton]
          exact ⟨fun hy => hcon y hy x hx, fun hy => hy ▸ hx⟩
        rw [this, Finset.sum_singleton]
        have := hD0 x hx
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast this)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
        positivity
    have h1 : (1 - β) * ∑ a ∈ rcD0 n P T A, (1 : ℚ) / a ≤ (1 - β) * (1 / a0) :=
      mul_le_mul_of_nonneg_left hle (by linarith)
    have : (1 - β) * (1 / (a0 : ℚ)) = (1 - β) / a0 := by ring
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := two
  have hall : ∀ s ∈ A, T < s := by
    intro s hs
    by_contra hsT
    push Not at hsT
    obtain ⟨c, hc, hcs⟩ : ∃ c ∈ rcD0 n P T A, c ≠ s := by
      by_cases h : a = s
      · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨hcA, _, hcT⟩ := Finset.mem_filter.1 hc
    have hs1 := (hA1 s hs).1
    have hl : Nat.lcm c s ≤ c * s := Nat.le_of_dvd (by have := (hA1 c hcA).1; positivity)
      (Nat.lcm_dvd_mul c s)
    have := hA2 c hcA s hs hcs
    have : c * s ≤ c * T := Nat.mul_le_mul_left c hsT
    omega
  refine ⟨hall, ?_⟩
  obtain ⟨haA, _, haT⟩ := Finset.mem_filter.1 ha
  have h1 := hall a haA
  have h2 := (hA1 a haA).1
  rcases Nat.eq_zero_or_pos T with h0 | h0
  · subst h0
    have := (hA1 a haA).2
    omega
  · have : T * T < a * T := Nat.mul_lt_mul_of_pos_right h1 h0
    omega


/-- Lemma 5a (copy of RelaxedCover.lean): a valid set containing `1` is `{1}`, with sum `1`. -/
theorem rc_lemma5a (n : ℕ) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h1 : 1 ∈ A) :
    A = {1} ∧ ∑ a ∈ A, (1 : ℚ) / a = 1 := by
  have hA : A = {1} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hne
      have := hA2 a ha 1 h1 hne
      rw [Nat.lcm_one_right] at this
      have := (hA1 a ha).2
      omega
    · intro h; exact h ▸ h1
  refine ⟨hA, ?_⟩
  rw [hA]; simp

/-- The OLD chain premise is false for `n ≥ 1`, `T1 ≥ 1` (`B = {1}`). -/
theorem rc_hchain_old_false (n T1 : ℕ) (hn : 1 ≤ n) (hT : 1 ≤ T1) :
    ¬ (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1) := by
  intro h
  have := h {1} (by simpa using hn) (by simp) ⟨1, by simp, hT⟩
  simp at this

/-- The repaired premise holds for `T1 = 0`, for every `n`. -/
theorem rc_hchain_zero (n : ℕ) :
    ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ 0) → ∑ a ∈ B, (1 : ℚ) / a < 1 := by
  intro B hB1 _ _ ⟨s, hs, hs0⟩
  have := (hB1 s hs).1
  omega

/-- The repaired premise holds for `n = 1`, every `T1`. -/
theorem rc_hchain_one (T1 : ℕ) :
    ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ 1) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → 1 < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1 := by
  intro B hB1 _ h1 _
  have : B = ∅ := by
    ext a
    simp only [Finset.notMem_empty, iff_false]
    intro ha
    have := hB1 a ha
    have : a = 1 := by omega
    exact h1 (this ▸ ha)
  simp [this]

/-- Lemma 6 (chain of rows), repaired: members of a valid set without `1` with sum `≥ 1` are `> T1`. -/
theorem rc_lemma6' (n T1 : ℕ) (A : Finset ℕ)
    (hchain : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1)
    (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)
    (h1 : 1 ∉ A) (hsum : 1 ≤ ∑ a ∈ A, (1 : ℚ) / a) (T P : ℕ) :
    ∀ a ∈ rcD0 n P T A, T1 + 1 ≤ a := by
  intro a ha
  obtain ⟨haA, _⟩ := Finset.mem_filter.1 ha
  by_contra h
  have := hchain A hA1 hA2 h1 ⟨a, haA, by omega⟩
  linarith

/-! ## The table version

`W d t` is a table (first argument `gcd m P`, second argument `⌊q n / m⌋`; the preprint has `q = 6`).
`rcw q P n W m = W (gcd m P) (q * n / m) / m`, `rcF q P W d t = ∑_{j ∈ [1, t/q]} W (gcd (d j) P) (t / j) / j`.
-/

theorem rc_sum_eq_F (q P n : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) :
    ∑ m ∈ Finset.Icc 1 n, rcw q P n W m = rcF q P W 1 (q * n) := by
  unfold rcF rcw
  rw [Nat.mul_div_cancel_left n hq]
  simp only [one_mul]

theorem rc_mult_eq_F (q P n a : ℕ) (hq : 1 ≤ q) (ha : 1 ≤ a) (W : ℕ → ℕ → ℚ) :
    rcMult n a (rcw q P n W) = rcF q P W (Nat.gcd a P) (q * n / a) / a := by
  have hfil : (Finset.Icc 1 n).filter (fun m => a ∣ m) = (Finset.Icc 1 (n / a)).image (fun j => a * j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · rw [Nat.le_div_iff_mul_le (by omega)]
        linarith [mul_comm a k]
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (by omega)] at h2
      refine ⟨⟨?_, ?_⟩, dvd_mul_right a k⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · linarith [mul_comm a k]
  have hdiv : q * n / a / q = n / a := by
    rw [Nat.div_div_eq_div_mul, mul_comm a q, Nat.mul_div_mul_left _ _ (by omega)]
  unfold rcMult rcF
  rw [hfil, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h), hdiv,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  unfold rcw
  rw [rc_gcd_aux, ← Nat.div_div_eq_div_mul]
  push_cast
  rw [div_div, mul_comm (a : ℚ) (j : ℚ)]


/-- Repaired chain step, coverage only for members `a > T1`.  `hchain` and the conclusion exclude `1`;
part (II) covers every valid set (`1 ∈ B` gives `{1}`, sum `1`). -/
theorem rc_chain_step_gt' (n T1 T2 P : ℕ) (w : ℕ → ℚ) (hw : ∀ m, 0 ≤ w m) (C β : ℚ) (hβ : β ≤ 1)
    (H1 : ∑ m ∈ Finset.Icc 1 n, w m ≤ C)
    (H2 : ∀ a, T1 < a → a ≤ n → ¬ (Nat.Coprime a P ∧ a * T2 ≤ n) → (1 : ℚ) / a ≤ rcMult n a w)
    (H3 : ∀ a, T1 < a → a ≤ n → (Nat.Coprime a P ∧ a * T2 ≤ n) → β / a ≤ rcMult n a w)
    (hgap : (1 - β) / ((T1 + 1 : ℕ) : ℚ) < 1 - C)
    (hchain : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1) :
    (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T2) → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧
    (n ≤ T2 * T2 → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (1 ∉ B → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧ ∑ a ∈ B, (1 : ℚ) / a ≤ 1) := by
  have key : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → 1 ≤ ∑ a ∈ B, (1 : ℚ) / a →
      (∀ s ∈ B, T2 < s) ∧ T2 * T2 < n := by
    intro B hB1 hB2 h1 h
    have hgt : ∀ a ∈ B, T1 < a := by
      intro a ha
      by_contra hle
      have := hchain B hB1 hB2 h1 ⟨a, ha, by omega⟩
      linarith
    exact rc_lemma2 n T2 P B hB1 hB2 w hw C β hβ H1
      (fun a ha => H2 a (hgt a ha) (hB1 a ha).2) (fun a ha => H3 a (hgt a ha) (hB1 a ha).2)
      (T1 + 1) (by omega) hgap (rc_lemma6' n T1 B hchain hB1 hB2 h1 h T2 P) h
  constructor
  · intro B hB1 hB2 h1 hs
    by_contra h
    push Not at h
    obtain ⟨s, hsB, hsT⟩ := hs
    have := (key B hB1 hB2 h1 h).1 s hsB
    omega
  · intro hn B hB1 hB2
    by_cases h1 : 1 ∈ B
    · have := (rc_lemma5a n B hB1 hB2 h1).2
      exact ⟨fun h => absurd h1 h, this.le⟩
    · have hlt : ∑ a ∈ B, (1 : ℚ) / a < 1 := by
        by_contra h
        push Not at h
        have := (key B hB1 hB2 h1 h).2
        omega
      exact ⟨fun _ => hlt, hlt.le⟩

/-- Repaired table form, coverage in terms of the scan variable `t = ⌊q n / a⌋ ≤ ⌊q n / (T1+1)⌋`. -/
theorem rc_chain_step_t' (q P n T1 T2 : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (C β : ℚ) (hβ : β ≤ 1)
    (hF0 : rcF q P W 1 (q * n) ≤ C)
    (hF1 : ∀ d t, d ∣ P → q ≤ t → t ≤ q * n / (T1 + 1) → (d = 1 → t < q * T2) →
      1 ≤ rcF q P W d t)
    (hFβ : ∀ t, q * T2 ≤ t → t ≤ q * n / (T1 + 1) → β ≤ rcF q P W 1 t)
    (hgap : (1 - β) / ((T1 + 1 : ℕ) : ℚ) < 1 - C)
    (hchain : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1) :
    (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T2) → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧
    (n ≤ T2 * T2 → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (1 ∉ B → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧ ∑ a ∈ B, (1 : ℚ) / a ≤ 1) := by
  refine rc_chain_step_gt' n T1 T2 P (rcw q P n W)
    (fun m => div_nonneg (hW _ _) (Nat.cast_nonneg m)) C β hβ
    (by rw [rc_sum_eq_F q P n hq]; exact hF0) ?_ ?_ hgap hchain
  · intro a hTa han hnot
    have ha : 1 ≤ a := by omega
    rw [rc_mult_eq_F q P n a hq ha]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha
    have hq1 : q ≤ q * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left q han
    have hq2 : q * n / a ≤ q * n / (T1 + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hd1 : Nat.gcd a P = 1 → q * n / a < q * T2 := by
      intro hg
      have hc : Nat.Coprime a P := hg
      have hlt : n < a * T2 := by
        by_contra hh
        exact hnot ⟨hc, by omega⟩
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc q * n < q * (a * T2) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = q * T2 * a := by ring
    have := hF1 (Nat.gcd a P) (q * n / a) (Nat.gcd_dvd_right a P) hq1 hq2 hd1
    exact div_le_div_of_nonneg_right this hpos.le
  · rintro a hTa han ⟨hc, haT⟩
    have ha : 1 ≤ a := by omega
    rw [rc_mult_eq_F q P n a hq ha, Nat.Coprime.gcd_eq_one hc]
    have hpos : (0 : ℚ) < a := by exact_mod_cast ha
    have h1 : q * T2 ≤ q * n / a := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc q * T2 * a = q * (a * T2) := by ring
        _ ≤ q * n := Nat.mul_le_mul_left q haT
    have hq2 : q * n / a ≤ q * n / (T1 + 1) := Nat.div_le_div_left (by omega) (by omega)
    have := hFβ (q * n / a) h1 hq2
    exact div_le_div_of_nonneg_right this hpos.le

/-- `rc_chain_step_t'` with the scan range `t ≤ M` for any `M ≥ q n / (T1+1)` (one scan for all `n ≤ N`). -/
theorem rc_chain_step_tM' (q P n T1 T2 M : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (C β : ℚ) (hβ : β ≤ 1) (hM : q * n / (T1 + 1) ≤ M)
    (hF0 : rcF q P W 1 (q * n) ≤ C)
    (hF1 : ∀ d t, d ∣ P → q ≤ t → t ≤ M → (d = 1 → t < q * T2) → 1 ≤ rcF q P W d t)
    (hFβ : ∀ t, q * T2 ≤ t → t ≤ M → β ≤ rcF q P W 1 t)
    (hgap : (1 - β) / ((T1 + 1 : ℕ) : ℚ) < 1 - C)
    (hchain : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1) :
    (∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T2) → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧
    (n ≤ T2 * T2 → ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      (1 ∉ B → ∑ a ∈ B, (1 : ℚ) / a < 1) ∧ ∑ a ∈ B, (1 : ℚ) / a ≤ 1) :=
  rc_chain_step_t' q P n T1 T2 hq W hW C β hβ hF0
    (fun d t hd h1 h2 h3 => hF1 d t hd h1 (le_trans h2 hM) h3)
    (fun t h1 h2 => hFβ t h1 (le_trans h2 hM)) hgap hchain

/-- Corollary for all admissible `A`, no extra hypothesis on `A`: `1 ∈ A` gives `A = {1}`, sum `1`. -/
theorem rc_chain_step_all (q P n T1 T2 M : ℕ) (hq : 1 ≤ q) (W : ℕ → ℕ → ℚ) (hW : ∀ d t, 0 ≤ W d t)
    (C β : ℚ) (hβ : β ≤ 1) (hM : q * n / (T1 + 1) ≤ M)
    (hF0 : rcF q P W 1 (q * n) ≤ C)
    (hF1 : ∀ d t, d ∣ P → q ≤ t → t ≤ M → (d = 1 → t < q * T2) → 1 ≤ rcF q P W d t)
    (hFβ : ∀ t, q * T2 ≤ t → t ≤ M → β ≤ rcF q P W 1 t)
    (hgap : (1 - β) / ((T1 + 1 : ℕ) : ℚ) < 1 - C)
    (hchain : ∀ B : Finset ℕ, (∀ a ∈ B, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ B, ∀ b ∈ B, a ≠ b → n < Nat.lcm a b) →
      1 ∉ B → (∃ s ∈ B, s ≤ T1) → ∑ a ∈ B, (1 : ℚ) / a < 1)
    (hn : n ≤ T2 * T2) (A : Finset ℕ) (hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hA2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 :=
  ((rc_chain_step_tM' q P n T1 T2 M hq W hW C β hβ hM hF0 hF1 hFβ hgap hchain).2 hn A hA1 hA2).2
