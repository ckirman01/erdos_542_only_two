import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# R5ClaimDefs (task t75): the shared predicate of the body of `claim`  (module `parts.R5ClaimDefs`)

Module of the MANY-FILE TREE (plan: header of parts/R5Final.lean).  Imports Mathlib only; no unproved goal.
Every tree module that talks about "a valid set" imports this file and does NOT define `ValidSet` itself
(the 82 old files define it 6 times: SmallAll, RangeExt .. RangeExt5, ClaimTo90000).

* `ValidSet n A`       : members in [1, n] and two different members have lcm > n  (text of the old `ValidSet`, root name).
* `ClaimAt n`          : the body of `claim` at ONE n: every valid set with sum 1/a > 1 is {2,3,5} or {3,4,5,7,11}.
* `claim_of_claimAt`   : `(forall n, ClaimAt n)` gives the full text of `claim` of public/Challenge.lean (by `Iff.rfl`-style unfolding).
* `claimAt_of_le_one`  : a bound `sum <= 1` for every valid set at `n` gives `ClaimAt n`.
* `claimAt_of_one_mem` : `1 ∈ A` forces `sum <= 1` (A = {1}); used by the joins that treat `1 ∈ A` separately.
* `claimAt_split`      : three ranges (n <= N1, N1 < n <= N2, N2 < n) in the literal statement forms of the range theorems
                         (`claim_to_..`: `forall n A, n <= N -> members -> lcm -> 1 < sum -> A = .. ∨ A = ..`) give `ClaimAt n` for all n.
Measured (task t75): `lean` on this file, wall 2 s (Mathlib import included), peak RSS about 1.9 GB.
-/

/-- the old `ValidSet` (members in `[1, n]`, pairwise lcm `> n`). -/
def ValidSet (n : ℕ) (A : Finset ℕ) : Prop :=
  (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b)

/-- the body of `claim` at one `n`. -/
def ClaimAt (n : ℕ) : Prop :=
  ∀ A : Finset ℕ, ValidSet n A → 1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}

theorem claim_of_claimAt (h : ∀ n, ClaimAt n) :
    ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  fun n A h1 h2 hs => h n A ⟨h1, h2⟩ hs

theorem claimAt_of_le_one {n : ℕ} (h : ∀ A : Finset ℕ, ValidSet n A → ∑ a ∈ A, (1 : ℚ) / a ≤ 1) :
    ClaimAt n :=
  fun A hA hs => absurd hs (not_lt.2 (h A hA))

theorem claimAt_of_one_mem {n : ℕ} {A : Finset ℕ} (hA : ValidSet n A) (h1 : 1 ∈ A) :
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  have hsub : A ⊆ {1} := by
    intro b hb
    by_contra hne
    have hne' : b ≠ 1 := by simpa using hne
    have := hA.2 1 h1 b hb (Ne.symm hne')
    rw [Nat.lcm_one_left] at this
    exact absurd (hA.1 b hb).2 (not_le.2 this)
  calc ∑ a ∈ A, (1 : ℚ) / a ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℚ) / a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = 1 := by simp

/-- three ranges, each in the literal statement form of the range theorems of the tree. -/
theorem claimAt_split (N1 N2 : ℕ)
    (hLow : ∀ (n : ℕ) (A : Finset ℕ), n ≤ N1 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11})
    (hMid : ∀ (n : ℕ) (A : Finset ℕ), N1 + 1 ≤ n → n ≤ N2 → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11})
    (hTail : ∀ (n : ℕ) (A : Finset ℕ), N2 < n → (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) →
      1 < ∑ a ∈ A, (1 : ℚ) / a → A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11}) (n : ℕ) : ClaimAt n := by
  intro A hA hs
  by_cases c1 : n ≤ N1
  · exact hLow n A c1 hA.1 hA.2 hs
  by_cases c2 : n ≤ N2
  · exact hMid n A (by omega) c2 hA.1 hA.2 hs
  exact hTail n A (by omega) hA.1 hA.2 hs
