module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Erdős problem 542: only two sets have a sum greater than 1

Let `A` be a set of whole numbers from 1 to `n`, where any two different members have a least common
multiple greater than `n`. If the sum of `1/a` over `A` is greater than 1, then `A` is `{2, 3, 5}` or
`{3, 4, 5, 7, 11}`. This is the conjecture of Erdős, Schinzel and Szekeres. There is no other hypothesis.
-/

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- For every `n`, an `A` as above with `∑ 1/a > 1` is `{2, 3, 5}` or `{3, 4, 5, 7, 11}`.
The definition and the statement are those of `google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/542.lean`. -/
theorem erdos_542.variants.only_two :
    ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → 1 < ∑ a ∈ A, (1 : ℝ) / a →
      A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  sorry

end Erdos542
