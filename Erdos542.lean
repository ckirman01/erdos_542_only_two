module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import parts.R5FinalGlue

@[expose] public section

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- The statement of `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/542.lean`. -/
theorem erdos_542.variants.only_two :
    ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → 1 < ∑ a ∈ A, (1 : ℝ) / a →
      A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} := by
  intro n A ⟨hsub, hpair⟩ hsum
  refine claim_final n A (fun a ha => Finset.mem_Icc.mp (hsub ha))
    (fun a ha b hb hne => hpair ha hb hne) ?_
  have h : ((1 : ℚ) : ℝ) < ((∑ a ∈ A, (1 : ℚ) / a : ℚ) : ℝ) := by push_cast; exact hsum
  exact Rat.cast_lt.mp h

end Erdos542

