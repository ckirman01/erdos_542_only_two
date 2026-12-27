import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import parts.R5FinalGlue

/-- Erdős problem 542, the conjecture of Erdős, Schinzel and Szekeres: if `A ⊆ {1, …, n}`, any two different members
of `A` have a least common multiple greater than `n`, and the sum of `1/a` over `A` is greater than 1, then `A` is
`{2, 3, 5}` or `{3, 4, 5, 7, 11}`. -/
theorem erdos_542_only_two (n : ℕ) (A : Finset ℕ) (h1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (h2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → n < Nat.lcm a b) (h3 : 1 < ∑ a ∈ A, (1 : ℚ) / a) :
    A = {2, 3, 5} ∨ A = {3, 4, 5, 7, 11} :=
  claim_final n A h1 h2 h3

#print axioms erdos_542_only_two
