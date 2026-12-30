module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

/-!
# R5Rc
-/

def rcw (q P n : ℕ) (W : ℕ → ℕ → ℚ) (m : ℕ) : ℚ := W (Nat.gcd m P) (q * n / m) / m

def rcF (q P : ℕ) (W : ℕ → ℕ → ℚ) (d t : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 (t / q), W (Nat.gcd (d * j) P) (t / j) / j

theorem rc_gcd_aux (a P j : ℕ) : Nat.gcd (Nat.gcd a P * j) P = Nat.gcd (a * j) P := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left a P) j)) (Nat.gcd_dvd_right _ _)
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h := gcd_mul_dvd_mul_gcd P a j
    have h2 : Nat.gcd P a * Nat.gcd P j ∣ Nat.gcd a P * j := by
      rw [Nat.gcd_comm P a]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
    rw [Nat.gcd_comm (a * j) P]
    exact dvd_trans h h2
