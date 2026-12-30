module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.GCD.Basic
public import parts.R5Rc
public import parts.R5TailCheck
public import parts.R5T2Frame

@[expose] public section

/-!
# R5ChainFrame
-/

namespace R5Chain

theorem hz2 (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) : ∀ k s, 60 ≤ s → W2 (Nat.gcd (d * k) 420) s = 0 := by
  intro k s hs
  have hg : Nat.gcd (d * k) 420 ≠ 1 := by
    intro h
    have : d ∣ Nat.gcd (d * k) 420 := Nat.dvd_gcd (Dvd.intro k rfl) hd
    rw [h] at this
    exact hd1 (Nat.dvd_one.1 this)
  unfold W2
  rw [R5T2.rt2W_big _ _ hg hs]; simp

def anI (d h k : ℕ) : ℤ :=
  (rt2W (Nat.gcd (d * k) 420) h : ℤ) - (if 6 < h then (rt2W (Nat.gcd (d * k) 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (h k d : ℕ) : R5TC.Dq 6 420 W2 d h k = (anI d h k : ℚ) / 10000 := by
  unfold R5TC.Dq anI W2
  split_ifs <;> push_cast <;> ring

end R5Chain
