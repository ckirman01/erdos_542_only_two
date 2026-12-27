import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.GCD.Basic
import parts.R5Rc
import parts.R5TailCheck
import parts.R5T2Frame

/-!
# R5ChainFrame (task t98, package P4 part 1a), module `parts.r5p4a.R5ChainFrame`
Imports: Mathlib, `parts.r5.R5Rc`, `parts.r5tc.R5TailCheck` (R5TC), `parts.r5p2a.R5T2Frame` (table 2 data, `rt2W`, `W2`, `R5T2.rt2W_big`).

FRAME OF THE TABLE 2 CHAIN TAIL (t ≥ 19934).  The old text of parts/chaint3/Cov2TA.lean l.135-1215 (sharp tail, period loops, `chk1`, `chkRange`, `tail_gen`, ...) is
`R5TC.*` of R5TailCheck; the table 2 data and `W2` are R5T2Frame's.  What stays table-specific is this file (namespace `R5Chain`, no root names, so no clash with
the root `hz2` / `Dq_eq` of R5T2CostTail / R5SharpTailB when a join imports them together):
  `R5Chain.hz2  (d) (hd : d ∣ 420) (hd1 : d ≠ 1) : ∀ k s, 60 ≤ s → W2 (Nat.gcd (d * k) 420) s = 0`
  `R5Chain.anI  (d h k : ℕ) : ℤ`           the integer step of table 2 (read by the kernel loops `R5TC.chk1 / chkRange / numOK`)
  `R5Chain.Dq_eq (h k d) : R5TC.Dq 6 420 W2 d h k = (anI d h k : ℚ) / 10000`
Leaf recipe (R5ChainCovA..D): `open R5Chain`; `theorem chkD_i : R5TC.chkRange anI D ClD MlD BlD RlD 11 s = true := by decide +kernel` (s = 6 17 28 39 50),
`numD : R5TC.numOK 10000 ClD BlD RlD 19934`, `R5TC.tail_gen W2 10000 (by norm_num) anI D (hz2 D ..) (fun h k => Dq_eq h k D) ClD MlD BlD RlD 19934 (by omega) ..`.
Wall time / peak RSS: see R5P4aStatus.lean.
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
