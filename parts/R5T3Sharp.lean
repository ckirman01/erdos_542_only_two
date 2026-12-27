import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import parts.R5Rc
import parts.R5ScanFrame
import parts.R5TailCheck
import parts.R5T3Frame

/-!
# R5T3Sharp (task t81, package P3 part 1), module `parts.r5p3a.R5T3Sharp`   imports R5Rc, R5ScanFrame, R5TailCheck, R5T3Frame

SHARP TAIL OF TABLE 3.  The generic part (odd_series .. sharp_tail_rcF, mloop cloop, chk1 chkRange chkRange_sound chk1_hyps, Lk lgQ, cq mq Bq Rq E1q E2q numOK,
tail_gen) is NOT copied: it is `R5TC.*` of `parts/r5tc/R5TailCheck.lean` (t87).  What differs for table 3 stays here (namespace `R5T3`):
  `R5T3.hz3 d hd hd1 : ∀ k s, 60 ≤ s → W3 (Nat.gcd (d * k) 420) s = 0`        (old Cov3A `hz3`)
  `R5T3.anI d h k : ℤ`                                                         (the integer step read by the kernel loops; old `anI`)
  `R5T3.Dq_eq d hd hd1 h k : R5TC.Dq 6 420 W3 d h k = (anI d h k : ℚ) / 100000`   (old `Dq_eq`, `Dq` now `R5TC.Dq`)
  `R5T3.tail3` = `R5TC.tail_gen W3 100000 (by norm_num) anI d ..` with hz3 / Dq_eq filled in (what every tail leaf Cov3A..E, Tail3D2..7 calls):
     tail3 d hd hd1 Cl Ml Bl Rl N hN c1 c2 c3 c4 c5 hnum : ∀ t, N ≤ t → 1 ≤ rcF 6 420 W3 d t
     with c_i : R5TC.chkRange anI d Cl Ml Bl Rl 11 {6,17,28,39,50} = true (by decide +kernel),  hnum : R5TC.numOK 100000 Cl Bl Rl N
     (by unfold R5TC.numOK; decide +kernel),  hN : 240 ≤ N.
-/

namespace R5T3


theorem hz3 (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) : ∀ k s, 60 ≤ s → W3 (Nat.gcd (d * k) 420) s = 0 := by
  intro k s hs
  have hg : Nat.gcd (d * k) 420 ≠ 1 := by
    intro h
    have : d ∣ Nat.gcd (d * k) 420 := Nat.dvd_gcd (Dvd.intro k rfl) hd
    rw [h] at this
    exact hd1 (Nat.dvd_one.1 this)
  unfold W3
  rw [R5T3.rt3W_big _ _ hg hs]; simp

def anI (d h k : ℕ) : ℤ :=
  (Wq (Nat.gcd (d * k) 420) h : ℤ) - (if 6 < h then (Wq (Nat.gcd (d * k) 420) (h - 1) : ℤ) else 0)

theorem Dq_eq (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (h k : ℕ) :
    R5TC.Dq 6 420 W3 d h k = (anI d h k : ℚ) / 100000 := by
  have hg : Nat.gcd (d * k) 420 ≠ 1 := by
    intro h
    have : d ∣ Nat.gcd (d * k) 420 := Nat.dvd_gcd (Dvd.intro k rfl) hd
    rw [h] at this
    exact hd1 (Nat.dvd_one.1 this)
  have hm := R5T3.mem_divs _ (Nat.gcd_dvd_right (d * k) 420)
  unfold R5TC.Dq anI W3
  rw [← R5T3.Wq_eq_W _ hm hg, ← R5T3.Wq_eq_W _ hm hg]
  split_ifs <;> push_cast <;> ring

/-- the tail of table 3 for one divisor `d > 1` of 420: `R5TC.tail_gen` with the table 3 data filled in -/
theorem tail3 (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (Cl Ml Bl Rl : List ℤ) (N : ℕ) (hN : 240 ≤ N)
    (c1 : R5TC.chkRange anI d Cl Ml Bl Rl 11 6 = true) (c2 : R5TC.chkRange anI d Cl Ml Bl Rl 11 17 = true)
    (c3 : R5TC.chkRange anI d Cl Ml Bl Rl 11 28 = true) (c4 : R5TC.chkRange anI d Cl Ml Bl Rl 11 39 = true)
    (c5 : R5TC.chkRange anI d Cl Ml Bl Rl 11 50 = true) (hnum : R5TC.numOK 100000 Cl Bl Rl N) :
    ∀ t, N ≤ t → 1 ≤ rcF 6 420 W3 d t :=
  R5TC.tail_gen W3 100000 (by norm_num) anI d (hz3 d hd hd1) (fun h k => Dq_eq d hd hd1 h k)
    Cl Ml Bl Rl N hN c1 c2 c3 c4 c5 hnum

end R5T3
