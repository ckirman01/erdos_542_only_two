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
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import parts.R5Rc
import parts.R5ScanFrame
import parts.R5TailCheck
import parts.R5T3Frame
import parts.R5T3Sharp



/-!
# R5Cov3E (task t82, package P3 part 2), module `parts.r5p3b.R5Cov3E`   imports R5Rc, R5ScanFrame, R5TailCheck, R5T3Frame, R5T3Sharp (+ Mathlib)

Table 3, every t ≥ 6, divisors 6: `cov3_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 D t` (root, statement text of the old theorems of parts/covt3r/Cov3E.lean).
Per divisor: the scan of 6 ≤ t < N (`R5SF.scan`, K = 100000, S = 10^12 literal arguments, block values V of the old file) and the sharp tail t ≥ N through
`R5T3.tail3` (= `R5TC.tail_gen`); data lists, blocks and the intermediate `scan3_dD` / `all_dD` stand in namespace `R5Cov3E`.  The frame (data, Wq, Cov, cov_start,
cov_step, cov_final: `R5T3.*`) and the generic tail are NOT copied.
Wall time / peak RSS: 32.4 s wall, 3.88 GB peak RSS
-/

namespace R5Cov3E

open R5T3

/-! ## d = 6 : scan 6 ≤ t < 2511, tail from t ≥ 2511 -/

def Cl6 : List ℤ := [58484424, 16263648, 4291092, -19119834, -17593338, -207204, -33301680, 970380, -9738240, -49248, 303792, 0, -303792, 0, 2078304, -841248, -1237056, 0, 0, 242160, -242160, 947070, 390672, 0, 1265742, -2592036, 139680, 772776, 0, 188064, 1689336, -2014812, -67932, 0, 2297604, -2163816, 1218408, -1243332, 535536, 514200, -38856, -1838304, 2341140, -2248404, 851844, 344796, 340848, -1630224, 474336, -41952, 46020, 627804, 57228, -1163436, 0]

def Ml6 : List ℤ := [-423304560, -1519688520, 901129320, 394834860, 715399020, -43512840, -640836000, 203779800, 422541000, -10342080, 63796320, 0, -63796320, 0, 261366840, -1585080, -259781760, 0, 0, 50853600, -50853600, 198884700, 82041120, 0, 265805820, -544327560, 29332800, 162282960, 0, 39493440, 354760560, -423110520, -14265720, 0, 422961840, -454401360, 315400680, -261099720, 112462560, 107982000, -8159760, -386043840, 491639400, -472164840, 178887240, 72407160, 71578080, -342347040, 99610560, -8809920, 9664200, 131838840, 12017880, -244321560, 0]

def Bl6 : List ℤ := [8576653680, 7945980840, 4497869880, 2081082780, 1543702860, 1406747160, 3619576800, 811024200, 4028207400, 196499520, 600032160, 0, 600032160, 0, 844005960, 929302920, 1128314880, 0, 0, 648925200, 648925200, 740105100, 437552640, 0, 1751527260, 2855938680, 557323200, 1768319280, 0, 465333120, 2154010320, 2202890760, 271048680, 0, 1548328320, 2600927280, 2200017960, 1243501560, 467832960, 1225904400, 220313520, 2444944320, 1616718600, 1324600200, 1106821800, 1353867480, 453327840, 2168197920, 630866880, 298287360, 373476600, 1314963720, 275267160, 1266952680, 0]

def Rl6 : List ℤ := [95620810320, 77509663560, 43034533920, 7698150180, 5359525920, 13161234240, 25150431600, 2603311200, 23320546200, 1820206080, 3295177200, 0, 3295177200, 0, 2461150440, 4248919080, 4013150400, 0, 0, 5558414400, 5558414400, 2754259200, 2752596000, 0, 9778608000, 15838401600, 5162572800, 12999782880, 0, 3349483200, 11393625600, 12166358400, 2565803520, 0, 5987394000, 15064660800, 13621482000, 6522717600, 2564503200, 7076664000, 2007300960, 14798347200, 21298636800, 16507895040, 4783968000, 10435985280, 2743826400, 13123303200, 3818404800, 2618098560, 2813983200, 10435763520, 2808751680, 6288508800, 0]

def N6 : ℕ := 2511

theorem blk6_0 : R5SF.scan 1000000000000 Wq ends lo1 6 1500 6 0 = some 107185297365339902 := by decide +kernel
theorem blk6_1 : R5SF.scan 1000000000000 Wq ends lo1 6 1005 1506 107185297365339902 = some 106515137617367754 := by decide +kernel

theorem scan3_d6 : ∀ t, 6 ≤ t → t ≤ 2510 → 1 ≤ rcF 6 420 W3 6 t := by
  have c0 : Cov 6 5 0 := cov_start 6
  have c1 : Cov 6 1505 107185297365339902 := cov_step 6 _ _ 1500 _ c0 blk6_0
  have c2 : Cov 6 2510 106515137617367754 := cov_step 6 _ _ 1005 _ c1 blk6_1
  exact cov_final 6 _ _ 2510 (by decide) (by decide) (le_refl _) c2

theorem all_d6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 6 t := by
  intro t ht
  by_cases h : t < N6
  · exact scan3_d6 t ht (by unfold N6 at h; omega)
  · refine R5T3.tail3 6 (by decide) (by decide) Cl6 Ml6 Bl6 Rl6 N6 (by unfold N6; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N6; decide +kernel) t (by omega)

end R5Cov3E

theorem cov3_d6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 6 t :=
  R5Cov3E.all_d6
