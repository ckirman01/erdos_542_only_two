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
# R5Cov3A (task t82, package P3 part 2), module `parts.r5p3b.R5Cov3A`   imports R5Rc, R5ScanFrame, R5TailCheck, R5T3Frame, R5T3Sharp (+ Mathlib)

Table 3, every t ≥ 6, divisors 420 210 140 84 60: `cov3_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 D t` (root, statement text of the old theorems of parts/covt3r/Cov3A.lean).
Per divisor: the scan of 6 ≤ t < N (`R5SF.scan`, K = 100000, S = 10^12 literal arguments, block values V of the old file) and the sharp tail t ≥ N through
`R5T3.tail3` (= `R5TC.tail_gen`); data lists, blocks and the intermediate `scan3_dD` / `all_dD` stand in namespace `R5Cov3A`.  The frame (data, Wq, Cov, cov_start,
cov_step, cov_final: `R5T3.*`) and the generic tail are NOT copied.
Wall time / peak RSS: 108.4 s wall, 3.52 GB peak RSS
-/

namespace R5Cov3A

open R5T3

/-! ## d = 420 : scan 6 ≤ t < 240, tail from t ≥ 240 -/

def Cl420 : List ℤ := [60500160, 23500260, 0, -21000000, -21000000, 0, -30250080, 0, -11750340, 0, 0, 0, 0, 0, 833700, -833700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283500, 0, -283500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def N420 : ℕ := 240

theorem blk420_0 : R5SF.scan 1000000000000 Wq ends lo1 420 234 6 0 = some 111954247910968962 := by decide +kernel

theorem scan3_d420 : ∀ t, 6 ≤ t → t ≤ 239 → 1 ≤ rcF 6 420 W3 420 t := by
  have c0 : Cov 420 5 0 := cov_start 420
  have c1 : Cov 420 239 111954247910968962 := cov_step 420 _ _ 234 _ c0 blk420_0
  exact cov_final 420 _ _ 239 (by decide) (by decide) (le_refl _) c1

theorem all_d420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 420 t := by
  intro t ht
  by_cases h : t < N420
  · exact scan3_d420 t ht (by unfold N420 at h; omega)
  · refine R5T3.tail3 420 (by decide) (by decide) Cl420 Ml420 Bl420 Rl420 N420 (by unfold N420; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N420; decide +kernel) t (by omega)

/-! ## d = 210 : scan 6 ≤ t < 240, tail from t ≥ 240 -/

def Cl210 : List ℤ := [56229600, 27770820, 0, -22434510, -19565490, 0, -30250080, 0, -11750340, 0, 0, 0, 0, 0, 2257080, -2257080, 0, 0, 0, 0, 0, 478170, 0, 0, -478170, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283500, 0, -283500, 0, 0, 0, 0, 0, 0, 0, 98700, -98700, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml210 : List ℤ := [-896817600, 896817600, 0, -301247100, 301247100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 298909800, -298909800, 0, 0, 0, 0, 0, 100415700, 0, 0, -100415700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20727000, -20727000, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl210 : List ℤ := [896817600, 896817600, 0, 301247100, 301247100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 298909800, 298909800, 0, 0, 0, 0, 0, 100415700, 0, 0, 100415700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20727000, 20727000, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl210 : List ℤ := [896817600, 896817600, 0, 301247100, 301247100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 298909800, 298909800, 0, 0, 0, 0, 0, 100415700, 0, 0, 100415700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20727000, 20727000, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def N210 : ℕ := 240

theorem blk210_0 : R5SF.scan 1000000000000 Wq ends lo1 210 234 6 0 = some 110028921820482867 := by decide +kernel

theorem scan3_d210 : ∀ t, 6 ≤ t → t ≤ 239 → 1 ≤ rcF 6 420 W3 210 t := by
  have c0 : Cov 210 5 0 := cov_start 210
  have c1 : Cov 210 239 110028921820482867 := cov_step 210 _ _ 234 _ c0 blk210_0
  exact cov_final 210 _ _ 239 (by decide) (by decide) (le_refl _) c1

theorem all_d210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 210 t := by
  intro t ht
  by_cases h : t < N210
  · exact scan3_d210 t ht (by unfold N210 at h; omega)
  · refine R5T3.tail3 210 (by decide) (by decide) Cl210 Ml210 Bl210 Rl210 N210 (by unfold N210; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N210; decide +kernel) t (by omega)

/-! ## d = 140 : scan 6 ≤ t < 248, tail from t ≥ 248 -/

def Cl140 : List ℤ := [62633480, 21366940, 0, -31422440, -10577560, 0, -31316880, 0, -10683540, 0, 0, 0, 0, 0, 833700, -833700, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283500, 0, -283500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml140 : List ℤ := [447997200, -447997200, 0, -2188712400, 2188712400, 0, -224028000, 0, 224028000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl140 : List ℤ := [447997200, 447997200, 0, 2188712400, 2188712400, 0, 224028000, 0, 224028000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl140 : List ℤ := [447997200, 447997200, 0, 2188712400, 2188712400, 0, 224028000, 0, 224028000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def N140 : ℕ := 248

theorem blk140_0 : R5SF.scan 1000000000000 Wq ends lo1 140 242 6 0 = some 110880125414234405 := by decide +kernel

theorem scan3_d140 : ∀ t, 6 ≤ t → t ≤ 247 → 1 ≤ rcF 6 420 W3 140 t := by
  have c0 : Cov 140 5 0 := cov_start 140
  have c1 : Cov 140 247 110880125414234405 := cov_step 140 _ _ 242 _ c0 blk140_0
  exact cov_final 140 _ _ 247 (by decide) (by decide) (le_refl _) c1

theorem all_d140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 140 t := by
  intro t ht
  by_cases h : t < N140
  · exact scan3_d140 t ht (by unfold N140 at h; omega)
  · refine R5T3.tail3 140 (by decide) (by decide) Cl140 Ml140 Bl140 Rl140 N140 (by unfold N140; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N140; decide +kernel) t (by omega)

/-! ## d = 84 : scan 6 ≤ t < 240, tail from t ≥ 240 -/

def Cl84 : List ℤ := [79300368, 4700052, -3204768, -17795232, -21000000, 0, -39650352, 0, -2350068, 0, 1602384, 0, -1602384, 0, 166740, -166740, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 616812, 0, -616812, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml84 : List ℤ := [3948043680, -3948043680, -673001280, 673001280, 0, 0, -1974057120, 0, 1974057120, 0, 336500640, 0, -336500640, 0, -140061600, 140061600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69995520, 0, -69995520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl84 : List ℤ := [3948043680, 3948043680, 673001280, 673001280, 0, 0, 1974057120, 0, 1974057120, 0, 336500640, 0, 336500640, 0, 140061600, 140061600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69995520, 0, 69995520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl84 : List ℤ := [3948043680, 3948043680, 673001280, 673001280, 0, 0, 1974057120, 0, 1974057120, 0, 336500640, 0, 336500640, 0, 140061600, 140061600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 69995520, 0, 69995520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def N84 : ℕ := 240

theorem blk84_0 : R5SF.scan 1000000000000 Wq ends lo1 84 234 6 0 = some 114218973557353873 := by decide +kernel

theorem scan3_d84 : ∀ t, 6 ≤ t → t ≤ 239 → 1 ≤ rcF 6 420 W3 84 t := by
  have c0 : Cov 84 5 0 := cov_start 84
  have c1 : Cov 84 239 114218973557353873 := cov_step 84 _ _ 234 _ c0 blk84_0
  exact cov_final 84 _ _ 239 (by decide) (by decide) (le_refl _) c1

theorem all_d84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 84 t := by
  intro t ht
  by_cases h : t < N84
  · exact scan3_d84 t ht (by unfold N84 at h; omega)
  · refine R5T3.tail3 84 (by decide) (by decide) Cl84 Ml84 Bl84 Rl84 N84 (by unfold N84; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N84; decide +kernel) t (by omega)

/-! ## d = 60 : scan 6 ≤ t < 240, tail from t ≥ 240 -/

def Cl60 : List ℤ := [67832280, 16168140, 0, -22200240, -19799760, 0, -33916320, 799920, -8884020, 0, 0, 0, 0, 0, 119100, -119100, 0, 0, 0, 0, 0, 0, 400320, 0, -400320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 373860, 0, -373860, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml60 : List ℤ := [1539745200, -1539745200, 0, -252050400, 252050400, 0, -769910400, 167983200, 601927200, 0, 0, 0, 0, 0, -150066000, 150066000, 0, 0, 0, 0, 0, 0, 84067200, 0, -84067200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18975600, 0, -18975600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl60 : List ℤ := [1539745200, 1539745200, 0, 252050400, 252050400, 0, 769910400, 167983200, 601927200, 0, 0, 0, 0, 0, 150066000, 150066000, 0, 0, 0, 0, 0, 0, 84067200, 0, 84067200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18975600, 0, 18975600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl60 : List ℤ := [1539745200, 1539745200, 0, 252050400, 252050400, 0, 769910400, 167983200, 601927200, 0, 0, 0, 0, 0, 150066000, 150066000, 0, 0, 0, 0, 0, 0, 84067200, 0, 84067200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18975600, 0, 18975600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def N60 : ℕ := 240

theorem blk60_0 : R5SF.scan 1000000000000 Wq ends lo1 60 234 6 0 = some 112888821054638956 := by decide +kernel

theorem scan3_d60 : ∀ t, 6 ≤ t → t ≤ 239 → 1 ≤ rcF 6 420 W3 60 t := by
  have c0 : Cov 60 5 0 := cov_start 60
  have c1 : Cov 60 239 112888821054638956 := cov_step 60 _ _ 234 _ c0 blk60_0
  exact cov_final 60 _ _ 239 (by decide) (by decide) (le_refl _) c1

theorem all_d60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 60 t := by
  intro t ht
  by_cases h : t < N60
  · exact scan3_d60 t ht (by unfold N60 at h; omega)
  · refine R5T3.tail3 60 (by decide) (by decide) Cl60 Ml60 Bl60 Rl60 N60 (by unfold N60; omega)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel)
      (by unfold R5TC.numOK N60; decide +kernel) t (by omega)

end R5Cov3A

theorem cov3_d420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 420 t :=
  R5Cov3A.all_d420

theorem cov3_d210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 210 t :=
  R5Cov3A.all_d210

theorem cov3_d140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 140 t :=
  R5Cov3A.all_d140

theorem cov3_d84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 84 t :=
  R5Cov3A.all_d84

theorem cov3_d60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W3 60 t :=
  R5Cov3A.all_d60
