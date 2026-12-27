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
import parts.R5ChainFrame

/-!
# R5ChainCovA (task t98, package P4 part 1a), module `parts.r5p4a.R5ChainCovA`   imports R5Rc, R5TailCheck, R5T2Frame, R5ChainFrame (+ Mathlib)

Table 2 chain, tail t ≥ 19934, divisors 420 210 140 84 60 105: root `cov2t_dD : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 D t` (text of parts/chaint3/Cov2TA.lean).
Per divisor: the four certificate lists, five `R5TC.chkRange` and `R5TC.numOK` by `decide +kernel` (same numbers as the old file), closing call `R5TC.tail_gen`.
Lists and intermediate `all_dD` stand in namespace `R5ChainCovA`; the generic checker is R5TC.*, anI / hz2 / Dq_eq are R5Chain.* (R5ChainFrame).
Wall time / peak RSS: see R5P4aStatus.lean.
-/

namespace R5ChainCovA

open R5Chain

/-! ## d = 420 -/

def Cl420 : List ℤ := [6069840, 2330580, 0, -2100000, -2100000, 0, -3034920, 0, -1165500, 0, 0, 0, 0, 0, 76860, -76860, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31920, 0, -31920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl420 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem chk420_1 : R5TC.chkRange anI 420 Cl420 Ml420 Bl420 Rl420 11 6 = true := by decide +kernel

theorem chk420_2 : R5TC.chkRange anI 420 Cl420 Ml420 Bl420 Rl420 11 17 = true := by decide +kernel

theorem chk420_3 : R5TC.chkRange anI 420 Cl420 Ml420 Bl420 Rl420 11 28 = true := by decide +kernel

theorem chk420_4 : R5TC.chkRange anI 420 Cl420 Ml420 Bl420 Rl420 11 39 = true := by decide +kernel

theorem chk420_5 : R5TC.chkRange anI 420 Cl420 Ml420 Bl420 Rl420 11 50 = true := by decide +kernel

theorem num420 : R5TC.numOK 10000 Cl420 Bl420 Rl420 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d420 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 420 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 420 (hz2 420 (by decide) (by decide))
    (fun h k => Dq_eq h k 420) Cl420 Ml420 Bl420 Rl420 19934 (by omega)
    chk420_1 chk420_2 chk420_3 chk420_4 chk420_5 num420 t ht
/-! ## d = 210 -/

def Cl210 : List ℤ := [5664750, 2735670, 0, -2209620, -1990380, 0, -3034920, 0, -1165500, 0, 0, 0, 0, 0, 218820, -218820, 0, 0, 0, 0, 0, 36540, 0, 0, -36540, 0, 0, 0, 0, 0, 11550, 0, -11550, 0, 31920, 0, -31920, 0, 0, 0, 0, 0, 0, 0, 11130, -11130, 0, 0, 0, 0, 6300, -6300, 0, 0, 0]

def Ml210 : List ℤ := [-85068900, 85068900, 0, -23020200, 23020200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29811600, -29811600, 0, 0, 0, 0, 0, 7673400, 0, 0, -7673400, 0, 0, 0, 0, 0, 2425500, 0, -2425500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2337300, -2337300, 0, 0, 0, 0, 1323000, -1323000, 0, 0, 0]

def Bl210 : List ℤ := [85068900, 85068900, 0, 23020200, 23020200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29811600, 29811600, 0, 0, 0, 0, 0, 7673400, 0, 0, 7673400, 0, 0, 0, 0, 0, 2425500, 0, 2425500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2337300, 2337300, 0, 0, 0, 0, 1323000, 1323000, 0, 0, 0]

def Rl210 : List ℤ := [85068900, 85068900, 0, 23020200, 23020200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29811600, 29811600, 0, 0, 0, 0, 0, 7673400, 0, 0, 7673400, 0, 0, 0, 0, 0, 2425500, 0, 2425500, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2337300, 2337300, 0, 0, 0, 0, 1323000, 1323000, 0, 0, 0]

theorem chk210_1 : R5TC.chkRange anI 210 Cl210 Ml210 Bl210 Rl210 11 6 = true := by decide +kernel

theorem chk210_2 : R5TC.chkRange anI 210 Cl210 Ml210 Bl210 Rl210 11 17 = true := by decide +kernel

theorem chk210_3 : R5TC.chkRange anI 210 Cl210 Ml210 Bl210 Rl210 11 28 = true := by decide +kernel

theorem chk210_4 : R5TC.chkRange anI 210 Cl210 Ml210 Bl210 Rl210 11 39 = true := by decide +kernel

theorem chk210_5 : R5TC.chkRange anI 210 Cl210 Ml210 Bl210 Rl210 11 50 = true := by decide +kernel

theorem num210 : R5TC.numOK 10000 Cl210 Bl210 Rl210 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d210 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 210 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 210 (hz2 210 (by decide) (by decide))
    (fun h k => Dq_eq h k 210) Cl210 Ml210 Bl210 Rl210 19934 (by omega)
    chk210_1 chk210_2 chk210_3 chk210_4 chk210_5 num210 t ht
/-! ## d = 140 -/

def Cl140 : List ℤ := [6270040, 2130380, 0, -3297000, -903000, 0, -3135160, 0, -1065260, 0, 0, 0, 0, 0, 119140, -119140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44240, 0, -44240, 0, 0, 0, 0, 0, 0, 10640, 0, -10640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml140 : List ℤ := [42042000, -42042000, 0, -251370000, 251370000, 0, -21050400, 0, 21050400, 0, 0, 0, 0, 0, 8878800, -8878800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9290400, 0, -9290400, 0, 0, 0, 0, 0, 0, -4468800, 0, 4468800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl140 : List ℤ := [42042000, 42042000, 0, 251370000, 251370000, 0, 21050400, 0, 21050400, 0, 0, 0, 0, 0, 8878800, 8878800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9290400, 0, 9290400, 0, 0, 0, 0, 0, 0, 4468800, 0, 4468800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl140 : List ℤ := [42042000, 42042000, 0, 251370000, 251370000, 0, 21050400, 0, 21050400, 0, 0, 0, 0, 0, 8878800, 8878800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9290400, 0, 9290400, 0, 0, 0, 0, 0, 0, 4468800, 0, 4468800, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem chk140_1 : R5TC.chkRange anI 140 Cl140 Ml140 Bl140 Rl140 11 6 = true := by decide +kernel

theorem chk140_2 : R5TC.chkRange anI 140 Cl140 Ml140 Bl140 Rl140 11 17 = true := by decide +kernel

theorem chk140_3 : R5TC.chkRange anI 140 Cl140 Ml140 Bl140 Rl140 11 28 = true := by decide +kernel

theorem chk140_4 : R5TC.chkRange anI 140 Cl140 Ml140 Bl140 Rl140 11 39 = true := by decide +kernel

theorem chk140_5 : R5TC.chkRange anI 140 Cl140 Ml140 Bl140 Rl140 11 50 = true := by decide +kernel

theorem num140 : R5TC.numOK 10000 Cl140 Bl140 Rl140 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d140 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 140 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 140 (hz2 140 (by decide) (by decide))
    (fun h k => Dq_eq h k 140) Cl140 Ml140 Bl140 Rl140 19934 (by omega)
    chk140_1 chk140_2 chk140_3 chk140_4 chk140_5 num140 t ht
/-! ## d = 84 -/

def Cl84 : List ℤ := [7163184, 1237236, -1121904, -978096, -2100000, 0, -3581592, 0, -618828, 0, 561120, 0, -561120, 0, 15372, -15372, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62496, 0, -62496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml84 : List ℤ := [229602240, -229602240, -235599840, 235599840, 0, 0, -114801120, 0, 114801120, 0, 117835200, 0, -117835200, 0, -12912480, 12912480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6420960, 0, -6420960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl84 : List ℤ := [229602240, 229602240, 235599840, 235599840, 0, 0, 114801120, 0, 114801120, 0, 117835200, 0, 117835200, 0, 12912480, 12912480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6420960, 0, 6420960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl84 : List ℤ := [229602240, 229602240, 235599840, 235599840, 0, 0, 114801120, 0, 114801120, 0, 117835200, 0, 117835200, 0, 12912480, 12912480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6420960, 0, 6420960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem chk84_1 : R5TC.chkRange anI 84 Cl84 Ml84 Bl84 Rl84 11 6 = true := by decide +kernel

theorem chk84_2 : R5TC.chkRange anI 84 Cl84 Ml84 Bl84 Rl84 11 17 = true := by decide +kernel

theorem chk84_3 : R5TC.chkRange anI 84 Cl84 Ml84 Bl84 Rl84 11 28 = true := by decide +kernel

theorem chk84_4 : R5TC.chkRange anI 84 Cl84 Ml84 Bl84 Rl84 11 39 = true := by decide +kernel

theorem chk84_5 : R5TC.chkRange anI 84 Cl84 Ml84 Bl84 Rl84 11 50 = true := by decide +kernel

theorem num84 : R5TC.numOK 10000 Cl84 Bl84 Rl84 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d84 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 84 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 84 (hz2 84 (by decide) (by decide))
    (fun h k => Dq_eq h k 84) Cl84 Ml84 Bl84 Rl84 19934 (by omega)
    chk84_1 chk84_2 chk84_3 chk84_4 chk84_5 num84 t ht
/-! ## d = 60 -/

def Cl60 : List ℤ := [8067480, 332940, 0, -2339040, -1860960, 0, -4033920, 159480, -325980, 0, 0, 0, 0, 0, 10980, -10980, 0, 0, 0, 0, 0, 0, 79920, 0, -79920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11760, 0, -11760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Ml60 : List ℤ := [419504400, -419504400, 0, -50198400, 50198400, 0, -209790000, 33490800, 176299200, 0, 0, 0, 0, 0, -13834800, 13834800, 0, 0, 0, 0, 0, 0, 16783200, 0, -16783200, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4233600, 0, 4233600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Bl60 : List ℤ := [419504400, 419504400, 0, 50198400, 50198400, 0, 209790000, 33490800, 176299200, 0, 0, 0, 0, 0, 13834800, 13834800, 0, 0, 0, 0, 0, 0, 16783200, 0, 16783200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4233600, 0, 4233600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def Rl60 : List ℤ := [419504400, 419504400, 0, 50198400, 50198400, 0, 209790000, 33490800, 176299200, 0, 0, 0, 0, 0, 13834800, 13834800, 0, 0, 0, 0, 0, 0, 16783200, 0, 16783200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4233600, 0, 4233600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem chk60_1 : R5TC.chkRange anI 60 Cl60 Ml60 Bl60 Rl60 11 6 = true := by decide +kernel

theorem chk60_2 : R5TC.chkRange anI 60 Cl60 Ml60 Bl60 Rl60 11 17 = true := by decide +kernel

theorem chk60_3 : R5TC.chkRange anI 60 Cl60 Ml60 Bl60 Rl60 11 28 = true := by decide +kernel

theorem chk60_4 : R5TC.chkRange anI 60 Cl60 Ml60 Bl60 Rl60 11 39 = true := by decide +kernel

theorem chk60_5 : R5TC.chkRange anI 60 Cl60 Ml60 Bl60 Rl60 11 50 = true := by decide +kernel

theorem num60 : R5TC.numOK 10000 Cl60 Bl60 Rl60 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d60 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 60 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 60 (hz2 60 (by decide) (by decide))
    (fun h k => Dq_eq h k 60) Cl60 Ml60 Bl60 Rl60 19934 (by omega)
    chk60_1 chk60_2 chk60_3 chk60_4 chk60_5 num60 t ht
/-! ## d = 105 -/

def Cl105 : List ℤ := [4932585, 2417835, 774270, -1879080, -2020200, -24990, -2832480, 0, -1367940, 28770, -28770, 0, 0, 0, 459480, -444360, -15120, 0, 0, 0, 0, 18270, 0, 0, -18270, 0, 0, 0, 0, 0, 5775, 0, -5775, 0, 15960, 168000, -183960, 0, 0, 0, 215040, -215040, 0, 0, 5565, -5565, 0, 0, 0, 0, 3150, -3150, 0, 0, 0]

def Ml105 : List ℤ := [-238823550, 18323550, 162596700, 46393200, 16758000, -5247900, 42512400, 0, -42512400, 6041700, -6041700, 0, 0, 0, 80350200, -77175000, -3175200, 0, 0, 0, 0, 3836700, 0, 0, -3836700, 0, 0, 0, 0, 0, 1212750, 0, -1212750, 0, -3351600, 35280000, -31928400, 0, 0, 0, 45158400, -45158400, 0, 0, 1168650, -1168650, 0, 0, 0, 0, 661500, -661500, 0, 0, 0]

def Bl105 : List ℤ := [238823550, 151814250, 162596700, 92433600, 29282400, 5247900, 42512400, 0, 42512400, 6041700, 6041700, 0, 0, 0, 80350200, 77175000, 3175200, 0, 0, 0, 0, 11510100, 0, 0, 11510100, 0, 0, 0, 0, 0, 3638250, 0, 3638250, 0, 3351600, 35280000, 31928400, 0, 0, 0, 45158400, 45158400, 0, 0, 3505950, 3505950, 0, 0, 0, 0, 1984500, 1984500, 0, 0, 0]

def Rl105 : List ℤ := [238823550, 151814250, 162596700, 92433600, 29282400, 5247900, 42512400, 0, 42512400, 6041700, 6041700, 0, 0, 0, 80350200, 77175000, 3175200, 0, 0, 0, 0, 11510100, 0, 0, 11510100, 0, 0, 0, 0, 0, 3638250, 0, 3638250, 0, 3351600, 35280000, 31928400, 0, 0, 0, 45158400, 45158400, 0, 0, 3505950, 3505950, 0, 0, 0, 0, 1984500, 1984500, 0, 0, 0]

theorem chk105_1 : R5TC.chkRange anI 105 Cl105 Ml105 Bl105 Rl105 11 6 = true := by decide +kernel

theorem chk105_2 : R5TC.chkRange anI 105 Cl105 Ml105 Bl105 Rl105 11 17 = true := by decide +kernel

theorem chk105_3 : R5TC.chkRange anI 105 Cl105 Ml105 Bl105 Rl105 11 28 = true := by decide +kernel

theorem chk105_4 : R5TC.chkRange anI 105 Cl105 Ml105 Bl105 Rl105 11 39 = true := by decide +kernel

theorem chk105_5 : R5TC.chkRange anI 105 Cl105 Ml105 Bl105 Rl105 11 50 = true := by decide +kernel

theorem num105 : R5TC.numOK 10000 Cl105 Bl105 Rl105 19934 := by unfold R5TC.numOK; decide +kernel

theorem all_d105 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 105 t :=
  fun t ht => R5TC.tail_gen W2 10000 (by norm_num) anI 105 (hz2 105 (by decide) (by decide))
    (fun h k => Dq_eq h k 105) Cl105 Ml105 Bl105 Rl105 19934 (by omega)
    chk105_1 chk105_2 chk105_3 chk105_4 chk105_5 num105 t ht

end R5ChainCovA

theorem cov2t_d420 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 420 t := R5ChainCovA.all_d420

theorem cov2t_d210 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 210 t := R5ChainCovA.all_d210

theorem cov2t_d140 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 140 t := R5ChainCovA.all_d140

theorem cov2t_d84 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 84 t := R5ChainCovA.all_d84

theorem cov2t_d60 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 60 t := R5ChainCovA.all_d60

theorem cov2t_d105 : ∀ t, 19934 ≤ t → 1 ≤ rcF 6 420 W2 105 t := R5ChainCovA.all_d105
