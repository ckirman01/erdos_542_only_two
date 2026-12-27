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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import parts.R5T1Frame
import parts.R5T1Sharp

/- R5T1CovSmall (pilot t77, package P1), module parts.r5.R5T1CovSmall.  Text of the old file parts/RelaxedCovSmall.lean; declarations shared with other old files moved to the frame modules (imported); helpers live in `namespace R5T1CovSmall`, the exports stand at root after `end R5T1CovSmall` with the old statement text (proof: the namespaced theorem).  -/

namespace R5T1CovSmall
/-!
# Row 1 coverage scans for d = 2, 3, 4, 5, 6 (and d = 1 up to 40000) (t80)

Self-contained (no imports between parts/): copies from parts/RelaxedScan.lean (table, `Fn`, jump scan,
`scan_sound`, `rcF_eq_Fn`) and from parts/RelaxedTail.lean (`tail_final`, the data of `tailD_1 .. tailD_6`).
Nothing unfinished, no native evaluation, no option changes, kernel checks only (`decide +kernel`).

PROVED (exact names; `rcF`, `Wq` as in RelaxedScan.lean, so they are the premises of `row1_a'`):
 * `cov_2 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 2 t`   (scan 6 ≤ t < 11451, tail `tailD_2` from 11451: NO upper limit)
 * `cov_3 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 3 t`   (scan t < 12126, tail from 12126: no upper limit)
 * `cov_4 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 4 t`   (scan t < 721, tail from 721: no upper limit)
 * `cov_5 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 5 t`   (scan t < 16017, tail from 16017: no upper limit)
 * `cov_6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 6 t`   (scan t < 1684, tail from 1684: no upper limit)
 * d = 1: `cov_1a : ∀ t, 6 ≤ t → t < 1800 → 1 ≤ rcF 6 420 Wq 1 t` and
         `cov_1b : ∀ t, 1800 ≤ t → t ≤ 40000 → 979/1000 ≤ rcF 6 420 Wq 1 t` (premises hF3a, hF3b of `row1_a'`
   need t ≤ 49090; planner-39 shortened the scan to 40000; t > 40000 is left to parts/RelaxedSharpTail.lean).
   Also `tailD_1 : ∀ t, 88570 ≤ t → 979/1000 ≤ Fn Wp 1 t` (copied tail, d = 1, t ≥ 88570).
 LEFT: d = 1 for 40000 < t < 88570 (sharper tail by another task).  All other d | 420 are in RelaxedScan.lean
 (d = 420, 210, 140, 105, 84) or still to do (70, 60, 42, 35, 30, 28, 21, 20, 15, 14, 12, 10, 7), same generator.

SPEED-UP (one pass): the scan of RelaxedScan.lean made two passes (`posT`, `negT`) over the 55 divisibility tests.
Here `stepV2` has ONE pass: `tT = posT + MM - negT` (offset MM = 2^60 so the Nat subtraction is exact, since
`W ≤ 1048575`), `stepV2_eq : stepV2 = stepV` (pure Nat, `sumR_tT`), so `scan_sound` is unchanged except for the
extra hypothesis `Wp_le`.  Measured (profiler, loaded machine): 3000 steps of d = 3 took 23 s instead of 34 s
(about 1.45 times faster).  Skipping t without divisor in the support was NOT done (for d = 1 almost every t has a
divisor in the support, and the divisibility tests, not the number of t, are the cost).
A `cond (Nat.beq ..)` version of `tT` was tried: the check died with exit=137 (memory).
Blocks of at most 1500 steps (one `decide +kernel` theorem each); the end value of a block is the start of the next.

CHECK TIME (loaded 2-core host, whole file alone, exit=0, nothing unfinished): 5 min 26 s.  Parts: base + tail data
d = 1..6 about 55 s; d = 2..6 scans (41969 steps) about 170 s (file with d = 2..6 only: 3 min 44 s);
d = 1 scan (39995 steps, t = 6 .. 40000) about 100 s.  By d (steps, approx. seconds at 4 ms/step):
d = 1 (39995, 100 s), 2 (11445, 45 s), 3 (12120, 48 s), 4 (715, 3 s), 5 (16011, 64 s), 6 (1678, 7 s).
Repeat checks vary up to 4 times on a shared host (one file took 68 s and 275 s).
-/








/-! ## Glue: the table as a `ℚ`-valued weight, the scan hypotheses, the conclusions -/




/-! ## The concrete table, packed

`BIG` holds the rows `W g 0 .. W g 63` (20-bit digits, 1280 bits per row, row `r + 1` for the `r`-th divisor);
`IDX` maps `g` to its row (5 bits at position `5 g`; 0 = the empty row 0).  Generated from `tableRanges`;
`Wp_eq` checks `Wp g s = W g s` for all 24 divisors.  Only `Nat.shiftRight`/`Nat.land` are used, which the
kernel evaluates with GMP. -/




/-! ## STEP 3: the jump scan (generic soundness)

`Fn W d t` is `rcF 6 420 Wq d t` for the numerator table `W g s` (over 100000), as a sum over
`j < t / 6`.  `F(t+1) - F(t)` is a sum over the step ends `h ∈ [6, 60]` with `h ∣ t + 1`
(`Fn_succ`).  The scan keeps `V ≤ 10^17 * F(t)` in ℕ: positive jumps rounded down, negative jumps
rounded up, truncated subtraction (sound since `F ≥ 0`). -/






/-! the Nat side -/































open Finset

















/-! ## Machinery for concrete data: lists, running sums in `ℤ`, rational lower bound -/















theorem tailD_1 : ∀ t, 88570 ≤ t → (979 : ℚ) / 1000 ≤ Fn Wp 1 t :=
  tail_final 1 54 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] [65982210, 79176456, 75571608, 39698166, 15293280, 12099732, 20514748, 31902876, 42985740, 35587064, 42663672, 29564664, 34764576, 34061358, 25258242, 23482826, 19037762, 8339736, 25093880, 24544566, 10811304, 18209532, 20993204, 3280920, 15948360, 10933545, 10728375, 14446872, 11859412, 5125160, 13879240, 12630180, 11107596, 12981564, 18492366, 21096726, 20209028, 15885844, 13998534, 15013992, 12777396, 4258308, 17504616, 11313780, 12085432, 13523212, 15604786, 13283160, 15572972, 13617020, 13647228, 14846160, 13563548, 9851124] [42606680, 56933142, 54458334, 27431960, 16219790, 12836490, 24794012, 36312474, 50895712, 41040718, 47746914, 35064558, 37637348, 36727984, 29149616, 22890012, 19184200, 8636880, 26016256, 25270140, 11326128, 20586824, 21950316, 3396180, 17802540, 12215330, 12007282, 15054228, 12246200, 5279380, 16670120, 14783556, 12808628, 13711236, 19813108, 22308328, 20811952, 16289756, 14809080, 16403184, 13224848, 4357164, 18702864, 12086340, 14089334, 14481404, 16493832, 13949040, 16324428, 14414640, 14267204, 15531460, 14419572, 10709412] 979 1000 88570 (by decide) 420 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_2 : ∀ t, 11451 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 2 t :=
  tail_final 2 53 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60] [22907862, 32164482, 34424278, 15838250, 5008018, 5157306, 3015858, 12638562, 16562768, 8561166, 10214754, 4713390, 16298734, 15368620, 12151144, 11204340, 9455070, 4030704, 5097840, 7429990, 5148240, 7622262, 9956372, 1582830, 7359282, 4860568, 4906734, 7248294, 5648832, 2447352, 4613226, 4487100, 4360320, 6540234, 9434854, 10500024, 9955782, 7758516, 6584324, 6872754, 5300968, 2079792, 5952260, 5337600, 4398992, 6564992, 7464746, 7070696, 7423638, 6578862, 6965352, 6854768, 3850700] [19592148, 27159720, 29811110, 11805640, 5393276, 5534592, 3618102, 13371144, 19270306, 8698340, 10497900, 4781700, 19095218, 17996570, 14067248, 11132478, 9592100, 4318440, 5607624, 7856112, 5663064, 8048306, 10780084, 1698090, 9144086, 6072977, 6147813, 7782642, 5977300, 2576160, 6466374, 5946648, 5858016, 7177842, 10519418, 11417532, 10524766, 8158528, 6950910, 7635810, 5711636, 2178624, 6689200, 6060180, 5341924, 7072324, 8080912, 7456792, 7816774, 6970866, 7421064, 7337176, 4023460] 1 1 11451 (by decide) 210 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_3 : ∀ t, 12126 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 3 t :=
  tail_final 3 52 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] [8181090, 3547258, 6402690, 8344404, 2354096, 29640, 1286408, 1242512, 4778762, 0, 761672, 1683968, 0, 1527304, 2212020, 0, 3228632, 1916680, 2269360, 1235440, 3516700, 456300, 2452972, 32913, 87051, 190632, 0, 121284, 1897952, 971124, 559764, 0, 1557210, 1777870, 104, 35100, 1780396, 1635732, 1275948, 0, 2367996, 2137500, 1022392, 1258744, 1270602, 89752, 1672912, 595636, 283884, 2113028, 1366740, 1598964] [1889744, 34460, 2877840, 5991772, 2541588, 34320, 1538960, 1440308, 5562976, 0, 881936, 2315456, 0, 2536656, 2181680, 0, 3738416, 2283120, 2627680, 1858400, 4173948, 473200, 2946256, 33390, 93390, 205296, 0, 134760, 2799804, 1666812, 621960, 0, 1975160, 1886964, 112, 39000, 2288982, 2572148, 1498944, 0, 3078848, 2475000, 1416254, 1481632, 1570488, 96656, 2058824, 1031732, 337292, 2446664, 1828980, 1966692] 1 1 12126 (by decide) 140 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_4 : ∀ t, 721 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 4 t :=
  tail_final 4 38 [6, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 30, 31, 33, 34, 36, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 53, 54, 56, 57, 59, 60] [0, 3754925, 0, 326268, 337125, 349605, 116208, 0, 360072, 0, 468138, 272480, 0, 370851, 0, 104010, 100080, 119124, 108810, 635040, 0, 341547, 256530, 61992, 180036, 0, 111, 0, 185481, 0, 671556, 111, 0, 628344, 28860, 0, 111, 0] [0, 613755, 0, 362520, 401955, 417555, 129120, 0, 400080, 0, 330972, 0, 0, 531219, 0, 114478, 108976, 132360, 118482, 705600, 0, 489243, 424230, 68880, 220044, 0, 159, 0, 265689, 0, 843228, 159, 0, 698160, 41340, 0, 159, 0] 1 1 721 (by decide) 105 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_5 : ∀ t, 16017 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 5 t :=
  tail_final 5 54 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] [12700002, 7205222, 3873510, 5419956, 1823680, 1879364, 4413340, 5498424, 5297772, 3149012, 4036278, 1844370, 5764380, 5051970, 3072448, 4284462, 3699810, 1600008, 3433664, 3862566, 1095528, 1417680, 0, 563976, 2075304, 2186709, 2145675, 1523340, 2062452, 901656, 2509248, 854448, 1287952, 1104096, 882408, 1233618, 1935696, 752556, 720390, 982968, 499176, 97104, 1754552, 1045716, 620802, 445116, 218394, 343296, 102816, 453684, 464832, 286644, 0, 72] [7560104, 3579676, 1742652, 4650534, 2252198, 2307922, 5745452, 6951978, 6049596, 3688522, 4199160, 1912680, 6548752, 5798548, 4167006, 4238080, 3836840, 1727376, 3697792, 4221700, 1252032, 1658124, 0, 644544, 2434488, 2531886, 2534542, 1882104, 2357088, 1055876, 2903012, 1068060, 1559064, 1275600, 1013334, 1422460, 2246156, 863964, 804024, 1089984, 555660, 111000, 2164384, 1245084, 878056, 699788, 291192, 457728, 117504, 551280, 619776, 456768, 0, 96] 1 1 16017 (by decide) 84 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_6 : ∀ t, 1684 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 6 t :=
  tail_final 6 45 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 40, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60] [128574, 11394, 77112, 428620, 74256, 12480, 516928, 522358, 1997292, 0, 320704, 0, 663280, 945816, 0, 1359424, 904880, 955520, 0, 1396928, 219700, 979844, 16218, 40356, 0, 674844, 24180, 0, 638048, 743164, 0, 667170, 491624, 526476, 0, 865472, 424672, 517928, 485358, 0, 358696, 109960, 117568, 650880, 0] [142860, 12660, 85680, 342896, 79968, 17160, 769480, 720154, 2781504, 0, 440968, 0, 976490, 1094172, 0, 1869208, 1249680, 1313840, 0, 1920776, 236600, 1473128, 16695, 46695, 0, 976648, 26040, 0, 1048396, 844656, 0, 741300, 801920, 749472, 0, 1190024, 608004, 740816, 785244, 0, 386288, 140440, 161656, 894960, 0] 1 1 1684 (by decide) 70 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem blk_4_0 : scan Wp (fun _ => 100000000000000000) 4 715 6 0 = some 111731893238602885 := by decide +kernel

theorem cov_4 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 4 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 4 5 := by
    have := Fn_nonneg Wp 4 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 4 715 5 0 111731893238602885 blk_4_0 h0
  have hall : ∀ t, 6 ≤ t → t ≤ 720 → (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 4 t := by
    intro t h1 h2
    exact_mod_cast c0 t (by omega) (by omega)
  intro t h1
  rw [rcF_eq_Fn]
  by_cases ht : t < 721
  · have := hall t h1 (by omega)
    linarith
  · have := tailD_4 t (by omega)
    simpa using this

theorem blk_6_0 : scan Wp (fun _ => 100000000000000000) 6 1500 6 0 = some 120139607748106254 := by decide +kernel
theorem blk_6_1 : scan Wp (fun _ => 100000000000000000) 6 178 1506 120139607748106254 = some 118225035196234557 := by decide +kernel

theorem cov_6 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 6 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 6 5 := by
    have := Fn_nonneg Wp 6 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 6 1500 5 0 120139607748106254 blk_6_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 6 178 1505 120139607748106254 118225035196234557 blk_6_1 v0
  have hall : ∀ t, 6 ≤ t → t ≤ 1683 → (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 6 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    exact_mod_cast c1 t (by omega) (by omega)
  intro t h1
  rw [rcF_eq_Fn]
  by_cases ht : t < 1684
  · have := hall t h1 (by omega)
    linarith
  · have := tailD_6 t (by omega)
    simpa using this

theorem blk_2_0 : scan Wp (fun _ => 100000000000000000) 2 1500 6 0 = some 110551444355546670 := by decide +kernel
theorem blk_2_1 : scan Wp (fun _ => 100000000000000000) 2 1500 1506 110551444355546670 = some 111752894306561482 := by decide +kernel
theorem blk_2_2 : scan Wp (fun _ => 100000000000000000) 2 1500 3006 111752894306561482 = some 112842545867631881 := by decide +kernel
theorem blk_2_3 : scan Wp (fun _ => 100000000000000000) 2 1500 4506 112842545867631881 = some 111641269604303702 := by decide +kernel
theorem blk_2_4 : scan Wp (fun _ => 100000000000000000) 2 1500 6006 111641269604303702 = some 111884870986195664 := by decide +kernel
theorem blk_2_5 : scan Wp (fun _ => 100000000000000000) 2 1500 7506 111884870986195664 = some 112069320343935774 := by decide +kernel
theorem blk_2_6 : scan Wp (fun _ => 100000000000000000) 2 1500 9006 112069320343935774 = some 111559127082387243 := by decide +kernel
theorem blk_2_7 : scan Wp (fun _ => 100000000000000000) 2 945 10506 111559127082387243 = some 112027597934877538 := by decide +kernel

theorem cov_2 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 2 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 2 5 := by
    have := Fn_nonneg Wp 2 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 5 0 110551444355546670 blk_2_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 1505 110551444355546670 111752894306561482 blk_2_1 v0
  obtain ⟨v2, c2⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 3005 111752894306561482 112842545867631881 blk_2_2 v1
  obtain ⟨v3, c3⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 4505 112842545867631881 111641269604303702 blk_2_3 v2
  obtain ⟨v4, c4⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 6005 111641269604303702 111884870986195664 blk_2_4 v3
  obtain ⟨v5, c5⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 7505 111884870986195664 112069320343935774 blk_2_5 v4
  obtain ⟨v6, c6⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 1500 9005 112069320343935774 111559127082387243 blk_2_6 v5
  obtain ⟨v7, c7⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 2 945 10505 111559127082387243 112027597934877538 blk_2_7 v6
  have hall : ∀ t, 6 ≤ t → t ≤ 11450 → (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 2 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    by_cases e2 : t ≤ 4505
    · exact_mod_cast c2 t (by omega) (by omega)
    by_cases e3 : t ≤ 6005
    · exact_mod_cast c3 t (by omega) (by omega)
    by_cases e4 : t ≤ 7505
    · exact_mod_cast c4 t (by omega) (by omega)
    by_cases e5 : t ≤ 9005
    · exact_mod_cast c5 t (by omega) (by omega)
    by_cases e6 : t ≤ 10505
    · exact_mod_cast c6 t (by omega) (by omega)
    exact_mod_cast c7 t (by omega) (by omega)
  intro t h1
  rw [rcF_eq_Fn]
  by_cases ht : t < 11451
  · have := hall t h1 (by omega)
    linarith
  · have := tailD_2 t (by omega)
    simpa using this

theorem blk_3_0 : scan Wp (fun _ => 100000000000000000) 3 1500 6 0 = some 103824613211032476 := by decide +kernel
theorem blk_3_1 : scan Wp (fun _ => 100000000000000000) 3 1500 1506 103824613211032476 = some 104464240653992555 := by decide +kernel
theorem blk_3_2 : scan Wp (fun _ => 100000000000000000) 3 1500 3006 104464240653992555 = some 103580460821887882 := by decide +kernel
theorem blk_3_3 : scan Wp (fun _ => 100000000000000000) 3 1500 4506 103580460821887882 = some 103782650049102865 := by decide +kernel
theorem blk_3_4 : scan Wp (fun _ => 100000000000000000) 3 1500 6006 103782650049102865 = some 103798089546465686 := by decide +kernel
theorem blk_3_5 : scan Wp (fun _ => 100000000000000000) 3 1500 7506 103798089546465686 = some 103942389739220055 := by decide +kernel
theorem blk_3_6 : scan Wp (fun _ => 100000000000000000) 3 1500 9006 103942389739220055 = some 103859979250612798 := by decide +kernel
theorem blk_3_7 : scan Wp (fun _ => 100000000000000000) 3 1500 10506 103859979250612798 = some 103941569865042715 := by decide +kernel
theorem blk_3_8 : scan Wp (fun _ => 100000000000000000) 3 120 12006 103941569865042715 = some 103793498845519599 := by decide +kernel

theorem cov_3 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 3 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 3 5 := by
    have := Fn_nonneg Wp 3 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 5 0 103824613211032476 blk_3_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 1505 103824613211032476 104464240653992555 blk_3_1 v0
  obtain ⟨v2, c2⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 3005 104464240653992555 103580460821887882 blk_3_2 v1
  obtain ⟨v3, c3⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 4505 103580460821887882 103782650049102865 blk_3_3 v2
  obtain ⟨v4, c4⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 6005 103782650049102865 103798089546465686 blk_3_4 v3
  obtain ⟨v5, c5⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 7505 103798089546465686 103942389739220055 blk_3_5 v4
  obtain ⟨v6, c6⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 9005 103942389739220055 103859979250612798 blk_3_6 v5
  obtain ⟨v7, c7⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 1500 10505 103859979250612798 103941569865042715 blk_3_7 v6
  obtain ⟨v8, c8⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 3 120 12005 103941569865042715 103793498845519599 blk_3_8 v7
  have hall : ∀ t, 6 ≤ t → t ≤ 12125 → (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 3 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    by_cases e2 : t ≤ 4505
    · exact_mod_cast c2 t (by omega) (by omega)
    by_cases e3 : t ≤ 6005
    · exact_mod_cast c3 t (by omega) (by omega)
    by_cases e4 : t ≤ 7505
    · exact_mod_cast c4 t (by omega) (by omega)
    by_cases e5 : t ≤ 9005
    · exact_mod_cast c5 t (by omega) (by omega)
    by_cases e6 : t ≤ 10505
    · exact_mod_cast c6 t (by omega) (by omega)
    by_cases e7 : t ≤ 12005
    · exact_mod_cast c7 t (by omega) (by omega)
    exact_mod_cast c8 t (by omega) (by omega)
  intro t h1
  rw [rcF_eq_Fn]
  by_cases ht : t < 12126
  · have := hall t h1 (by omega)
    linarith
  · have := tailD_3 t (by omega)
    simpa using this

theorem blk_5_0 : scan Wp (fun _ => 100000000000000000) 5 1500 6 0 = some 104726435534997989 := by decide +kernel
theorem blk_5_1 : scan Wp (fun _ => 100000000000000000) 5 1500 1506 104726435534997989 = some 105118259724597466 := by decide +kernel
theorem blk_5_2 : scan Wp (fun _ => 100000000000000000) 5 1500 3006 105118259724597466 = some 105128381647942436 := by decide +kernel
theorem blk_5_3 : scan Wp (fun _ => 100000000000000000) 5 1500 4506 105128381647942436 = some 104734555810326120 := by decide +kernel
theorem blk_5_4 : scan Wp (fun _ => 100000000000000000) 5 1500 6006 104734555810326120 = some 104618099003294396 := by decide +kernel
theorem blk_5_5 : scan Wp (fun _ => 100000000000000000) 5 1500 7506 104618099003294396 = some 105005671630014574 := by decide +kernel
theorem blk_5_6 : scan Wp (fun _ => 100000000000000000) 5 1500 9006 105005671630014574 = some 105026739625072348 := by decide +kernel
theorem blk_5_7 : scan Wp (fun _ => 100000000000000000) 5 1500 10506 105026739625072348 = some 104827032983980102 := by decide +kernel
theorem blk_5_8 : scan Wp (fun _ => 100000000000000000) 5 1500 12006 104827032983980102 = some 104730336947964318 := by decide +kernel
theorem blk_5_9 : scan Wp (fun _ => 100000000000000000) 5 1500 13506 104730336947964318 = some 104747700815082402 := by decide +kernel
theorem blk_5_10 : scan Wp (fun _ => 100000000000000000) 5 1011 15006 104747700815082402 = some 104903679274078236 := by decide +kernel

theorem cov_5 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 5 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 5 5 := by
    have := Fn_nonneg Wp 5 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 5 0 104726435534997989 blk_5_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 1505 104726435534997989 105118259724597466 blk_5_1 v0
  obtain ⟨v2, c2⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 3005 105118259724597466 105128381647942436 blk_5_2 v1
  obtain ⟨v3, c3⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 4505 105128381647942436 104734555810326120 blk_5_3 v2
  obtain ⟨v4, c4⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 6005 104734555810326120 104618099003294396 blk_5_4 v3
  obtain ⟨v5, c5⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 7505 104618099003294396 105005671630014574 blk_5_5 v4
  obtain ⟨v6, c6⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 9005 105005671630014574 105026739625072348 blk_5_6 v5
  obtain ⟨v7, c7⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 10505 105026739625072348 104827032983980102 blk_5_7 v6
  obtain ⟨v8, c8⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 12005 104827032983980102 104730336947964318 blk_5_8 v7
  obtain ⟨v9, c9⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1500 13505 104730336947964318 104747700815082402 blk_5_9 v8
  obtain ⟨v10, c10⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun _ => 100000000000000000) 5 1011 15005 104747700815082402 104903679274078236 blk_5_10 v9
  have hall : ∀ t, 6 ≤ t → t ≤ 16016 → (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 5 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    by_cases e2 : t ≤ 4505
    · exact_mod_cast c2 t (by omega) (by omega)
    by_cases e3 : t ≤ 6005
    · exact_mod_cast c3 t (by omega) (by omega)
    by_cases e4 : t ≤ 7505
    · exact_mod_cast c4 t (by omega) (by omega)
    by_cases e5 : t ≤ 9005
    · exact_mod_cast c5 t (by omega) (by omega)
    by_cases e6 : t ≤ 10505
    · exact_mod_cast c6 t (by omega) (by omega)
    by_cases e7 : t ≤ 12005
    · exact_mod_cast c7 t (by omega) (by omega)
    by_cases e8 : t ≤ 13505
    · exact_mod_cast c8 t (by omega) (by omega)
    by_cases e9 : t ≤ 15005
    · exact_mod_cast c9 t (by omega) (by omega)
    exact_mod_cast c10 t (by omega) (by omega)
  intro t h1
  rw [rcF_eq_Fn]
  by_cases ht : t < 16017
  · have := hall t h1 (by omega)
    linarith
  · have := tailD_5 t (by omega)
    simpa using this

theorem blk_1_0 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 6 0 = some 100000902149971570 := by decide +kernel
theorem blk_1_1 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 1506 100000902149971570 = some 98993254617340141 := by decide +kernel
theorem blk_1_2 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 3006 98993254617340141 = some 99898099873339135 := by decide +kernel
theorem blk_1_3 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 4506 99898099873339135 = some 99609607566065796 := by decide +kernel
theorem blk_1_4 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 6006 99609607566065796 = some 99967798013128370 := by decide +kernel
theorem blk_1_5 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 7506 99967798013128370 = some 100066151258086631 := by decide +kernel
theorem blk_1_6 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 9006 100066151258086631 = some 99932687212671147 := by decide +kernel
theorem blk_1_7 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 10506 99932687212671147 = some 99650835107859353 := by decide +kernel
theorem blk_1_8 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 12006 99650835107859353 = some 99512977962619864 := by decide +kernel
theorem blk_1_9 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 13506 99512977962619864 = some 99745891195206919 := by decide +kernel
theorem blk_1_10 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 15006 99745891195206919 = some 99799693424101580 := by decide +kernel
theorem blk_1_11 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 16506 99799693424101580 = some 99743227812329629 := by decide +kernel
theorem blk_1_12 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 18006 99743227812329629 = some 99641429144478851 := by decide +kernel
theorem blk_1_13 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 19506 99641429144478851 = some 99505415941781083 := by decide +kernel
theorem blk_1_14 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 21006 99505415941781083 = some 99780502935260720 := by decide +kernel
theorem blk_1_15 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 22506 99780502935260720 = some 99601884316339664 := by decide +kernel
theorem blk_1_16 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 24006 99601884316339664 = some 99661046039304314 := by decide +kernel
theorem blk_1_17 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 25506 99661046039304314 = some 99697297907982353 := by decide +kernel
theorem blk_1_18 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 27006 99697297907982353 = some 99791325743033902 := by decide +kernel
theorem blk_1_19 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 28506 99791325743033902 = some 99667371670124161 := by decide +kernel
theorem blk_1_20 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 30006 99667371670124161 = some 99690914745609275 := by decide +kernel
theorem blk_1_21 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 31506 99690914745609275 = some 99686329340463820 := by decide +kernel
theorem blk_1_22 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 33006 99686329340463820 = some 99721666793285490 := by decide +kernel
theorem blk_1_23 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 34506 99721666793285490 = some 99731796287297363 := by decide +kernel
theorem blk_1_24 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 36006 99731796287297363 = some 99602886686567120 := by decide +kernel
theorem blk_1_25 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 37506 99602886686567120 = some 99747282523778435 := by decide +kernel
theorem blk_1_26 : scan Wp (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 995 39006 99747282523778435 = some 99673932828995536 := by decide +kernel

theorem cov_1ab : ∀ t, 6 ≤ t → t ≤ 40000 → ((t < 1800 → (1 : ℚ) ≤ rcF 6 420 Wq 1 t) ∧ (1800 ≤ t → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t)) := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 1 5 := by
    have := Fn_nonneg Wp 1 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 5 0 100000902149971570 blk_1_0 h0
  obtain ⟨v1, c1⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 1505 100000902149971570 98993254617340141 blk_1_1 v0
  obtain ⟨v2, c2⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 3005 98993254617340141 99898099873339135 blk_1_2 v1
  obtain ⟨v3, c3⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 4505 99898099873339135 99609607566065796 blk_1_3 v2
  obtain ⟨v4, c4⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 6005 99609607566065796 99967798013128370 blk_1_4 v3
  obtain ⟨v5, c5⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 7505 99967798013128370 100066151258086631 blk_1_5 v4
  obtain ⟨v6, c6⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 9005 100066151258086631 99932687212671147 blk_1_6 v5
  obtain ⟨v7, c7⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 10505 99932687212671147 99650835107859353 blk_1_7 v6
  obtain ⟨v8, c8⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 12005 99650835107859353 99512977962619864 blk_1_8 v7
  obtain ⟨v9, c9⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 13505 99512977962619864 99745891195206919 blk_1_9 v8
  obtain ⟨v10, c10⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 15005 99745891195206919 99799693424101580 blk_1_10 v9
  obtain ⟨v11, c11⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 16505 99799693424101580 99743227812329629 blk_1_11 v10
  obtain ⟨v12, c12⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 18005 99743227812329629 99641429144478851 blk_1_12 v11
  obtain ⟨v13, c13⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 19505 99641429144478851 99505415941781083 blk_1_13 v12
  obtain ⟨v14, c14⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 21005 99505415941781083 99780502935260720 blk_1_14 v13
  obtain ⟨v15, c15⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 22505 99780502935260720 99601884316339664 blk_1_15 v14
  obtain ⟨v16, c16⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 24005 99601884316339664 99661046039304314 blk_1_16 v15
  obtain ⟨v17, c17⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 25505 99661046039304314 99697297907982353 blk_1_17 v16
  obtain ⟨v18, c18⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 27005 99697297907982353 99791325743033902 blk_1_18 v17
  obtain ⟨v19, c19⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 28505 99791325743033902 99667371670124161 blk_1_19 v18
  obtain ⟨v20, c20⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 30005 99667371670124161 99690914745609275 blk_1_20 v19
  obtain ⟨v21, c21⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 31505 99690914745609275 99686329340463820 blk_1_21 v20
  obtain ⟨v22, c22⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 33005 99686329340463820 99721666793285490 blk_1_22 v21
  obtain ⟨v23, c23⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 34505 99721666793285490 99731796287297363 blk_1_23 v22
  obtain ⟨v24, c24⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 36005 99731796287297363 99602886686567120 blk_1_24 v23
  obtain ⟨v25, c25⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 1500 37505 99602886686567120 99747282523778435 blk_1_25 v24
  obtain ⟨v26, c26⟩ := scan_sound Wp Wp_lo' Wp_hi' Wp_le (fun N => if N < 1800 then 100000000000000000 else 97900000000000000) 1 995 39005 99747282523778435 99673932828995536 blk_1_26 v25
  have hall : ∀ t, 6 ≤ t → t ≤ 40000 → (((fun N => if N < 1800 then 100000000000000000 else 97900000000000000) t : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 1 t := by
    intro t h1 h2
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    by_cases e2 : t ≤ 4505
    · exact_mod_cast c2 t (by omega) (by omega)
    by_cases e3 : t ≤ 6005
    · exact_mod_cast c3 t (by omega) (by omega)
    by_cases e4 : t ≤ 7505
    · exact_mod_cast c4 t (by omega) (by omega)
    by_cases e5 : t ≤ 9005
    · exact_mod_cast c5 t (by omega) (by omega)
    by_cases e6 : t ≤ 10505
    · exact_mod_cast c6 t (by omega) (by omega)
    by_cases e7 : t ≤ 12005
    · exact_mod_cast c7 t (by omega) (by omega)
    by_cases e8 : t ≤ 13505
    · exact_mod_cast c8 t (by omega) (by omega)
    by_cases e9 : t ≤ 15005
    · exact_mod_cast c9 t (by omega) (by omega)
    by_cases e10 : t ≤ 16505
    · exact_mod_cast c10 t (by omega) (by omega)
    by_cases e11 : t ≤ 18005
    · exact_mod_cast c11 t (by omega) (by omega)
    by_cases e12 : t ≤ 19505
    · exact_mod_cast c12 t (by omega) (by omega)
    by_cases e13 : t ≤ 21005
    · exact_mod_cast c13 t (by omega) (by omega)
    by_cases e14 : t ≤ 22505
    · exact_mod_cast c14 t (by omega) (by omega)
    by_cases e15 : t ≤ 24005
    · exact_mod_cast c15 t (by omega) (by omega)
    by_cases e16 : t ≤ 25505
    · exact_mod_cast c16 t (by omega) (by omega)
    by_cases e17 : t ≤ 27005
    · exact_mod_cast c17 t (by omega) (by omega)
    by_cases e18 : t ≤ 28505
    · exact_mod_cast c18 t (by omega) (by omega)
    by_cases e19 : t ≤ 30005
    · exact_mod_cast c19 t (by omega) (by omega)
    by_cases e20 : t ≤ 31505
    · exact_mod_cast c20 t (by omega) (by omega)
    by_cases e21 : t ≤ 33005
    · exact_mod_cast c21 t (by omega) (by omega)
    by_cases e22 : t ≤ 34505
    · exact_mod_cast c22 t (by omega) (by omega)
    by_cases e23 : t ≤ 36005
    · exact_mod_cast c23 t (by omega) (by omega)
    by_cases e24 : t ≤ 37505
    · exact_mod_cast c24 t (by omega) (by omega)
    by_cases e25 : t ≤ 39005
    · exact_mod_cast c25 t (by omega) (by omega)
    exact_mod_cast c26 t (by omega) (by omega)
  intro t h1 h2
  have hh := hall t h1 h2
  rw [rcF_eq_Fn]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · simp only [ht, if_true] at hh
    push_cast at hh
    linarith
  · have ht' : ¬ t < 1800 := by omega
    simp only [ht', if_false] at hh
    push_cast at hh
    linarith

theorem cov_1a : ∀ t, 6 ≤ t → t < 1800 → (1 : ℚ) ≤ rcF 6 420 Wq 1 t :=
  fun t h1 h2 => (cov_1ab t h1 (by omega)).1 h2

theorem cov_1b : ∀ t, 1800 ≤ t → t ≤ 40000 → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t :=
  fun t h1 h2 => (cov_1ab t (by omega) h2).2 h1
end R5T1CovSmall

theorem cov_1ab : ∀ t, 6 ≤ t → t ≤ 40000 → ((t < 1800 → (1 : ℚ) ≤ rcF 6 420 Wq 1 t) ∧ (1800 ≤ t → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t)) := R5T1CovSmall.cov_1ab

theorem cov_1a : ∀ t, 6 ≤ t → t < 1800 → (1 : ℚ) ≤ rcF 6 420 Wq 1 t := R5T1CovSmall.cov_1a

theorem cov_1b : ∀ t, 1800 ≤ t → t ≤ 40000 → (979 : ℚ) / 1000 ≤ rcF 6 420 Wq 1 t := R5T1CovSmall.cov_1b

theorem cov_2 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 2 t := R5T1CovSmall.cov_2

theorem cov_3 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 3 t := R5T1CovSmall.cov_3

theorem cov_4 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 4 t := R5T1CovSmall.cov_4

theorem cov_5 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 5 t := R5T1CovSmall.cov_5

theorem cov_6 : ∀ t, 6 ≤ t → (1 : ℚ) ≤ rcF 6 420 Wq 6 t := R5T1CovSmall.cov_6

