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

/- R5T1CovRest (pilot t77, package P1), module parts.r5.R5T1CovRest.  Text of the old file parts/RelaxedCovRest.lean; declarations shared with other old files moved to the frame modules (imported); helpers live in `namespace R5T1CovRest`, the exports stand at root after `end R5T1CovRest` with the old statement text (proof: the namespaced theorem). `scan`, `scan_sound` of this file (stepV version) are renamed `scanR`, `scanR_sound` (the frame owns the stepV2 versions). -/

def covRestDs : List ℕ := [7, 10, 12, 14, 15, 20, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420]

namespace R5T1CovRest
/-!
# Row 1 coverage for the remaining d, with NO upper limit on `t` (t81)

Compiles alone: `lean_check` exit=0 in 172 s wall (2 vCPU), no sorry, no native_decide, no set_option,
no hypotheses.  Deprecation / unused-name warnings only.

PROVED, for each d below:  `covAll_d : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq d t`
(all `t ≥ 6`, so also the premise range `6 ≤ t ≤ 540000 / d` of `hF2` in `row1_a'`, and any larger `n`).
Proof: kernel jump scanR (`scanR_sound`) for `6 ≤ t < N_d`, tail bound `tailD_d` for `N_d ≤ t`.
Also `covAll_rest : ∀ d ∈ covRestDs, ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq d t` (all d of the table at once).

  d  | theorem    | t range |   N_d | scanR steps | scanR check time (measured, about)
   7 | covAll_7   |  t ≥ 6  | 16817 |      16811 | 64 s
  10 | covAll_10  |  t ≥ 6  |  3841 |       3835 | 14 s
  12 | covAll_12  |  t ≥ 6  |   331 |        325 |  1 s
  14 | covAll_14  |  t ≥ 6  |  3251 |       3245 | 11 s
  15 | covAll_15  |  t ≥ 6  |  4224 |       4218 | 15 s
  20 | covAll_20  |  t ≥ 6  |   585 |        579 |  2 s
  21 | covAll_21  |  t ≥ 6  |  3891 |       3885 | 15 s
  28 | covAll_28  |  t ≥ 6  |   389 |        383 |  1 s
  30 | covAll_30  |  t ≥ 6  |   713 |        707 |  3 s
  35 | covAll_35  |  t ≥ 6  |  2552 |       2546 | 10 s
  42 | covAll_42  |  t ≥ 6  |   606 |        600 |  2 s
  60 | covAll_60  |  t ≥ 6  |   311 |        305 |  1 s
  70 | covAll_70  |  t ≥ 6  |   911 |        905 |  3 s
  84 | covAll_84  |  t ≥ 6  |   308 |        302 |  1 s
 105 | covAll_105 |  t ≥ 6  |  2262 |       2256 |  8 s
 140 | covAll_140 |  t ≥ 6  |   377 |        371 |  1 s
 210 | covAll_210 |  t ≥ 6  |   306 |        300 |  1 s
 420 | covAll_420 |  t ≥ 6  |   301 |        295 |  1 s
(d = 84 ... 420: parts/RelaxedScan.lean has `cov_d` only up to the end of the premise range.)

LEFT, not in this file: d = 1, 2, 3, 4, 5, 6 (not part of this task).

The speed-ups proposed by the scanR's author were NOT needed (about 42 000 steps in all, 3.8 ms each).

COPIES (verbatim, so that a later assembly can drop duplicates): the table, `rcF`, `Wq`, `rcF_eq_range`,
`Wp`, `Fn`, `Fn_succ`, `scanR`, `scanR_sound`, `rcF_eq_Fn` from parts/RelaxedScan.lean; inside
`section Tail`, the general tail lemma, `tail_final` and the 18 `tailD_d` used here from
parts/RelaxedTail.lean.  Scan block names are `blkR_d_i` (no clash with `blk_d_i` of RelaxedScan).
-/









/-! ## Glue: the table as a `ℚ`-valued weight, the scanR hypotheses, the conclusions -/





/-! ## The concrete table, packed

`BIG` holds the rows `W g 0 .. W g 63` (20-bit digits, 1280 bits per row, row `r + 1` for the `r`-th divisor);
`IDX` maps `g` to its row (5 bits at position `5 g`; 0 = the empty row 0).  Generated from `tableRanges`;
`Wp_eq` checks `Wp g s = W g s` for all 24 divisors.  Only `Nat.shiftRight`/`Nat.land` are used, which the
kernel evaluates with GMP. -/




/-! ## STEP 3: the jump scanR (generic soundness)

`Fn W d t` is `rcF 6 420 Wq d t` for the numerator table `W g s` (over 100000), as a sum over
`j < t / 6`.  `F(t+1) - F(t)` is a sum over the step ends `h ∈ [6, 60]` with `h ∣ t + 1`
(`Fn_succ`).  The scanR keeps `V ≤ 10^17 * F(t)` in ℕ: positive jumps rounded down, negative jumps
rounded up, truncated subtraction (sound since `F ≥ 0`). -/






/-! the Nat side -/










noncomputable def scanR (W : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, V => some V
  | k + 1, N, V =>
    let V' := stepV W d N V
    if lo N ≤ V' then scanR W lo d k (N + 1) V' else none

theorem scanR_sound (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 60 ≤ s → W g s = 0) (lo : ℕ → ℕ) (d : ℕ) :
    ∀ k M V V', scanR W lo d k (M + 1) V = some V' → (V : ℚ) ≤ 100000000000000000 * Fn W d M →
      (V' : ℚ) ≤ 100000000000000000 * Fn W d (M + k) ∧
      ∀ N, M < N → N ≤ M + k → (lo N : ℚ) ≤ 100000000000000000 * Fn W d N := by
  intro k
  induction k with
  | zero =>
    intro M V V' h hV
    simp only [scanR] at h
    cases h
    exact ⟨by simpa using hV, fun N h1 h2 => by omega⟩
  | succ k ih =>
    intro M V V' h hV
    simp only [scanR] at h
    split at h
    · rename_i hle
      have hs := stepV_sound W hlo hhi d M V hV
      obtain ⟨h1, h2⟩ := ih (M + 1) _ V' h hs
      refine ⟨by rw [show M + (k + 1) = M + 1 + k by omega]; exact h1, ?_⟩
      intro N hN1 hN2
      by_cases hN : N = M + 1
      · subst hN
        exact le_trans (by exact_mod_cast hle) hs
      · exact h2 N (by omega) (by omega)
    · cases h













open Finset

















/-! ## Machinery for concrete data: lists, running sums in `ℤ`, rational lower bound -/















theorem tailD_7 : ∀ t, 16817 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 7 t :=
  tail_final 7 54 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] [6556560, 5387232, 4988814, 3529720, 1667020, 1199346, 36, 3418974, 3588136, 2151180, 2849430, 1297890, 3854564, 3905722, 3219362, 3010702, 2603570, 1172148, 2043108, 3131982, 0, 1721016, 2099600, 181452, 956712, 709425, 1177305, 944172, 230380, 107424, 759540, 1388988, 1562088, 1354176, 1711236, 2244918, 1958316, 1754736, 1800876, 1670796, 1263384, 509760, 1195800, 716544, 1140880, 1110580, 1427148, 1406436, 1805620, 1575680, 1776372, 1332720, 1152996, 1020816] [4149320, 3359040, 3002832, 2280330, 2224698, 1571952, 40, 3612960, 3932840, 2389490, 2999400, 1366200, 4256800, 4141820, 3508480, 3027200, 2740600, 1233840, 2455700, 3610020, 0, 2155832, 2532864, 216144, 1287048, 946370, 1405510, 1192764, 322532, 119360, 1239580, 1625136, 1937516, 1694952, 2300014, 3075796, 2284712, 2047192, 2110092, 1949292, 1473968, 594720, 1434960, 835968, 1595654, 1619240, 1971692, 1957884, 2171540, 1890816, 2084084, 1595800, 1538764, 1652952] 1 1 16817 (by decide) 60 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_10 : ∀ t, 3841 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 10 t :=
  tail_final 10 50 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 60] [4842858, 1613094, 42840, 2507884, 866658, 898118, 406656, 2337786, 2675326, 1602494, 1936698, 888030, 2490004, 2056006, 1825078, 1994022, 1781390, 736320, 0, 1057186, 469512, 463224, 0, 241704, 858060, 920766, 897318, 582300, 883908, 386424, 949680, 359496, 339492, 466296, 365184, 829584, 322524, 370650, 437976, 19716, 41616, 204612, 448164, 260048, 184212, 72798, 114432, 44064, 178044, 0] [3657144, 1212036, 51408, 2142650, 933324, 967204, 538740, 2591316, 3024812, 1739668, 2099580, 956340, 3274376, 2763908, 2304134, 2033136, 1918420, 863688, 0, 1138508, 626016, 621300, 0, 322272, 1217244, 1265943, 1248357, 941040, 1178544, 515232, 1266240, 479328, 499332, 637800, 488508, 1106112, 430032, 444780, 544992, 39432, 55488, 409224, 597552, 360796, 260904, 145596, 228864, 58752, 275640, 0] 1 1 3841 (by decide) 42 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_12 : ∀ t, 331 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 12 t :=
  tail_final 12 11 [6, 9, 10, 12, 13, 15, 20, 21, 22, 40, 42, 60] [0, 214310, 0, 0, 114312, 0, 99066, 89080, 0, 33340, 0] [0, 171448, 0, 0, 142890, 0, 0, 0, 0, 73348, 0] 1 1 331 (by decide) 35 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_14 : ∀ t, 3251 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 14 t :=
  tail_final 14 50 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 59, 60] [867360, 490740, 445660, 953738, 396910, 413370, 0, 1612494, 1621728, 1118358, 1349730, 614790, 1897812, 1776798, 1589634, 1381686, 1233270, 555228, 0, 892930, 0, 636560, 716300, 73380, 389070, 322960, 379980, 439020, 84580, 0, 278526, 576420, 585720, 621780, 743380, 979764, 731140, 696180, 434500, 212400, 318920, 298560, 458660, 535760, 679160, 719850, 669600, 745980, 575780, 411980] [1214304, 687036, 623924, 556732, 772808, 785976, 0, 1806480, 1966430, 1242620, 1499700, 683100, 2223760, 1974220, 1721830, 1452240, 1370300, 616920, 0, 1071516, 0, 904528, 1016164, 108072, 650030, 490529, 570357, 614628, 118412, 0, 420882, 812568, 820008, 870492, 1095980, 1516548, 1023596, 974652, 608300, 297360, 446488, 417984, 640552, 750064, 950824, 1085770, 937440, 1044372, 806092, 576772] 1 1 3251 (by decide) 30 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_15 : ∀ t, 4224 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 15 t :=
  tail_final 15 39 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60] [1442858, 703798, 598938, 105604, 14280, 0, 287496, 38228, 38234, 0, 206028, 70740, 0, 3744, 6201, 12339, 0, 13476, 0, 93780, 62196, 0, 46524, 0, 3900, 222390, 279432, 17532, 0, 130212, 12948, 13898, 19656, 84546, 0, 49176, 0, 89556, 0] [57144, 5064, 234768, 9052, 16660, 0, 383328, 70412, 70420, 0, 441748, 0, 0, 4992, 6678, 18678, 0, 26952, 0, 187560, 124392, 0, 54810, 0, 7800, 296520, 372576, 23376, 0, 260424, 25896, 20976, 26208, 112728, 0, 65568, 0, 179112, 0] 1 1 4224 (by decide) 28 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_20 : ∀ t, 585 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 20 t :=
  tail_final 20 26 [6, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 27, 28, 30, 31, 33, 34, 38, 39, 40, 48, 49, 53, 54, 60] [0, 722371, 0, 36252, 0, 0, 12912, 0, 40008, 0, 39366, 52400, 0, 1572, 0, 13236, 0, 70560, 0, 20004, 6888, 0, 91464, 0, 69816, 0] [0, 6177, 0, 72504, 55938, 59058, 25824, 0, 80016, 0, 0, 0, 0, 3144, 0, 26472, 0, 141120, 0, 40008, 13776, 0, 182928, 0, 139632, 0] 1 1 585 (by decide) 21 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_21 : ∀ t, 3891 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 21 t :=
  tail_final 21 42 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60] [1000000, 500000, 517014, 53344, 175592, 0, 0, 26676, 26682, 0, 81456, 49780, 0, 248512, 0, 36496, 133400, 50700, 82548, 4293, 14664, 0, 33420, 5580, 0, 78054, 205206, 8, 0, 7256, 8, 0, 36584, 0, 4714, 0, 6904, 82776, 47296, 9320, 0, 149568] [0, 0, 205152, 26672, 363084, 0, 0, 35568, 35576, 0, 216884, 0, 0, 367416, 0, 72992, 266800, 67600, 110064, 4770, 29328, 0, 44560, 7440, 0, 104072, 273608, 16, 0, 14512, 16, 0, 73168, 0, 5240, 0, 13808, 110368, 94592, 18640, 0, 299136] 1 1 3891 (by decide) 20 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_28 : ∀ t, 389 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 28 t :=
  tail_final 28 13 [6, 9, 10, 12, 13, 15, 20, 21, 22, 27, 30, 31, 33, 60] [0, 432908, 0, 0, 17784, 0, 17784, 36680, 0, 6672, 0, 7254, 0] [0, 1296, 0, 0, 26676, 0, 0, 0, 0, 15568, 0, 16926, 0] 1 1 389 (by decide) 15 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_30 : ∀ t, 713 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 30 t :=
  tail_final 30 27 [6, 7, 8, 9, 10, 12, 13, 15, 20, 21, 22, 30, 31, 32, 33, 40, 42, 44, 45, 46, 47, 50, 51, 52, 53, 55, 56, 60] [14286, 1266, 8568, 59052, 0, 95832, 3022, 0, 103014, 34060, 0, 1248, 2862, 3000, 0, 684, 0, 74130, 93144, 5844, 0, 3408, 6552, 28182, 0, 16392, 0] [28572, 2532, 17136, 0, 0, 191664, 35206, 0, 152072, 0, 0, 2496, 3339, 9339, 0, 1368, 0, 148260, 186288, 11688, 0, 10484, 13104, 56364, 0, 32784, 0] 1 1 713 (by decide) 14 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_35 : ∀ t, 2552 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 35 t :=
  tail_final 35 45 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 60] [600000, 300000, 483426, 427116, 192858, 207258, 4, 555282, 648168, 372786, 449910, 204930, 701652, 592266, 418746, 463182, 411090, 185076, 264128, 243966, 0, 57360, 0, 25308, 23877, 23877, 0, 11936, 77204, 0, 49076, 0, 15204, 42712, 33932, 0, 9504, 0, 36768, 0, 75008, 0, 2618, 21476, 0] [245816, 75512, 209700, 302094, 261904, 276344, 8, 740376, 864228, 497048, 599880, 273240, 935536, 828364, 591656, 605440, 548120, 246768, 528256, 603100, 0, 114720, 0, 33744, 32790, 70618, 0, 23872, 154408, 0, 98152, 0, 22806, 108230, 67864, 0, 19008, 0, 73536, 0, 150016, 0, 3144, 42952, 0] 1 1 2552 (by decide) 12 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_42 : ∀ t, 606 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 42 t :=
  tail_final 42 26 [6, 9, 10, 11, 12, 13, 15, 20, 21, 22, 25, 26, 29, 30, 31, 33, 36, 37, 38, 40, 41, 42, 50, 51, 54, 55, 60] [0, 26672, 5712, 0, 0, 8892, 0, 39300, 23580, 0, 97264, 0, 16900, 27516, 1908, 0, 11140, 1860, 0, 18416, 60800, 0, 2096, 0, 27592, 0] [0, 0, 11424, 0, 0, 17784, 0, 47110, 0, 0, 194528, 0, 33800, 55032, 2385, 0, 22280, 3720, 0, 36832, 121600, 0, 2620, 0, 55184, 0] 1 1 606 (by decide) 10 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_60 : ∀ t, 311 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 60 t :=
  tail_final 60 9 [6, 9, 10, 12, 13, 15, 20, 21, 22, 60] [0, 29526, 0, 0, 0, 0, 13122, 15720, 0] [0, 0, 0, 0, 19686, 0, 0, 0, 0] 1 1 311 (by decide) 7 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_70 : ∀ t, 911 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 70 t :=
  tail_final 70 24 [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 33, 50, 51, 60] [0, 187366, 66666, 69086, 0, 185094, 216058, 124262, 149970, 68310, 233884, 197422, 169582, 157014, 137030, 61692, 0, 81322, 0, 8436, 7482, 0, 1048, 0] [0, 114728, 133332, 138172, 0, 370188, 432116, 248524, 299940, 136620, 467768, 394844, 329162, 290448, 274060, 123384, 0, 162644, 0, 16872, 16395, 0, 1572, 0] 1 1 911 (by decide) 6 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_84 : ∀ t, 308 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 84 t :=
  tail_final 84 9 [6, 9, 10, 12, 13, 15, 20, 21, 22, 60] [0, 13336, 0, 0, 0, 0, 5928, 10480, 0] [0, 0, 0, 0, 8892, 0, 0, 0, 0] 1 1 308 (by decide) 5 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_105 : ∀ t, 2262 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 105 t :=
  tail_final 105 18 [6, 7, 8, 9, 10, 11, 12, 14, 15, 20, 21, 22, 31, 33, 40, 42, 50, 51, 60] [200000, 100000, 21342, 0, 0, 0, 0, 0, 0, 6668, 7860, 0, 477, 0, 0, 0, 522, 0] [0, 0, 0, 0, 2380, 0, 0, 2, 0, 30000, 0, 0, 954, 0, 7602, 0, 1048, 0] 1 1 2262 (by decide) 4 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_140 : ∀ t, 377 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 140 t :=
  tail_final 140 7 [6, 9, 10, 12, 20, 21, 22, 60] [0, 86668, 0, 0, 0, 5240, 0] [0, 0, 0, 0, 0, 0, 0] 1 1 377 (by decide) 3 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_210 : ∀ t, 306 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 210 t :=
  tail_final 210 11 [6, 9, 10, 12, 20, 21, 22, 31, 33, 50, 51, 60] [0, 0, 0, 0, 3334, 2620, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0, 477, 0, 524, 0] 1 1 306 (by decide) 2 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem tailD_420 : ∀ t, 301 ≤ t → (1 : ℚ) / 1 ≤ Fn Wp 420 t :=
  tail_final 420 7 [6, 9, 10, 12, 20, 21, 22, 60] [0, 0, 0, 0, 0, 0, 0] [0, 0, 0, 0, 0, 0, 0] 1 1 301 (by decide) 1 (by norm_num) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)


/-! ## Coverage: kernel scanR blocks up to `N_d`, then the tail bound -/

theorem blkR_7_0 : scanR Wp (fun _ => 100000000000000000) 7 1500 6 0 = some 107548648262904445 := by decide +kernel
theorem blkR_7_1 : scanR Wp (fun _ => 100000000000000000) 7 1500 1506 107548648262904445 = some 105855039978987054 := by decide +kernel
theorem blkR_7_2 : scanR Wp (fun _ => 100000000000000000) 7 1500 3006 105855039978987054 = some 107149469261586937 := by decide +kernel
theorem blkR_7_3 : scanR Wp (fun _ => 100000000000000000) 7 1500 4506 107149469261586937 = some 107265462333426430 := by decide +kernel
theorem blkR_7_4 : scanR Wp (fun _ => 100000000000000000) 7 1500 6006 107265462333426430 = some 107124834776754706 := by decide +kernel
theorem blkR_7_5 : scanR Wp (fun _ => 100000000000000000) 7 1500 7506 107124834776754706 = some 107383572105285335 := by decide +kernel
theorem blkR_7_6 : scanR Wp (fun _ => 100000000000000000) 7 1500 9006 107383572105285335 = some 107100627787765546 := by decide +kernel
theorem blkR_7_7 : scanR Wp (fun _ => 100000000000000000) 7 1500 10506 107100627787765546 = some 107066515480417622 := by decide +kernel
theorem blkR_7_8 : scanR Wp (fun _ => 100000000000000000) 7 1500 12006 107066515480417622 = some 106929824203386007 := by decide +kernel
theorem blkR_7_9 : scanR Wp (fun _ => 100000000000000000) 7 1500 13506 106929824203386007 = some 107174149541641990 := by decide +kernel
theorem blkR_7_10 : scanR Wp (fun _ => 100000000000000000) 7 1500 15006 107174149541641990 = some 107183819047111618 := by decide +kernel
theorem blkR_7_11 : scanR Wp (fun _ => 100000000000000000) 7 311 16506 107183819047111618 = some 107018945345443854 := by decide +kernel

theorem covAll_7 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 7 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 7 5 := by
    have := Fn_nonneg Wp 7 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 5 0 107548648262904445 blkR_7_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 1505 107548648262904445 105855039978987054 blkR_7_1 v0
  obtain ⟨v2, c2⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 3005 105855039978987054 107149469261586937 blkR_7_2 v1
  obtain ⟨v3, c3⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 4505 107149469261586937 107265462333426430 blkR_7_3 v2
  obtain ⟨v4, c4⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 6005 107265462333426430 107124834776754706 blkR_7_4 v3
  obtain ⟨v5, c5⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 7505 107124834776754706 107383572105285335 blkR_7_5 v4
  obtain ⟨v6, c6⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 9005 107383572105285335 107100627787765546 blkR_7_6 v5
  obtain ⟨v7, c7⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 10505 107100627787765546 107066515480417622 blkR_7_7 v6
  obtain ⟨v8, c8⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 12005 107066515480417622 106929824203386007 blkR_7_8 v7
  obtain ⟨v9, c9⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 13505 106929824203386007 107174149541641990 blkR_7_9 v8
  obtain ⟨v10, c10⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 1500 15005 107174149541641990 107183819047111618 blkR_7_10 v9
  obtain ⟨v11, c11⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 7 311 16505 107183819047111618 107018945345443854 blkR_7_11 v10
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 16817 ≤ t
  · have := tailD_7 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 7 t := by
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
    exact_mod_cast c11 t (by omega) (by omega)
  linarith

theorem blkR_10_0 : scanR Wp (fun _ => 100000000000000000) 10 1500 6 0 = some 116741846070495543 := by decide +kernel
theorem blkR_10_1 : scanR Wp (fun _ => 100000000000000000) 10 1500 1506 116741846070495543 = some 116580086357049622 := by decide +kernel
theorem blkR_10_2 : scanR Wp (fun _ => 100000000000000000) 10 835 3006 116580086357049622 = some 116692680031673704 := by decide +kernel

theorem covAll_10 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 10 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 10 5 := by
    have := Fn_nonneg Wp 10 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 10 1500 5 0 116741846070495543 blkR_10_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 10 1500 1505 116741846070495543 116580086357049622 blkR_10_1 v0
  obtain ⟨v2, c2⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 10 835 3005 116580086357049622 116692680031673704 blkR_10_2 v1
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 3841 ≤ t
  · have := tailD_10 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 10 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    exact_mod_cast c2 t (by omega) (by omega)
  linarith

theorem blkR_12_0 : scanR Wp (fun _ => 100000000000000000) 12 325 6 0 = some 116749213088758359 := by decide +kernel

theorem covAll_12 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 12 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 12 5 := by
    have := Fn_nonneg Wp 12 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 12 325 5 0 116749213088758359 blkR_12_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 331 ≤ t
  · have := tailD_12 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 12 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_14_0 : scanR Wp (fun _ => 100000000000000000) 14 1500 6 0 = some 126437489471824617 := by decide +kernel
theorem blkR_14_1 : scanR Wp (fun _ => 100000000000000000) 14 1500 1506 126437489471824617 = some 128665603327480288 := by decide +kernel
theorem blkR_14_2 : scanR Wp (fun _ => 100000000000000000) 14 245 3006 128665603327480288 = some 129227421971058962 := by decide +kernel

theorem covAll_14 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 14 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 14 5 := by
    have := Fn_nonneg Wp 14 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 14 1500 5 0 126437489471824617 blkR_14_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 14 1500 1505 126437489471824617 128665603327480288 blkR_14_1 v0
  obtain ⟨v2, c2⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 14 245 3005 128665603327480288 129227421971058962 blkR_14_2 v1
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 3251 ≤ t
  · have := tailD_14 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 14 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    exact_mod_cast c2 t (by omega) (by omega)
  linarith

theorem blkR_15_0 : scanR Wp (fun _ => 100000000000000000) 15 1500 6 0 = some 104147601727988051 := by decide +kernel
theorem blkR_15_1 : scanR Wp (fun _ => 100000000000000000) 15 1500 1506 104147601727988051 = some 103813427421254053 := by decide +kernel
theorem blkR_15_2 : scanR Wp (fun _ => 100000000000000000) 15 1218 3006 103813427421254053 = some 103924896235119521 := by decide +kernel

theorem covAll_15 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 15 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 15 5 := by
    have := Fn_nonneg Wp 15 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 15 1500 5 0 104147601727988051 blkR_15_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 15 1500 1505 104147601727988051 103813427421254053 blkR_15_1 v0
  obtain ⟨v2, c2⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 15 1218 3005 103813427421254053 103924896235119521 blkR_15_2 v1
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 4224 ≤ t
  · have := tailD_15 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 15 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    exact_mod_cast c2 t (by omega) (by omega)
  linarith

theorem blkR_20_0 : scanR Wp (fun _ => 100000000000000000) 20 579 6 0 = some 114221103681642305 := by decide +kernel

theorem covAll_20 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 20 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 20 5 := by
    have := Fn_nonneg Wp 20 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 20 579 5 0 114221103681642305 blkR_20_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 585 ≤ t
  · have := tailD_20 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 20 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_21_0 : scanR Wp (fun _ => 100000000000000000) 21 1500 6 0 = some 104807162917434339 := by decide +kernel
theorem blkR_21_1 : scanR Wp (fun _ => 100000000000000000) 21 1500 1506 104807162917434339 = some 104336578662638296 := by decide +kernel
theorem blkR_21_2 : scanR Wp (fun _ => 100000000000000000) 21 885 3006 104336578662638296 = some 104258803686557094 := by decide +kernel

theorem covAll_21 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 21 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 21 5 := by
    have := Fn_nonneg Wp 21 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 21 1500 5 0 104807162917434339 blkR_21_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 21 1500 1505 104807162917434339 104336578662638296 blkR_21_1 v0
  obtain ⟨v2, c2⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 21 885 3005 104336578662638296 104258803686557094 blkR_21_2 v1
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 3891 ≤ t
  · have := tailD_21 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 21 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    by_cases e1 : t ≤ 3005
    · exact_mod_cast c1 t (by omega) (by omega)
    exact_mod_cast c2 t (by omega) (by omega)
  linarith

theorem blkR_28_0 : scanR Wp (fun _ => 100000000000000000) 28 383 6 0 = some 111155894072807700 := by decide +kernel

theorem covAll_28 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 28 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 28 5 := by
    have := Fn_nonneg Wp 28 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 28 383 5 0 111155894072807700 blkR_28_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 389 ≤ t
  · have := tailD_28 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 28 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_30_0 : scanR Wp (fun _ => 100000000000000000) 30 707 6 0 = some 115128152540662784 := by decide +kernel

theorem covAll_30 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 30 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 30 5 := by
    have := Fn_nonneg Wp 30 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 30 707 5 0 115128152540662784 blkR_30_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 713 ≤ t
  · have := tailD_30 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 30 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_35_0 : scanR Wp (fun _ => 100000000000000000) 35 1500 6 0 = some 117705774530486559 := by decide +kernel
theorem blkR_35_1 : scanR Wp (fun _ => 100000000000000000) 35 1046 1506 117705774530486559 = some 115996084168698339 := by decide +kernel

theorem covAll_35 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 35 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 35 5 := by
    have := Fn_nonneg Wp 35 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 35 1500 5 0 117705774530486559 blkR_35_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 35 1046 1505 117705774530486559 115996084168698339 blkR_35_1 v0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 2552 ≤ t
  · have := tailD_35 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 35 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    exact_mod_cast c1 t (by omega) (by omega)
  linarith

theorem blkR_42_0 : scanR Wp (fun _ => 100000000000000000) 42 600 6 0 = some 114355100860478348 := by decide +kernel

theorem covAll_42 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 42 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 42 5 := by
    have := Fn_nonneg Wp 42 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 42 600 5 0 114355100860478348 blkR_42_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 606 ≤ t
  · have := tailD_42 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 42 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_60_0 : scanR Wp (fun _ => 100000000000000000) 60 305 6 0 = some 114815379526868437 := by decide +kernel

theorem covAll_60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 60 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 60 5 := by
    have := Fn_nonneg Wp 60 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 60 305 5 0 114815379526868437 blkR_60_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 311 ≤ t
  · have := tailD_60 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 60 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_70_0 : scanR Wp (fun _ => 100000000000000000) 70 905 6 0 = some 131732868217145125 := by decide +kernel

theorem covAll_70 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 70 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 70 5 := by
    have := Fn_nonneg Wp 70 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 70 905 5 0 131732868217145125 blkR_70_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 911 ≤ t
  · have := tailD_70 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 70 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_84_0 : scanR Wp (fun _ => 100000000000000000) 84 302 6 0 = some 116622661729023500 := by decide +kernel

theorem covAll_84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 84 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 84 5 := by
    have := Fn_nonneg Wp 84 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 84 302 5 0 116622661729023500 blkR_84_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 308 ≤ t
  · have := tailD_84 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 84 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_105_0 : scanR Wp (fun _ => 100000000000000000) 105 1500 6 0 = some 104019946067622013 := by decide +kernel
theorem blkR_105_1 : scanR Wp (fun _ => 100000000000000000) 105 756 1506 104019946067622013 = some 103919192222647487 := by decide +kernel

theorem covAll_105 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 105 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 105 5 := by
    have := Fn_nonneg Wp 105 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 105 1500 5 0 104019946067622013 blkR_105_0 h0
  obtain ⟨v1, c1⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 105 756 1505 104019946067622013 103919192222647487 blkR_105_1 v0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 2262 ≤ t
  · have := tailD_105 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 105 t := by
    by_cases e0 : t ≤ 1505
    · exact_mod_cast c0 t (by omega) (by omega)
    exact_mod_cast c1 t (by omega) (by omega)
  linarith

theorem blkR_140_0 : scanR Wp (fun _ => 100000000000000000) 140 371 6 0 = some 111433344809468072 := by decide +kernel

theorem covAll_140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 140 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 140 5 := by
    have := Fn_nonneg Wp 140 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 140 371 5 0 111433344809468072 blkR_140_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 377 ≤ t
  · have := tailD_140 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 140 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_210_0 : scanR Wp (fun _ => 100000000000000000) 210 300 6 0 = some 114243808161840547 := by decide +kernel

theorem covAll_210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 210 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 210 5 := by
    have := Fn_nonneg Wp 210 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 210 300 5 0 114243808161840547 blkR_210_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 306 ≤ t
  · have := tailD_210 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 210 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

theorem blkR_420_0 : scanR Wp (fun _ => 100000000000000000) 420 295 6 0 = some 114466074828507208 := by decide +kernel

theorem covAll_420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 420 t := by
  have h0 : ((0 : ℕ) : ℚ) ≤ 100000000000000000 * Fn Wp 420 5 := by
    have := Fn_nonneg Wp 420 5
    push_cast; linarith
  obtain ⟨v0, c0⟩ := scanR_sound Wp Wp_lo' Wp_hi' (fun _ => 100000000000000000) 420 295 5 0 114466074828507208 blkR_420_0 h0
  intro t h1
  rw [rcF_eq_Fn]
  by_cases hN : 301 ≤ t
  · have := tailD_420 t hN
    linarith
  have hh : (100000000000000000 : ℚ) ≤ 100000000000000000 * Fn Wp 420 t := by
    exact_mod_cast c0 t (by omega) (by omega)
  linarith

/-! ## The d of this file in one statement (all of them have no upper limit on `t`) -/


theorem covAll_rest : ∀ d ∈ covRestDs, ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq d t := by
  intro d hd
  simp only [covRestDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact covAll_7
  · exact covAll_10
  · exact covAll_12
  · exact covAll_14
  · exact covAll_15
  · exact covAll_20
  · exact covAll_21
  · exact covAll_28
  · exact covAll_30
  · exact covAll_35
  · exact covAll_42
  · exact covAll_60
  · exact covAll_70
  · exact covAll_84
  · exact covAll_105
  · exact covAll_140
  · exact covAll_210
  · exact covAll_420
end R5T1CovRest

theorem covAll_7 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 7 t := R5T1CovRest.covAll_7

theorem covAll_10 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 10 t := R5T1CovRest.covAll_10

theorem covAll_12 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 12 t := R5T1CovRest.covAll_12

theorem covAll_14 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 14 t := R5T1CovRest.covAll_14

theorem covAll_15 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 15 t := R5T1CovRest.covAll_15

theorem covAll_20 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 20 t := R5T1CovRest.covAll_20

theorem covAll_21 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 21 t := R5T1CovRest.covAll_21

theorem covAll_28 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 28 t := R5T1CovRest.covAll_28

theorem covAll_30 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 30 t := R5T1CovRest.covAll_30

theorem covAll_35 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 35 t := R5T1CovRest.covAll_35

theorem covAll_42 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 42 t := R5T1CovRest.covAll_42

theorem covAll_60 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 60 t := R5T1CovRest.covAll_60

theorem covAll_70 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 70 t := R5T1CovRest.covAll_70

theorem covAll_84 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 84 t := R5T1CovRest.covAll_84

theorem covAll_105 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 105 t := R5T1CovRest.covAll_105

theorem covAll_140 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 140 t := R5T1CovRest.covAll_140

theorem covAll_210 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 210 t := R5T1CovRest.covAll_210

theorem covAll_420 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq 420 t := R5T1CovRest.covAll_420

theorem covAll_rest : ∀ d ∈ covRestDs, ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 Wq d t := R5T1CovRest.covAll_rest

