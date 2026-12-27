import Mathlib.Algebra.BigOperators.Field
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Row4bFrame
import parts.R5Row4bF

/-!
# R5Row4bE (task t90), module `parts.r5p5b.R5Row4bE`
Root theorems `cov4b_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b D t` for D = 10 6 4 14 12 30 28  (statements = old Row4b files, text of parts/divscan4b/DivScan4b.lean).
Imports: R5Rc, R5T4bFrame, R5Row4bFrame, R5Row4bF.
The shared divisor scan of old t76 is cut along the chain of blocks: this module holds the blocks blk9 .. blk14
(`R5SF.scanAll 100000000000 Wq ends lo1 ds N0 ... = some L`, one `decide +kernel` each, <= 500 steps), the chain theorems c<K> : CovAll ds M L<K>
(`R5Row4b.covAll_step`), and per divisor `eB<D> : eNum D <= B` (`decide +kernel`) and the root theorem (`R5Row4b.cov4b_gen`).  Names of the chain (dsK, LK, TK,
blkK, cK, cKt) are in `namespace R5Row4bE`; later modules of the chain use them qualified.  The divisors whose scan ends inside the blocks of another module
use that module's chain theorem.
BUILT: lean -o against real oleans: 96.4 s wall, peak RSS 5,393,940 KB
-/

namespace R5Row4bE

open R5Row4b

def ds9 : List ℕ := [14, 4, 105, 6, 10, 35, 15, 2, 21, 3, 7, 5]
def ds10 : List ℕ := [4, 105, 6, 10, 35, 15, 2, 21, 3, 7, 5]
def ds11 : List ℕ := [6, 10, 35, 15, 2, 21, 3, 7, 5]
def ds12 : List ℕ := [10, 35, 15, 2, 21, 3, 7, 5]
def ds13 : List ℕ := [35, 15, 2, 21, 3, 7, 5]
def L10 : List ℕ := [110229929799886117, 114694551215518983, 110874782715623115, 103695071014266182, 113275655069979116, 112906408744518511, 104092120825358223, 103932677470837221, 110672466663678921, 104155045186589115, 103399137631458371, 102791502852323641, 102261369000425214]
def T10 : List ℕ := [114694551215518983, 110874782715623115, 103695071014266182, 113275655069979116, 112906408744518511, 104092120825358223, 103932677470837221, 110672466663678921, 104155045186589115, 103399137631458371, 102791502852323641, 102261369000425214]
def L11 : List ℕ := [114659624932064756, 110585917163760537, 103447415766543018, 112952009842125484, 112398431878516307, 103692804601183519, 103712434698679627, 110454807862714280, 103821043089539034, 102777304826209963, 102153955561534521, 101931263252655351]
def L12 : List ℕ := [115003965373830887, 110778000059732113, 103629196246419702, 113100714453283533, 113314450293322105, 103813143337559903, 103796303182701283, 110934345132811339, 103921262170890871, 103188998270717853, 102073310485624394, 101964007523017100]
def T12 : List ℕ := [110778000059732113, 103629196246419702, 113100714453283533, 113314450293322105, 103813143337559903, 103796303182701283, 110934345132811339, 103921262170890871, 103188998270717853, 102073310485624394, 101964007523017100]
def L13 : List ℕ := [110687313534198200, 103744483111537838, 113078275489729990, 112913151922046938, 104033431038637400, 103675560827839752, 110717303845582042, 103885675388352981, 103144641065932296, 102262480387086513, 102128277668913222]
def T13 : List ℕ := [113078275489729990, 112913151922046938, 104033431038637400, 103675560827839752, 110717303845582042, 103885675388352981, 103144641065932296, 102262480387086513, 102128277668913222]
def L14 : List ℕ := [113109717212382816, 112800217416217666, 103930353767861128, 103569172019684674, 110518571491764665, 103749381766865025, 103108428177473857, 102183482572410736, 102300884127266533]
def T14 : List ℕ := [112800217416217666, 103930353767861128, 103569172019684674, 110518571491764665, 103749381766865025, 103108428177473857, 102183482572410736, 102300884127266533]
def L15 : List ℕ := [112871304356972417, 104228982122236428, 103788051316194684, 110418021349198093, 103865812105779736, 103092947848164822, 102552897667658568, 102541647029249140]
def T15 : List ℕ := [104228982122236428, 103788051316194684, 110418021349198093, 103865812105779736, 103092947848164822, 102552897667658568, 102541647029249140]
theorem blk9 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bF.ds8 400 1901 R5Row4bF.T9 = some L10 := by decide +kernel
theorem blk10 : R5SF.scanAll 100000000000 Wq ends lo1 ds9 500 2301 T10 = some L11 := by decide +kernel
theorem blk11 : R5SF.scanAll 100000000000 Wq ends lo1 ds9 200 2801 L11 = some L12 := by decide +kernel
theorem blk12 : R5SF.scanAll 100000000000 Wq ends lo1 ds10 500 3001 T12 = some L13 := by decide +kernel
theorem blk13 : R5SF.scanAll 100000000000 Wq ends lo1 ds11 200 3501 T13 = some L14 := by decide +kernel
theorem blk14 : R5SF.scanAll 100000000000 Wq ends lo1 ds12 100 3701 T14 = some L15 := by decide +kernel
theorem c10 : CovAll R5Row4bF.ds8 2300 L10 :=
  covAll_step R5Row4bF.ds8 _ 400 _ _ (R5Row4bF.c9t) blk9
theorem c10t : CovAll ds9 2300 T10 :=
  (covAll_cons c10).2
theorem c11 : CovAll ds9 2800 L11 :=
  covAll_step ds9 _ 500 _ _ (c10t) blk10
theorem c12 : CovAll ds9 3000 L12 :=
  covAll_step ds9 _ 200 _ _ (c11) blk11
theorem c12t : CovAll ds10 3000 T12 :=
  (covAll_cons c12).2
theorem c13 : CovAll ds10 3500 L13 :=
  covAll_step ds10 _ 500 _ _ (c12t) blk12
theorem c13t : CovAll ds11 3500 T13 :=
  (covAll_cons (covAll_cons c13).2).2
theorem c14 : CovAll ds11 3700 L14 :=
  covAll_step ds11 _ 200 _ _ (c13t) blk13
theorem c14t : CovAll ds12 3700 T14 :=
  (covAll_cons c14).2
theorem c15 : CovAll ds12 3800 L15 :=
  covAll_step ds12 _ 100 _ _ (c14t) blk14
theorem c15t : CovAll ds13 3800 T15 :=
  (covAll_cons c15).2

theorem eB10 : eNum 10 ≤ 99822999000 := by decide +kernel
theorem eB6 : eNum 6 ≤ 99614396196 := by decide +kernel
theorem eB4 : eNum 4 ≤ 76982755936 := by decide +kernel
theorem eB14 : eNum 14 ≤ 91868435260 := by decide +kernel
theorem eB12 : eNum 12 ≤ 47038844328 := by decide +kernel
theorem eB30 : eNum 30 ≤ 41759458980 := by decide +kernel
theorem eB28 : eNum 28 ≤ 24324352808 := by decide +kernel

end R5Row4bE

-- d = 10 (M = 3800)
theorem cov4b_d10 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 10 t :=
  R5Row4b.cov4b_gen 10 (by decide) (by decide) 3800 112871304356972417 99822999000 (by decide) ((R5Row4b.covAll_cons R5Row4bE.c15).1) R5Row4bE.eB10 (by decide +kernel)

-- d = 6 (M = 3700)
theorem cov4b_d6 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 6 t :=
  R5Row4b.cov4b_gen 6 (by decide) (by decide) 3700 113109717212382816 99614396196 (by decide) ((R5Row4b.covAll_cons R5Row4bE.c14).1) R5Row4bE.eB6 (by decide +kernel)

-- d = 4 (M = 3500)
theorem cov4b_d4 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 4 t :=
  R5Row4b.cov4b_gen 4 (by decide) (by decide) 3500 110687313534198200 76982755936 (by decide) ((R5Row4b.covAll_cons R5Row4bE.c13).1) R5Row4bE.eB4 (by decide +kernel)

-- d = 14 (M = 3000)
theorem cov4b_d14 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 14 t :=
  R5Row4b.cov4b_gen 14 (by decide) (by decide) 3000 115003965373830887 91868435260 (by decide) ((R5Row4b.covAll_cons R5Row4bE.c12).1) R5Row4bE.eB14 (by decide +kernel)

-- d = 12 (M = 2300)
theorem cov4b_d12 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 12 t :=
  R5Row4b.cov4b_gen 12 (by decide) (by decide) 2300 110229929799886117 47038844328 (by decide) ((R5Row4b.covAll_cons R5Row4bE.c10).1) R5Row4bE.eB12 (by decide +kernel)

-- d = 30 (M = 1800)
theorem cov4b_d30 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 30 t :=
  R5Row4b.cov4b_gen 30 (by decide) (by decide) 1800 111599960081878190 41759458980 (by decide) ((R5Row4b.covAll_cons R5Row4bF.c8).1) R5Row4bE.eB30 (by decide +kernel)

-- d = 28 (M = 1400)
theorem cov4b_d28 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 28 t :=
  R5Row4b.cov4b_gen 28 (by decide) (by decide) 1400 108797899577901867 24324352808 (by decide) ((R5Row4b.covAll_cons R5Row4bF.c6).1) R5Row4bE.eB28 (by decide +kernel)
