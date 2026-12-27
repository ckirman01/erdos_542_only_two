import Mathlib.Algebra.BigOperators.Field
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Row4bFrame
import parts.R5Row4bC

/-!
# R5Row4bB (task t90), module `parts.r5p5b.R5Row4bB`
Root theorems `cov4b_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b D t` for D = 7  (statements = old Row4b files, text of parts/divscan4b/DivScan4b.lean).
Imports: R5Rc, R5T4bFrame, R5Row4bFrame, R5Row4bC.
The shared divisor scan of old t76 is cut along the chain of blocks: this module holds the blocks blk50 .. blk66
(`R5SF.scanAll 100000000000 Wq ends lo1 ds N0 ... = some L`, one `decide +kernel` each, <= 500 steps), the chain theorems c<K> : CovAll ds M L<K>
(`R5Row4b.covAll_step`), and per divisor `eB<D> : eNum D <= B` (`decide +kernel`) and the root theorem (`R5Row4b.cov4b_gen`).  Names of the chain (dsK, LK, TK,
blkK, cK, cKt) are in `namespace R5Row4bB`; later modules of the chain use them qualified.  The divisors whose scan ends inside the blocks of another module
use that module's chain theorem.
BUILT: lean -o against real oleans: 28.0 s wall, peak RSS 4,886,284 KB
-/

namespace R5Row4bB

open R5Row4b

def ds19 : List ℕ := [5]
def L51 : List ℕ := [102248184073007301, 102180622159285051]
def L52 : List ℕ := [102252565282474636, 102186402907400408]
def L53 : List ℕ := [102272025097432824, 102178595364545459]
def L54 : List ℕ := [102336793196852301, 102177790580179852]
def L55 : List ℕ := [102304678881000871, 102254937801686786]
def L56 : List ℕ := [102314056527223804, 102164994471005909]
def L57 : List ℕ := [102304114722999629, 102267581646277890]
def L58 : List ℕ := [102259067712275539, 102208422542169699]
def L59 : List ℕ := [102270193728309836, 102220365799030516]
def L60 : List ℕ := [102288298908321214, 102204402804691524]
def L61 : List ℕ := [102345196903567486, 102230224228056934]
def L62 : List ℕ := [102273935044270744, 102218736371297126]
def L63 : List ℕ := [102285472703308457, 102255586120501692]
def L64 : List ℕ := [102231868539952943, 102207881660061484]
def L65 : List ℕ := [102268183632668604, 102208829139057281]
def L66 : List ℕ := [102292970428071397, 102270504414678863]
def L67 : List ℕ := [102327306914786221, 102220430655889243]
def T67 : List ℕ := [102220430655889243]
theorem blk50 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 20401 R5Row4bC.T50 = some L51 := by decide +kernel
theorem blk51 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 20901 L51 = some L52 := by decide +kernel
theorem blk52 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 21401 L52 = some L53 := by decide +kernel
theorem blk53 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 21901 L53 = some L54 := by decide +kernel
theorem blk54 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 22401 L54 = some L55 := by decide +kernel
theorem blk55 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 22901 L55 = some L56 := by decide +kernel
theorem blk56 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 23401 L56 = some L57 := by decide +kernel
theorem blk57 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 23901 L57 = some L58 := by decide +kernel
theorem blk58 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 24401 L58 = some L59 := by decide +kernel
theorem blk59 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 24901 L59 = some L60 := by decide +kernel
theorem blk60 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 25401 L60 = some L61 := by decide +kernel
theorem blk61 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 25901 L61 = some L62 := by decide +kernel
theorem blk62 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 26401 L62 = some L63 := by decide +kernel
theorem blk63 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 26901 L63 = some L64 := by decide +kernel
theorem blk64 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 27401 L64 = some L65 := by decide +kernel
theorem blk65 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 500 27901 L65 = some L66 := by decide +kernel
theorem blk66 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bC.ds18 200 28401 L66 = some L67 := by decide +kernel
theorem c51 : CovAll R5Row4bC.ds18 20900 L51 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (R5Row4bC.c50t) blk50
theorem c52 : CovAll R5Row4bC.ds18 21400 L52 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c51) blk51
theorem c53 : CovAll R5Row4bC.ds18 21900 L53 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c52) blk52
theorem c54 : CovAll R5Row4bC.ds18 22400 L54 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c53) blk53
theorem c55 : CovAll R5Row4bC.ds18 22900 L55 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c54) blk54
theorem c56 : CovAll R5Row4bC.ds18 23400 L56 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c55) blk55
theorem c57 : CovAll R5Row4bC.ds18 23900 L57 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c56) blk56
theorem c58 : CovAll R5Row4bC.ds18 24400 L58 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c57) blk57
theorem c59 : CovAll R5Row4bC.ds18 24900 L59 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c58) blk58
theorem c60 : CovAll R5Row4bC.ds18 25400 L60 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c59) blk59
theorem c61 : CovAll R5Row4bC.ds18 25900 L61 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c60) blk60
theorem c62 : CovAll R5Row4bC.ds18 26400 L62 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c61) blk61
theorem c63 : CovAll R5Row4bC.ds18 26900 L63 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c62) blk62
theorem c64 : CovAll R5Row4bC.ds18 27400 L64 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c63) blk63
theorem c65 : CovAll R5Row4bC.ds18 27900 L65 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c64) blk64
theorem c66 : CovAll R5Row4bC.ds18 28400 L66 :=
  covAll_step R5Row4bC.ds18 _ 500 _ _ (c65) blk65
theorem c67 : CovAll R5Row4bC.ds18 28600 L67 :=
  covAll_step R5Row4bC.ds18 _ 200 _ _ (c66) blk66
theorem c67t : CovAll ds19 28600 T67 :=
  (covAll_cons c67).2

theorem eB7 : eNum 7 ≤ 139062108486 := by decide +kernel

end R5Row4bB

-- d = 7 (M = 28600)
theorem cov4b_d7 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 7 t :=
  R5Row4b.cov4b_gen 7 (by decide) (by decide) 28600 102327306914786221 139062108486 (by decide) ((R5Row4b.covAll_cons R5Row4bB.c67).1) R5Row4bB.eB7 (by decide +kernel)
