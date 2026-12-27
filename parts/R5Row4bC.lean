import Mathlib.Algebra.BigOperators.Field
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Row4bFrame
import parts.R5Row4bD

/-!
# R5Row4bC (task t90), module `parts.r5p5b.R5Row4bC`
Root theorems `cov4b_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b D t` for D = 3 2  (statements = old Row4b files, text of parts/divscan4b/DivScan4b.lean).
Imports: R5Rc, R5T4bFrame, R5Row4bFrame, R5Row4bD.
The shared divisor scan of old t76 is cut along the chain of blocks: this module holds the blocks blk27 .. blk49
(`R5SF.scanAll 100000000000 Wq ends lo1 ds N0 ... = some L`, one `decide +kernel` each, <= 500 steps), the chain theorems c<K> : CovAll ds M L<K>
(`R5Row4b.covAll_step`), and per divisor `eB<D> : eNum D <= B` (`decide +kernel`) and the root theorem (`R5Row4b.cov4b_gen`).  Names of the chain (dsK, LK, TK,
blkK, cK, cKt) are in `namespace R5Row4bC`; later modules of the chain use them qualified.  The divisors whose scan ends inside the blocks of another module
use that module's chain theorem.
BUILT: lean -o against real oleans: 51.5 s wall, peak RSS 5,168,040 KB
-/

namespace R5Row4bC

open R5Row4b

def ds18 : List ℕ := [7, 5]
def L28 : List ℕ := [103138188032658309, 102119418010897592, 102167145501227727]
def L29 : List ℕ := [103118079187232798, 102231249423528072, 102089419481278482]
def L30 : List ℕ := [103083969061149900, 102283166967409057, 102193199716576103]
def L31 : List ℕ := [103185505970049067, 102376996403657735, 102252215283467438]
def L32 : List ℕ := [103183793014863056, 102244763730069984, 102275706924327159]
def L33 : List ℕ := [103101847645208480, 102354672379123365, 102243892944933757]
def L34 : List ℕ := [103068961998066656, 102280740447159028, 102177833874565262]
def L35 : List ℕ := [103114271954979582, 102322969156122206, 102241006692248160]
def L36 : List ℕ := [103049025405884685, 102384195175851771, 102181826918973629]
def L37 : List ℕ := [103127629579745966, 102171468151804811, 102249650867162884]
def L38 : List ℕ := [103100049525115057, 102333270582647069, 102232103053786388]
def L39 : List ℕ := [103137454488495741, 102227927918892548, 102188045275496878]
def L40 : List ℕ := [103125056802317112, 102202334310123776, 102231841833245594]
def L41 : List ℕ := [103143118849905413, 102354015907251581, 102242194728764070]
def L42 : List ℕ := [103117886547800161, 102158711050934198, 102172451585860263]
def L43 : List ℕ := [103097559371679087, 102315090846828479, 102255905231745089]
def L44 : List ℕ := [103035295817834894, 102212382032152864, 102216482307919064]
def L45 : List ℕ := [103145191441949060, 102249549783017656, 102196929840584157]
def L46 : List ℕ := [103090464397073938, 102316075390805130, 102191634336471085]
def L47 : List ℕ := [103109961980819900, 102300562343273537, 102256524646012853]
def L48 : List ℕ := [103148731874137988, 102268262423918510, 102210095433451404]
def L49 : List ℕ := [103078678434151486, 102363622624862099, 102255819236108301]
def L50 : List ℕ := [103102250706902181, 102248089278019249, 102214220471200233]
def T50 : List ℕ := [102248089278019249, 102214220471200233]
theorem blk27 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 9101 R5Row4bD.T27 = some L28 := by decide +kernel
theorem blk28 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 9601 L28 = some L29 := by decide +kernel
theorem blk29 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 10101 L29 = some L30 := by decide +kernel
theorem blk30 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 10601 L30 = some L31 := by decide +kernel
theorem blk31 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 11101 L31 = some L32 := by decide +kernel
theorem blk32 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 11601 L32 = some L33 := by decide +kernel
theorem blk33 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 12101 L33 = some L34 := by decide +kernel
theorem blk34 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 12601 L34 = some L35 := by decide +kernel
theorem blk35 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 13101 L35 = some L36 := by decide +kernel
theorem blk36 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 13601 L36 = some L37 := by decide +kernel
theorem blk37 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 14101 L37 = some L38 := by decide +kernel
theorem blk38 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 14601 L38 = some L39 := by decide +kernel
theorem blk39 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 15101 L39 = some L40 := by decide +kernel
theorem blk40 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 15601 L40 = some L41 := by decide +kernel
theorem blk41 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 16101 L41 = some L42 := by decide +kernel
theorem blk42 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 16601 L42 = some L43 := by decide +kernel
theorem blk43 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 17101 L43 = some L44 := by decide +kernel
theorem blk44 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 17601 L44 = some L45 := by decide +kernel
theorem blk45 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 18101 L45 = some L46 := by decide +kernel
theorem blk46 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 18601 L46 = some L47 := by decide +kernel
theorem blk47 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 19101 L47 = some L48 := by decide +kernel
theorem blk48 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 500 19601 L48 = some L49 := by decide +kernel
theorem blk49 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bD.ds17 300 20101 L49 = some L50 := by decide +kernel
theorem c28 : CovAll R5Row4bD.ds17 9600 L28 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (R5Row4bD.c27t) blk27
theorem c29 : CovAll R5Row4bD.ds17 10100 L29 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c28) blk28
theorem c30 : CovAll R5Row4bD.ds17 10600 L30 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c29) blk29
theorem c31 : CovAll R5Row4bD.ds17 11100 L31 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c30) blk30
theorem c32 : CovAll R5Row4bD.ds17 11600 L32 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c31) blk31
theorem c33 : CovAll R5Row4bD.ds17 12100 L33 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c32) blk32
theorem c34 : CovAll R5Row4bD.ds17 12600 L34 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c33) blk33
theorem c35 : CovAll R5Row4bD.ds17 13100 L35 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c34) blk34
theorem c36 : CovAll R5Row4bD.ds17 13600 L36 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c35) blk35
theorem c37 : CovAll R5Row4bD.ds17 14100 L37 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c36) blk36
theorem c38 : CovAll R5Row4bD.ds17 14600 L38 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c37) blk37
theorem c39 : CovAll R5Row4bD.ds17 15100 L39 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c38) blk38
theorem c40 : CovAll R5Row4bD.ds17 15600 L40 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c39) blk39
theorem c41 : CovAll R5Row4bD.ds17 16100 L41 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c40) blk40
theorem c42 : CovAll R5Row4bD.ds17 16600 L42 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c41) blk41
theorem c43 : CovAll R5Row4bD.ds17 17100 L43 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c42) blk42
theorem c44 : CovAll R5Row4bD.ds17 17600 L44 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c43) blk43
theorem c45 : CovAll R5Row4bD.ds17 18100 L45 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c44) blk44
theorem c46 : CovAll R5Row4bD.ds17 18600 L46 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c45) blk45
theorem c47 : CovAll R5Row4bD.ds17 19100 L47 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c46) blk46
theorem c48 : CovAll R5Row4bD.ds17 19600 L48 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c47) blk47
theorem c49 : CovAll R5Row4bD.ds17 20100 L49 :=
  covAll_step R5Row4bD.ds17 _ 500 _ _ (c48) blk48
theorem c50 : CovAll R5Row4bD.ds17 20400 L50 :=
  covAll_step R5Row4bD.ds17 _ 300 _ _ (c49) blk49
theorem c50t : CovAll ds18 20400 T50 :=
  (covAll_cons c50).2

theorem eB3 : eNum 3 ≤ 132415855218 := by decide +kernel
theorem eB2 : eNum 2 ≤ 193310323540 := by decide +kernel

end R5Row4bC

-- d = 3 (M = 20400)
theorem cov4b_d3 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 3 t :=
  R5Row4b.cov4b_gen 3 (by decide) (by decide) 20400 103102250706902181 132415855218 (by decide) ((R5Row4b.covAll_cons R5Row4bC.c50).1) R5Row4bC.eB3 (by decide +kernel)

-- d = 2 (M = 8800)
theorem cov4b_d2 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 2 t :=
  R5Row4b.cov4b_gen 2 (by decide) (by decide) 8800 110482807937562473 193310323540 (by decide) ((R5Row4b.covAll_cons R5Row4bD.c26).1) R5Row4bC.eB2 (by decide +kernel)
