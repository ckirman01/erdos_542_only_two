import Mathlib.Algebra.BigOperators.Field
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Row4bFrame
import parts.R5Row4bE

/-!
# R5Row4bD (task t90), module `parts.r5p5b.R5Row4bD`
Root theorems `cov4b_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b D t` for D = 21 15 35 105  (statements = old Row4b files, text of parts/divscan4b/DivScan4b.lean).
Imports: R5Rc, R5T4bFrame, R5Row4bFrame, R5Row4bE.
The shared divisor scan of old t76 is cut along the chain of blocks: this module holds the blocks blk15 .. blk26
(`R5SF.scanAll 100000000000 Wq ends lo1 ds N0 ... = some L`, one `decide +kernel` each, <= 500 steps), the chain theorems c<K> : CovAll ds M L<K>
(`R5Row4b.covAll_step`), and per divisor `eB<D> : eNum D <= B` (`decide +kernel`) and the root theorem (`R5Row4b.cov4b_gen`).  Names of the chain (dsK, LK, TK,
blkK, cK, cKt) are in `namespace R5Row4bD`; later modules of the chain use them qualified.  The divisors whose scan ends inside the blocks of another module
use that module's chain theorem.
BUILT: lean -o against real oleans: 69.1 s wall, peak RSS 5,133,184 KB
-/

namespace R5Row4bD

open R5Row4b

def ds14 : List ℕ := [15, 2, 21, 3, 7, 5]
def ds15 : List ℕ := [2, 21, 3, 7, 5]
def ds16 : List ℕ := [21, 3, 7, 5]
def ds17 : List ℕ := [3, 7, 5]
def L16 : List ℕ := [103985569642243062, 103842335664365203, 110557753353721902, 103848614982642696, 103093391490203332, 102381245454235546, 102260262940187037]
def L17 : List ℕ := [103930217026727930, 103582359898364096, 110411266953819339, 103890433393638616, 103160419064971408, 102198072837310064, 102187794557314239]
def L18 : List ℕ := [104090662765208937, 103909644731975428, 110696258249329285, 103987053911057505, 103326663495744320, 102460627694773550, 102293670548247403]
def L19 : List ℕ := [103887884648101767, 103635027840405640, 110695044102082836, 103756378394790630, 102997897875346251, 102198316673733757, 102118900078193408]
def L20 : List ℕ := [103889867263689840, 103746273985394188, 110599302515868664, 103765734598457433, 103293764564887624, 102221541894909830, 102094439856009585]
def L21 : List ℕ := [103898380930950933, 103746532827345808, 110325888350551260, 103764617540607539, 103197890815540591, 102266908058853204, 102129695471810016]
def L22 : List ℕ := [104020105279516156, 103640855269285713, 110443312117006763, 103730051024890291, 103172684980855416, 102090900926383218, 102255051765545680]
def T22 : List ℕ := [103640855269285713, 110443312117006763, 103730051024890291, 103172684980855416, 102090900926383218, 102255051765545680]
def L23 : List ℕ := [103849994460138912, 110508495953081742, 103886418576876213, 103318021928739341, 102238908517914898, 102430003851146284]
def T23 : List ℕ := [110508495953081742, 103886418576876213, 103318021928739341, 102238908517914898, 102430003851146284]
def L24 : List ℕ := [110482611314734392, 103855414220969532, 103203600860451868, 102389836449691421, 102230343348808024]
def L25 : List ℕ := [110591008800126652, 103825884952640633, 103066834599796089, 102304786119398412, 102304333841678447]
def L26 : List ℕ := [110482807937562473, 103831247031582519, 103126211468402325, 102334532670878303, 102180779229829610]
def T26 : List ℕ := [103831247031582519, 103126211468402325, 102334532670878303, 102180779229829610]
def L27 : List ℕ := [103855231889459870, 103210580992716748, 102399020146182067, 102260473689022628]
def T27 : List ℕ := [103210580992716748, 102399020146182067, 102260473689022628]
theorem blk15 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 3801 R5Row4bE.T15 = some L16 := by decide +kernel
theorem blk16 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 4301 L16 = some L17 := by decide +kernel
theorem blk17 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 4801 L17 = some L18 := by decide +kernel
theorem blk18 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 5301 L18 = some L19 := by decide +kernel
theorem blk19 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 5801 L19 = some L20 := by decide +kernel
theorem blk20 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 6301 L20 = some L21 := by decide +kernel
theorem blk21 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bE.ds13 500 6801 L21 = some L22 := by decide +kernel
theorem blk22 : R5SF.scanAll 100000000000 Wq ends lo1 ds14 100 7301 T22 = some L23 := by decide +kernel
theorem blk23 : R5SF.scanAll 100000000000 Wq ends lo1 ds15 500 7401 T23 = some L24 := by decide +kernel
theorem blk24 : R5SF.scanAll 100000000000 Wq ends lo1 ds15 500 7901 L24 = some L25 := by decide +kernel
theorem blk25 : R5SF.scanAll 100000000000 Wq ends lo1 ds15 400 8401 L25 = some L26 := by decide +kernel
theorem blk26 : R5SF.scanAll 100000000000 Wq ends lo1 ds16 300 8801 T26 = some L27 := by decide +kernel
theorem c16 : CovAll R5Row4bE.ds13 4300 L16 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (R5Row4bE.c15t) blk15
theorem c17 : CovAll R5Row4bE.ds13 4800 L17 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c16) blk16
theorem c18 : CovAll R5Row4bE.ds13 5300 L18 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c17) blk17
theorem c19 : CovAll R5Row4bE.ds13 5800 L19 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c18) blk18
theorem c20 : CovAll R5Row4bE.ds13 6300 L20 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c19) blk19
theorem c21 : CovAll R5Row4bE.ds13 6800 L21 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c20) blk20
theorem c22 : CovAll R5Row4bE.ds13 7300 L22 :=
  covAll_step R5Row4bE.ds13 _ 500 _ _ (c21) blk21
theorem c22t : CovAll ds14 7300 T22 :=
  (covAll_cons c22).2
theorem c23 : CovAll ds14 7400 L23 :=
  covAll_step ds14 _ 100 _ _ (c22t) blk22
theorem c23t : CovAll ds15 7400 T23 :=
  (covAll_cons c23).2
theorem c24 : CovAll ds15 7900 L24 :=
  covAll_step ds15 _ 500 _ _ (c23t) blk23
theorem c25 : CovAll ds15 8400 L25 :=
  covAll_step ds15 _ 500 _ _ (c24) blk24
theorem c26 : CovAll ds15 8800 L26 :=
  covAll_step ds15 _ 400 _ _ (c25) blk25
theorem c26t : CovAll ds16 8800 T26 :=
  (covAll_cons c26).2
theorem c27 : CovAll ds16 9100 L27 :=
  covAll_step ds16 _ 300 _ _ (c26t) blk26
theorem c27t : CovAll ds17 9100 T27 :=
  (covAll_cons c27).2

theorem eB21 : eNum 21 ≤ 72713732070 := by decide +kernel
theorem eB15 : eNum 15 ≤ 58200582900 := by decide +kernel
theorem eB35 : eNum 35 ≤ 60871601210 := by decide +kernel
theorem eB105 : eNum 105 ≤ 26675822880 := by decide +kernel

end R5Row4bD

-- d = 21 (M = 9100)
theorem cov4b_d21 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 21 t :=
  R5Row4b.cov4b_gen 21 (by decide) (by decide) 9100 103855231889459870 72713732070 (by decide) ((R5Row4b.covAll_cons R5Row4bD.c27).1) R5Row4bD.eB21 (by decide +kernel)

-- d = 15 (M = 7400)
theorem cov4b_d15 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 15 t :=
  R5Row4b.cov4b_gen 15 (by decide) (by decide) 7400 103849994460138912 58200582900 (by decide) ((R5Row4b.covAll_cons R5Row4bD.c23).1) R5Row4bD.eB15 (by decide +kernel)

-- d = 35 (M = 7300)
theorem cov4b_d35 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 35 t :=
  R5Row4b.cov4b_gen 35 (by decide) (by decide) 7300 104020105279516156 60871601210 (by decide) ((R5Row4b.covAll_cons R5Row4bD.c22).1) R5Row4bD.eB35 (by decide +kernel)

-- d = 105 (M = 3500)
theorem cov4b_d105 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 105 t :=
  R5Row4b.cov4b_gen 105 (by decide) (by decide) 3500 103744483111537838 26675822880 (by decide) ((R5Row4b.covAll_cons (R5Row4b.covAll_cons R5Row4bE.c13).2).1) R5Row4bD.eB105 (by decide +kernel)
