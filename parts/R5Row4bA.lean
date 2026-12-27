import Mathlib.Algebra.BigOperators.Field
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5Row4bFrame
import parts.R5Row4bB

/-!
# R5Row4bA (task t90), module `parts.r5p5b.R5Row4bA`
Root theorems `cov4b_dD : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b D t` for D = 5  (statements = old Row4b files, text of parts/divscan4b/DivScan4b.lean).
Imports: R5Rc, R5T4bFrame, R5Row4bFrame, R5Row4bB.
The shared divisor scan of old t76 is cut along the chain of blocks: this module holds the blocks blk67 .. blk70
(`R5SF.scanAll 100000000000 Wq ends lo1 ds N0 ... = some L`, one `decide +kernel` each, <= 500 steps), the chain theorems c<K> : CovAll ds M L<K>
(`R5Row4b.covAll_step`), and per divisor `eB<D> : eNum D <= B` (`decide +kernel`) and the root theorem (`R5Row4b.cov4b_gen`).  Names of the chain (dsK, LK, TK,
blkK, cK, cKt) are in `namespace R5Row4bA`; later modules of the chain use them qualified.  The divisors whose scan ends inside the blocks of another module
use that module's chain theorem.
BUILT: lean -o against real oleans: 15.4 s wall, peak RSS 4,777,448 KB
-/

namespace R5Row4bA

open R5Row4b

def L68 : List ℕ := [102221168574263194]
def L69 : List ℕ := [102226469074493470]
def L70 : List ℕ := [102186436016998308]
def L71 : List ℕ := [102245100631452126]
theorem blk67 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bB.ds19 500 28601 R5Row4bB.T67 = some L68 := by decide +kernel
theorem blk68 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bB.ds19 500 29101 L68 = some L69 := by decide +kernel
theorem blk69 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bB.ds19 500 29601 L69 = some L70 := by decide +kernel
theorem blk70 : R5SF.scanAll 100000000000 Wq ends lo1 R5Row4bB.ds19 400 30101 L70 = some L71 := by decide +kernel
theorem c68 : CovAll R5Row4bB.ds19 29100 L68 :=
  covAll_step R5Row4bB.ds19 _ 500 _ _ (R5Row4bB.c67t) blk67
theorem c69 : CovAll R5Row4bB.ds19 29600 L69 :=
  covAll_step R5Row4bB.ds19 _ 500 _ _ (c68) blk68
theorem c70 : CovAll R5Row4bB.ds19 30100 L70 :=
  covAll_step R5Row4bB.ds19 _ 500 _ _ (c69) blk69
theorem c71 : CovAll R5Row4bB.ds19 30500 L71 :=
  covAll_step R5Row4bB.ds19 _ 400 _ _ (c70) blk70

theorem eB5 : eNum 5 ≤ 142191462010 := by decide +kernel

end R5Row4bA

-- d = 5 (M = 30500)
theorem cov4b_d5 : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b 5 t :=
  R5Row4b.cov4b_gen 5 (by decide) (by decide) 30500 102245100631452126 142191462010 (by decide) ((R5Row4b.covAll_cons R5Row4bA.c71).1) R5Row4bA.eB5 (by decide +kernel)
