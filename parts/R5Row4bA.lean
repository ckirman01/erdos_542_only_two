module

public import Mathlib.Algebra.BigOperators.Field
public import parts.R5Rc
public import parts.R5T4bFrame
public import parts.R5Row4bFrame
public import parts.R5Row4bB

@[expose] public section

/-!
# R5Row4bA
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
