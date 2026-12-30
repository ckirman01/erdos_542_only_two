module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import parts.R5Rc
public import parts.R5ScanFrame
public import parts.R5T2Frame
public import parts.R5T2CostFrame

@[expose] public section

/-!
# R5T2Cost7
-/

namespace R5T2Cost7

open R5T2 R5T2Cost


def lens_21 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 384, 192, 192, 192, 192, 384, 192, 192, 384, 192, 384, 192, 192, 192, 192, 192, 384, 384, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 384, 384, 192, 192, 384, 384, 384]

theorem blk_21 : scanL 99995000000000000 1 lens_21 940896 99914594906446007 = some 99910462731584102 := by decide +kernel

theorem seg_21 : Seg 940896 99914594906446007 962976 99910462731584102 :=
  blk_step lens_21 940896 99914594906446007 962976 99910462731584102 (by decide +kernel) blk_21

def lens_22 : List ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 192, 192, 192, 384, 384, 384, 384, 192, 192, 192, 192, 192, 192, 384, 384, 192, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 192, 192, 192, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]

theorem blk_22 : scanL 99995000000000000 1 lens_22 962976 99910462731584102 = some 99905193826373687 := by decide +kernel

theorem seg_22 : Seg 962976 99910462731584102 988512 99905193826373687 :=
  blk_step lens_22 962976 99910462731584102 988512 99905193826373687 (by decide +kernel) blk_22

def lens_23 : List ℕ := [384, 384, 192, 384, 384, 384, 192, 384, 384, 192, 192, 384, 192, 384, 384, 384, 384, 384, 384, 384, 384, 192, 384, 192, 192, 384, 384, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 384, 192, 384, 192, 384, 384, 384, 192, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384, 384]

theorem blk_23 : scanL 99995000000000000 1 lens_23 988512 99905193826373687 = some 99909101206542336 := by decide +kernel

theorem seg_23 : Seg 988512 99905193826373687 1021344 99909101206542336 :=
  blk_step lens_23 988512 99905193826373687 1021344 99909101206542336 (by decide +kernel) blk_23

theorem seg_file : Seg 940896 99914594906446007 1021344 99909101206542336 :=
  (Seg_trans (Seg_trans seg_21 seg_22) seg_23)

end R5T2Cost7

theorem cost7_seg_file : R5T2Cost.Seg 940896 99914594906446007 1021344 99909101206542336 :=
  R5T2Cost7.seg_file
