module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Real.Archimedean
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
public import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
public import TauCeti.NumberTheory.Mertens
public import parts.R5HTail
public import parts.R5WinFrame
public import parts.R5Budget20c

@[expose] public section

/-!
# R5L3Final
-/

theorem l3_tail_for_close :
    ∃ ft : ℝ → ℝ, AntitoneOn ft (Set.Ioi (21 / 5)) ∧ (∀ r, 21 / 5 < r → 0 ≤ ft r) ∧
      (∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) ∧ MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5)) ∧
      (∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ 598 / 10000) ∧ Budget20c.HTail w2D ft :=
  l3_tail_final

