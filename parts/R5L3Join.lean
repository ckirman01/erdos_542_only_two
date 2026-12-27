import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Archimedean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import PaperLib.NumberTheory.ArithmeticFunction.MoebiusSplitIdentity
import PaperLib.NumberTheory.ArithmeticFunction.VonMangoldtBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ExplicitPsiBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import TauCeti.NumberTheory.Mertens
import parts.R5L3Wire

/-!
# R5L3Join (task t97, package P9)   module `parts.r5p9.R5L3Join`
`JoinP.l3_inv_rows6_40` (L3Row40Prem): the L3 table invariant, rows 6..40, no premises (L3Final l.3195-3202).
-/

namespace JoinP


/-- **THE L3 TABLE INVARIANT, NO PREMISES**: rows `6 ≤ i ≤ 40`, columns `j ≤ 480`. -/
theorem l3_inv_rows6_40 (i : ℕ) (h6 : 6 ≤ i) (h40 : i ≤ 40) :
    ∀ j, j ≤ 480 → L3Inv l3wL l3wU i j :=
  l3w_main L3P.l3_ratio_premise L3P.l3_block_premise i h6 h40


end JoinP

