module

public import parts.R5WinSteps

@[expose] public section

/-!
# R5WinMid
-/



section PP
open Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace MertensPowers

open MertensS (S)

/-! ## Items 2 and 3: the Mertens limit as a named hypothesis, and S_limit -/

end MertensPowers

end PP

/-! ## Part 2 of the file: `mertens_product` and the bound `hbr` -/

/-! ## Part 3 of the file: a numeric upper bound for γ, and `hbr` -/

/-! ## Part 4 of the file: `hbr` -/

/-! ## The two premises as theorems of the library -/

open Finset Chebyshev
open Finset Chebyshev


-- ===== the window bound with the variable lower pair, t0 = 20 =====



-- ===== hD0 =====

/-! ## The premises from the library -/


/-! ## upper bound for log by the artanh series -/

-- ===== numerics of the mid window, `2 ≤ r ≤ 3` =====

-- ===== final step function and theorems =====

theorem mid_chk_true : R1W.midChk R1W.vLast R1W.midNodes 2 = true := by decide +kernel
theorem mid_last : R1W.lastM R1W.midNodes 2 = 3 := by decide +kernel
theorem mid_ne : R1W.midNodes ≠ [] := by decide +kernel
theorem far_first : R1W.farVal (9 / 5) + 1 / 10 ^ 7 ≤ R1W.vFirst := by decide +kernel

theorem w20_mid_hD_d0 :
    (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ 3 → w2D (r * t) t ≤ fAll r) ∧
    (∀ r : ℝ, 1 ≤ r → r ≤ 3 →
      w2D (r * 20) 20 ≤ fAll r - 3 / 100 * Real.exp (-(20 * (r - 1)))) := by
  have key : ∀ r : ℝ, 9 / 5 ≤ r → r ≤ 3 →
      (∀ t : ℝ, 20 ≤ t → w2D (r * t) t ≤ fAll r) ∧
      w2D (r * 20) 20 ≤ fAll r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
    intro r h1 h3
    have hk := R1W.kappa_small h1
    have hlt : ¬ r < 9 / 5 := not_lt.2 h1
    have hf : fAll r = fMid r := by simp only [fAll, if_neg hlt]
    rw [hf]
    by_cases h2 : r < 2
    · have hfm : fMid r = (R1W.vFirst : ℝ) := by simp only [fMid, if_pos h2]
      rw [hfm]
      have hv : (R1W.farVal (9 / 5) : ℝ) + 1 / 10 ^ 7 ≤ (R1W.vFirst : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).2 far_first
        push_cast at this
        exact this
      have h9 : ((9 / 5 : ℚ) : ℝ) ≤ r := by push_cast; exact h1
      refine ⟨fun t ht => ?_, ?_⟩
      · exact (R1W.far_bound thetaL_lib LibBridge.hbr levelsOK_lib (a := 9 / 5) (by norm_num) ht h9
          h2.le).trans (by linarith)
      · exact (R1W.far_bound thetaL_lib LibBridge.hbr levelsOK_lib (a := 9 / 5) (by norm_num)
          (le_refl (20 : ℝ)) h9 h2.le).trans (by linarith)
    · have hfm : fMid r = w2StepAux (R1W.midProj R1W.midNodes) 2 R1W.vLast 0 r := by
        simp only [fMid, if_neg h2]
      rw [hfm]
      have hl : (R1W.lastM R1W.midNodes 2 : ℝ) = 3 := by rw [mid_last]; norm_num
      exact R1W.midChk_ok thetaL_lib LibBridge.hbr levelsOK2_lib R1W.vLast R1W.midNodes 2
        mid_chk_true (le_refl _) r (by push_cast; linarith [not_lt.1 h2]) (by rw [hl]; exact h3)
        mid_ne
  refine ⟨fun t ht r h1 h3 => ?_, fun r h1 h3 => ?_⟩
  · by_cases hlt : r < 9 / 5
    · have := w20_hD_final 0 0 t ht r h1 (by linarith)
      have hf : fAll r = max (w2Step R1W.nodes20d 0 0 r) (R1W.vFirst : ℝ) := by
        simp only [fAll, if_pos hlt]
      rw [hf]; exact this.trans (le_max_left _ _)
    · exact (key r (not_lt.1 hlt) h3).1 t ht
  · by_cases hlt : r < 9 / 5
    · have := w20_hD0_final 0 0 r h1 (by linarith)
      have hf : fAll r = max (w2Step R1W.nodes20d 0 0 r) (R1W.vFirst : ℝ) := by
        simp only [fAll, if_pos hlt]
      rw [hf]; linarith [le_max_left (w2Step R1W.nodes20d 0 0 r) (R1W.vFirst : ℝ)]
    · exact (key r (not_lt.1 hlt) h3).2


