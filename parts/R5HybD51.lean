import parts.R5HybFrame

/-!
# R5HybD51 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD51`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D51.lean (frame copy dropped).  5 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD51_main`: statement of the old end theorem (premise h0 kept); windows t = 1640622 .. 1659905.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD51_blk0 : R5Hyb.hybChain 1640622 1117728032492614358696 [1644734] 1117735994747072442564 = true := by decide +kernel

theorem hybD51_blk1 : R5Hyb.hybChain 1644734 1117735994747072442564 [1648194] 1117702453834365939017 = true := by decide +kernel

theorem hybD51_blk2 : R5Hyb.hybChain 1648194 1117702453834365939017 [1651992] 1117698922004914032806 = true := by decide +kernel

theorem hybD51_blk3 : R5Hyb.hybChain 1651992 1117698922004914032806 [1655838] 1117726435580956533517 = true := by decide +kernel

theorem hybD51_blk4 : R5Hyb.hybChain 1655838 1117726435580956533517 [1659906] 1117727796554680223622 = true := by decide +kernel

theorem hybD51_main (h0 : (1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1640622 - 1)) :
    (∀ t, 1640622 ≤ t → t ≤ 1659905 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1659905) :=
  R5Hyb.hyb_blocks_end 1640622 1117728032492614358696 1659905 1117727796554680223622
    [([1644734], 1117735994747072442564), ([1648194], 1117702453834365939017), ([1651992], 1117698922004914032806), ([1655838], 1117726435580956533517), ([1659906], 1117727796554680223622)]
    ⟨hybD51_blk0, hybD51_blk1, hybD51_blk2, hybD51_blk3, hybD51_blk4, trivial⟩ rfl rfl h0
