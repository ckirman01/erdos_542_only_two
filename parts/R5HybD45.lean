import parts.R5HybFrame

/-!
# R5HybD45 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD45`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D45.lean (frame copy dropped).  5 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD45_main`: statement of the old end theorem (premise h0 kept); windows t = 1534148 .. 1551317.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD45_blk0 : R5Hyb.hybChain 1534148 1117735082020044165253 [1538037] 1117727412734601271080 = true := by decide +kernel

theorem hybD45_blk1 : R5Hyb.hybChain 1538037 1117727412734601271080 [1541478] 1117713761149336563921 = true := by decide +kernel

theorem hybD45_blk2 : R5Hyb.hybChain 1541478 1117713761149336563921 [1544898] 1117707170518847744179 = true := by decide +kernel

theorem hybD45_blk3 : R5Hyb.hybChain 1544898 1117707170518847744179 [1548102] 1117702854827949890313 = true := by decide +kernel

theorem hybD45_blk4 : R5Hyb.hybChain 1548102 1117702854827949890313 [1551318] 1117722623099262782917 = true := by decide +kernel

theorem hybD45_main (h0 : (1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1534148 - 1)) :
    (∀ t, 1534148 ≤ t → t ≤ 1551317 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1551317) :=
  R5Hyb.hyb_blocks_end 1534148 1117735082020044165253 1551317 1117722623099262782917
    [([1538037], 1117727412734601271080), ([1541478], 1117713761149336563921), ([1544898], 1117707170518847744179), ([1548102], 1117702854827949890313), ([1551318], 1117722623099262782917)]
    ⟨hybD45_blk0, hybD45_blk1, hybD45_blk2, hybD45_blk3, hybD45_blk4, trivial⟩ rfl rfl h0
