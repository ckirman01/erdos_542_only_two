import parts.R5HybFrame

/-!
# R5HybD53 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD53`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D53.lean (frame copy dropped).  6 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD53_main`: statement of the old end theorem (premise h0 kept); windows t = 1677652 .. 1696174.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD53_blk0 : R5Hyb.hybChain 1677652 1117719192540969064511 [1681162] 1117722355256998252698 = true := by decide +kernel

theorem hybD53_blk1 : R5Hyb.hybChain 1681162 1117722355256998252698 [1683665] 1117727691102281578715 = true := by decide +kernel

theorem hybD53_blk2 : R5Hyb.hybChain 1683665 1117727691102281578715 [1686580] 1117717935596902015631 = true := by decide +kernel

theorem hybD53_blk3 : R5Hyb.hybChain 1686580 1117717935596902015631 [1689685] 1117716599752921291163 = true := by decide +kernel

theorem hybD53_blk4 : R5Hyb.hybChain 1689685 1117716599752921291163 [1692906] 1117704459814451331115 = true := by decide +kernel

theorem hybD53_blk5 : R5Hyb.hybChain 1692906 1117704459814451331115 [1696175] 1117707685911251385002 = true := by decide +kernel

theorem hybD53_main (h0 : (1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1677652 - 1)) :
    (∀ t, 1677652 ≤ t → t ≤ 1696174 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1696174) :=
  R5Hyb.hyb_blocks_end 1677652 1117719192540969064511 1696174 1117707685911251385002
    [([1681162], 1117722355256998252698), ([1683665], 1117727691102281578715), ([1686580], 1117717935596902015631), ([1689685], 1117716599752921291163), ([1692906], 1117704459814451331115), ([1696175], 1117707685911251385002)]
    ⟨hybD53_blk0, hybD53_blk1, hybD53_blk2, hybD53_blk3, hybD53_blk4, hybD53_blk5, trivial⟩ rfl rfl h0
