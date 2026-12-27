import parts.R5HybFrame

/-!
# R5HybD56 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD56`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D56.lean (frame copy dropped).  8 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD56_main`: statement of the old end theorem (premise h0 kept); windows t = 1733718 .. 1753299.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD56_blk0 : R5Hyb.hybChain 1733718 1117719753328975792892 [1736358] 1117720200467037870335 = true := by decide +kernel

theorem hybD56_blk1 : R5Hyb.hybChain 1736358 1117720200467037870335 [1739116] 1117725224869630667670 = true := by decide +kernel

theorem hybD56_blk2 : R5Hyb.hybChain 1739116 1117725224869630667670 [1741388] 1117716162385900853459 = true := by decide +kernel

theorem hybD56_blk3 : R5Hyb.hybChain 1741388 1117716162385900853459 [1743770] 1117721151224765964363 = true := by decide +kernel

theorem hybD56_blk4 : R5Hyb.hybChain 1743770 1117721151224765964363 [1746138] 1117718214637031660004 = true := by decide +kernel

theorem hybD56_blk5 : R5Hyb.hybChain 1746138 1117718214637031660004 [1748684] 1117727206050855560677 = true := by decide +kernel

theorem hybD56_blk6 : R5Hyb.hybChain 1748684 1117727206050855560677 [1750782] 1117718613931451128553 = true := by decide +kernel

theorem hybD56_blk7 : R5Hyb.hybChain 1750782 1117718613931451128553 [1753300] 1117716852327976484305 = true := by decide +kernel

theorem hybD56_main (h0 : (1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1733718 - 1)) :
    (∀ t, 1733718 ≤ t → t ≤ 1753299 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1753299) :=
  R5Hyb.hyb_blocks_end 1733718 1117719753328975792892 1753299 1117716852327976484305
    [([1736358], 1117720200467037870335), ([1739116], 1117725224869630667670), ([1741388], 1117716162385900853459), ([1743770], 1117721151224765964363), ([1746138], 1117718214637031660004), ([1748684], 1117727206050855560677), ([1750782], 1117718613931451128553), ([1753300], 1117716852327976484305)]
    ⟨hybD56_blk0, hybD56_blk1, hybD56_blk2, hybD56_blk3, hybD56_blk4, hybD56_blk5, hybD56_blk6, hybD56_blk7, trivial⟩ rfl rfl h0
