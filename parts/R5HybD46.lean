import parts.R5HybFrame

/-!
# R5HybD46 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD46`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D46.lean (frame copy dropped).  6 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD46_main`: statement of the old end theorem (premise h0 kept); windows t = 1551318 .. 1568979.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD46_blk0 : R5Hyb.hybChain 1551318 1117722623099262782917 [1554522] 1117726607827419165788 = true := by decide +kernel

theorem hybD46_blk1 : R5Hyb.hybChain 1554522 1117726607827419165788 [1557366] 1117718768848297921282 = true := by decide +kernel

theorem hybD46_blk2 : R5Hyb.hybChain 1557366 1117718768848297921282 [1560652] 1117714026652114684714 = true := by decide +kernel

theorem hybD46_blk3 : R5Hyb.hybChain 1560652 1117714026652114684714 [1563822] 1117711951810274361511 = true := by decide +kernel

theorem hybD46_blk4 : R5Hyb.hybChain 1563822 1117711951810274361511 [1566474] 1117710150521910785116 = true := by decide +kernel

theorem hybD46_blk5 : R5Hyb.hybChain 1566474 1117710150521910785116 [1568980] 1117716177012021047781 = true := by decide +kernel

theorem hybD46_main (h0 : (1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1551318 - 1)) :
    (∀ t, 1551318 ≤ t → t ≤ 1568979 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1568979) :=
  R5Hyb.hyb_blocks_end 1551318 1117722623099262782917 1568979 1117716177012021047781
    [([1554522], 1117726607827419165788), ([1557366], 1117718768848297921282), ([1560652], 1117714026652114684714), ([1563822], 1117711951810274361511), ([1566474], 1117710150521910785116), ([1568980], 1117716177012021047781)]
    ⟨hybD46_blk0, hybD46_blk1, hybD46_blk2, hybD46_blk3, hybD46_blk4, hybD46_blk5, trivial⟩ rfl rfl h0
