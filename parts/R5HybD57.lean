import parts.R5HybFrame

/-!
# R5HybD57 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD57`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D57.lean (frame copy dropped).  10 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD57_main`: statement of the old end theorem (premise h0 kept); windows t = 1753300 .. 1773005.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD57_blk0 : R5Hyb.hybChain 1753300 1117716852327976484305 [1755475] 1117717211588156527839 = true := by decide +kernel

theorem hybD57_blk1 : R5Hyb.hybChain 1755475 1117717211588156527839 [1758028] 1117709656084107894496 = true := by decide +kernel

theorem hybD57_blk2 : R5Hyb.hybChain 1758028 1117709656084107894496 [1759962] 1117707893860340975326 = true := by decide +kernel

theorem hybD57_blk3 : R5Hyb.hybChain 1759962 1117707893860340975326 [1762014] 1117717132895141954366 = true := by decide +kernel

theorem hybD57_blk4 : R5Hyb.hybChain 1762014 1117717132895141954366 [1764011] 1117713132594748541436 = true := by decide +kernel

theorem hybD57_blk5 : R5Hyb.hybChain 1764011 1117713132594748541436 [1765848] 1117714408499106466067 = true := by decide +kernel

theorem hybD57_blk6 : R5Hyb.hybChain 1765848 1117714408499106466067 [1767786] 1117713557796385762512 = true := by decide +kernel

theorem hybD57_blk7 : R5Hyb.hybChain 1767786 1117713557796385762512 [1769128] 1117715726469714507303 = true := by decide +kernel

theorem hybD57_blk8 : R5Hyb.hybChain 1769128 1117715726469714507303 [1771213] 1117729287050124445967 = true := by decide +kernel

theorem hybD57_blk9 : R5Hyb.hybChain 1771213 1117729287050124445967 [1773006] 1117725602251877162386 = true := by decide +kernel

theorem hybD57_main (h0 : (1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1753300 - 1)) :
    (∀ t, 1753300 ≤ t → t ≤ 1773005 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1773005) :=
  R5Hyb.hyb_blocks_end 1753300 1117716852327976484305 1773005 1117725602251877162386
    [([1755475], 1117717211588156527839), ([1758028], 1117709656084107894496), ([1759962], 1117707893860340975326), ([1762014], 1117717132895141954366), ([1764011], 1117713132594748541436), ([1765848], 1117714408499106466067), ([1767786], 1117713557796385762512), ([1769128], 1117715726469714507303), ([1771213], 1117729287050124445967), ([1773006], 1117725602251877162386)]
    ⟨hybD57_blk0, hybD57_blk1, hybD57_blk2, hybD57_blk3, hybD57_blk4, hybD57_blk5, hybD57_blk6, hybD57_blk7, hybD57_blk8, hybD57_blk9, trivial⟩ rfl rfl h0
