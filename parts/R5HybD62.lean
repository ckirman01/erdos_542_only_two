import parts.R5HybFrame

/-!
# R5HybD62 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD62`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D62.lean (frame copy dropped).  11 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD62_main`: statement of the old end theorem (premise h0 kept); windows t = 1848498 .. 1867189.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD62_blk0 : R5Hyb.hybChain 1848498 1117698987210404801548 [1850495] 1117702873353762077909 = true := by decide +kernel

theorem hybD62_blk1 : R5Hyb.hybChain 1850495 1117702873353762077909 [1852215] 1117712031006597977484 = true := by decide +kernel

theorem hybD62_blk2 : R5Hyb.hybChain 1852215 1117712031006597977484 [1853886] 1117717418082465571512 = true := by decide +kernel

theorem hybD62_blk3 : R5Hyb.hybChain 1853886 1117717418082465571512 [1855434] 1117716369243653806618 = true := by decide +kernel

theorem hybD62_blk4 : R5Hyb.hybChain 1855434 1117716369243653806618 [1857054] 1117715781829619680180 = true := by decide +kernel

theorem hybD62_blk5 : R5Hyb.hybChain 1857054 1117715781829619680180 [1858638] 1117724920565930636888 = true := by decide +kernel

theorem hybD62_blk6 : R5Hyb.hybChain 1858638 1117724920565930636888 [1860395] 1117716918353186748675 = true := by decide +kernel

theorem hybD62_blk7 : R5Hyb.hybChain 1860395 1117716918353186748675 [1862263] 1117714956042168553390 = true := by decide +kernel

theorem hybD62_blk8 : R5Hyb.hybChain 1862263 1117714956042168553390 [1863835] 1117728096400741295948 = true := by decide +kernel

theorem hybD62_blk9 : R5Hyb.hybChain 1863835 1117728096400741295948 [1865418] 1117727084340228096925 = true := by decide +kernel

theorem hybD62_blk10 : R5Hyb.hybChain 1865418 1117727084340228096925 [1867190] 1117720481623232214487 = true := by decide +kernel

theorem hybD62_main (h0 : (1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1848498 - 1)) :
    (∀ t, 1848498 ≤ t → t ≤ 1867189 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1867189) :=
  R5Hyb.hyb_blocks_end 1848498 1117698987210404801548 1867189 1117720481623232214487
    [([1850495], 1117702873353762077909), ([1852215], 1117712031006597977484), ([1853886], 1117717418082465571512), ([1855434], 1117716369243653806618), ([1857054], 1117715781829619680180), ([1858638], 1117724920565930636888), ([1860395], 1117716918353186748675), ([1862263], 1117714956042168553390), ([1863835], 1117728096400741295948), ([1865418], 1117727084340228096925), ([1867190], 1117720481623232214487)]
    ⟨hybD62_blk0, hybD62_blk1, hybD62_blk2, hybD62_blk3, hybD62_blk4, hybD62_blk5, hybD62_blk6, hybD62_blk7, hybD62_blk8, hybD62_blk9, hybD62_blk10, trivial⟩ rfl rfl h0
