import parts.R5HybFrame

/-!
# R5HybD65 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD65`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D65.lean, parts/hybD/D66.lean, parts/hybD/D67.lean (frame copy dropped).  13 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD65_main`, `hybD66_main`, `hybD67_main`: statement of the old end theorem (premise h0 kept); windows t = 1904774 .. 1950000.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD65_blk0 : R5Hyb.hybChain 1904774 1117722063405215905937 [1907178] 1117720917872020779418 = true := by decide +kernel

theorem hybD65_blk1 : R5Hyb.hybChain 1907178 1117720917872020779418 [1910226] 1117719709343268751482 = true := by decide +kernel

theorem hybD65_blk2 : R5Hyb.hybChain 1910226 1117719709343268751482 [1913802] 1117716338547991531249 = true := by decide +kernel

theorem hybD65_blk3 : R5Hyb.hybChain 1913802 1117716338547991531249 [1916726] 1117713294012209974668 = true := by decide +kernel

theorem hybD65_blk4 : R5Hyb.hybChain 1916726 1117713294012209974668 [1920774] 1117714873125947383878 = true := by decide +kernel

theorem hybD65_blk5 : R5Hyb.hybChain 1920774 1117714873125947383878 [1924666] 1117708993267299710204 = true := by decide +kernel

theorem hybD65_main (h0 : (1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1904774 - 1)) :
    (∀ t, 1904774 ≤ t → t ≤ 1924665 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1924665) :=
  R5Hyb.hyb_blocks_end 1904774 1117722063405215905937 1924665 1117708993267299710204
    [([1907178], 1117720917872020779418), ([1910226], 1117719709343268751482), ([1913802], 1117716338547991531249), ([1916726], 1117713294012209974668), ([1920774], 1117714873125947383878), ([1924666], 1117708993267299710204)]
    ⟨hybD65_blk0, hybD65_blk1, hybD65_blk2, hybD65_blk3, hybD65_blk4, hybD65_blk5, trivial⟩ rfl rfl h0

theorem hybD66_blk0 : R5Hyb.hybChain 1924666 1117708993267299710204 [1928479] 1117729081988661605033 = true := by decide +kernel

theorem hybD66_blk1 : R5Hyb.hybChain 1928479 1117729081988661605033 [1933122] 1117709310467885623978 = true := by decide +kernel

theorem hybD66_blk2 : R5Hyb.hybChain 1933122 1117709310467885623978 [1937715] 1117713590000498324505 = true := by decide +kernel

theorem hybD66_blk3 : R5Hyb.hybChain 1937715 1117713590000498324505 [1942028] 1117713178779817647734 = true := by decide +kernel

theorem hybD66_main (h0 : (1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1924666 - 1)) :
    (∀ t, 1924666 ≤ t → t ≤ 1942027 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1942027) :=
  R5Hyb.hyb_blocks_end 1924666 1117708993267299710204 1942027 1117713178779817647734
    [([1928479], 1117729081988661605033), ([1933122], 1117709310467885623978), ([1937715], 1117713590000498324505), ([1942028], 1117713178779817647734)]
    ⟨hybD66_blk0, hybD66_blk1, hybD66_blk2, hybD66_blk3, trivial⟩ rfl rfl h0

theorem hybD67_blk0 : R5Hyb.hybChain 1942028 1117713178779817647734 [1945986] 1117712695844765679986 = true := by decide +kernel

theorem hybD67_blk1 : R5Hyb.hybChain 1945986 1117712695844765679986 [1949870] 1117711861983493838249 = true := by decide +kernel

theorem hybD67_blk2 : R5Hyb.hybChain 1949870 1117711861983493838249 [1950001] 1117717903900537644748 = true := by decide +kernel

theorem hybD67_main (h0 : (1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1942028 - 1)) :
    (∀ t, 1942028 ≤ t → t ≤ 1950000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717903900537644748 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1950000) :=
  R5Hyb.hyb_blocks_end 1942028 1117713178779817647734 1950000 1117717903900537644748
    [([1945986], 1117712695844765679986), ([1949870], 1117711861983493838249), ([1950001], 1117717903900537644748)]
    ⟨hybD67_blk0, hybD67_blk1, hybD67_blk2, trivial⟩ rfl rfl h0
