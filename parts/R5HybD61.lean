import parts.R5HybFrame

/-!
# R5HybD61 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD61`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D61.lean (frame copy dropped).  8 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD61_main`: statement of the old end theorem (premise h0 kept); windows t = 1829679 .. 1848497.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD61_blk0 : R5Hyb.hybChain 1829679 1117707718349467644743 [1832154] 1117706536887287671246 = true := by decide +kernel

theorem hybD61_blk1 : R5Hyb.hybChain 1832154 1117706536887287671246 [1834325] 1117719447475085860382 = true := by decide +kernel

theorem hybD61_blk2 : R5Hyb.hybChain 1834325 1117719447475085860382 [1836715] 1117715663268988383985 = true := by decide +kernel

theorem hybD61_blk3 : R5Hyb.hybChain 1836715 1117715663268988383985 [1839006] 1117721122817718659709 = true := by decide +kernel

theorem hybD61_blk4 : R5Hyb.hybChain 1839006 1117721122817718659709 [1841322] 1117718352405405384326 = true := by decide +kernel

theorem hybD61_blk5 : R5Hyb.hybChain 1841322 1117718352405405384326 [1843532] 1117722311612841336524 = true := by decide +kernel

theorem hybD61_blk6 : R5Hyb.hybChain 1843532 1117722311612841336524 [1846077] 1117713941239492830644 = true := by decide +kernel

theorem hybD61_blk7 : R5Hyb.hybChain 1846077 1117713941239492830644 [1848498] 1117698987210404801548 = true := by decide +kernel

theorem hybD61_main (h0 : (1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1829679 - 1)) :
    (∀ t, 1829679 ≤ t → t ≤ 1848497 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1848497) :=
  R5Hyb.hyb_blocks_end 1829679 1117707718349467644743 1848497 1117698987210404801548
    [([1832154], 1117706536887287671246), ([1834325], 1117719447475085860382), ([1836715], 1117715663268988383985), ([1839006], 1117721122817718659709), ([1841322], 1117718352405405384326), ([1843532], 1117722311612841336524), ([1846077], 1117713941239492830644), ([1848498], 1117698987210404801548)]
    ⟨hybD61_blk0, hybD61_blk1, hybD61_blk2, hybD61_blk3, hybD61_blk4, hybD61_blk5, hybD61_blk6, hybD61_blk7, trivial⟩ rfl rfl h0
