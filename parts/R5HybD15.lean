import parts.R5HybFrame

/-!
# R5HybD15 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD15`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D15.lean (frame copy dropped).  9 blocks `hybD15_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD15_main`: statement of the old end theorem (premise h0 kept); windows t = 965755 .. 984462.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD15_blk0 : R5Hyb.hybChain 965755 1117711945498858211581 [967850] 1117696997558002261495 = true := by decide +kernel

theorem hybD15_blk1 : R5Hyb.hybChain 967850 1117696997558002261495 [970278] 1117702449991483966817 = true := by decide +kernel

theorem hybD15_blk2 : R5Hyb.hybChain 970278 1117702449991483966817 [972438] 1117737789239765427434 = true := by decide +kernel

theorem hybD15_blk3 : R5Hyb.hybChain 972438 1117737789239765427434 [974725] 1117712813197995567682 = true := by decide +kernel

theorem hybD15_blk4 : R5Hyb.hybChain 974725 1117712813197995567682 [976782] 1117738328103135104938 = true := by decide +kernel

theorem hybD15_blk5 : R5Hyb.hybChain 976782 1117738328103135104938 [978614] 1117712721992588013440 = true := by decide +kernel

theorem hybD15_blk6 : R5Hyb.hybChain 978614 1117712721992588013440 [980634] 1117698033438515200944 = true := by decide +kernel

theorem hybD15_blk7 : R5Hyb.hybChain 980634 1117698033438515200944 [982636] 1117734454738202951379 = true := by decide +kernel

theorem hybD15_blk8 : R5Hyb.hybChain 982636 1117734454738202951379 [984463] 1117717058706453964434 = true := by decide +kernel

theorem hybD15_main (h0 : (1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (965755 - 1)) :
    (∀ t, 965755 ≤ t → t ≤ 984462 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 984462) :=
  R5Hyb.hyb_blocks_end 965755 1117711945498858211581 984462 1117717058706453964434
    [([967850], 1117696997558002261495), ([970278], 1117702449991483966817), ([972438], 1117737789239765427434), ([974725], 1117712813197995567682), ([976782], 1117738328103135104938), ([978614], 1117712721992588013440), ([980634], 1117698033438515200944), ([982636], 1117734454738202951379), ([984463], 1117717058706453964434)]
    ⟨hybD15_blk0, hybD15_blk1, hybD15_blk2, hybD15_blk3, hybD15_blk4, hybD15_blk5, hybD15_blk6, hybD15_blk7, hybD15_blk8, trivial⟩ rfl rfl h0
