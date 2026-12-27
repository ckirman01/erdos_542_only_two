import parts.R5HybFrame

/-!
# R5HybD03 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD03`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D03.lean (frame copy dropped).  15 blocks `hybD3_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD3_main`: statement of the old end theorem (premise h0 kept); windows t = 736374 .. 754853.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD3_blk0 : R5Hyb.hybChain 736374 1117716319583718320731 [737706] 1117709794705091128457 = true := by decide +kernel

theorem hybD3_blk1 : R5Hyb.hybChain 737706 1117709794705091128457 [738891] 1117710661961676269212 = true := by decide +kernel

theorem hybD3_blk2 : R5Hyb.hybChain 738891 1117710661961676269212 [740226] 1117679823352914218637 = true := by decide +kernel

theorem hybD3_blk3 : R5Hyb.hybChain 740226 1117679823352914218637 [741198] 1117751402033335527967 = true := by decide +kernel

theorem hybD3_blk4 : R5Hyb.hybChain 741198 1117751402033335527967 [742309] 1117724682456668756942 = true := by decide +kernel

theorem hybD3_blk5 : R5Hyb.hybChain 742309 1117724682456668756942 [743478] 1117714476952377700161 = true := by decide +kernel

theorem hybD3_blk6 : R5Hyb.hybChain 743478 1117714476952377700161 [744475] 1117696963950993792685 = true := by decide +kernel

theorem hybD3_blk7 : R5Hyb.hybChain 744475 1117696963950993792685 [745892] 1117719168532838302625 = true := by decide +kernel

theorem hybD3_blk8 : R5Hyb.hybChain 745892 1117719168532838302625 [747017] 1117705393089178183015 = true := by decide +kernel

theorem hybD3_blk9 : R5Hyb.hybChain 747017 1117705393089178183015 [748227] 1117719559949778961410 = true := by decide +kernel

theorem hybD3_blk10 : R5Hyb.hybChain 748227 1117719559949778961410 [749390] 1117695254276464163990 = true := by decide +kernel

theorem hybD3_blk11 : R5Hyb.hybChain 749390 1117695254276464163990 [750534] 1117691592671327738075 = true := by decide +kernel

theorem hybD3_blk12 : R5Hyb.hybChain 750534 1117691592671327738075 [751844] 1117719331505025363245 = true := by decide +kernel

theorem hybD3_blk13 : R5Hyb.hybChain 751844 1117719331505025363245 [753158] 1117738960722772444833 = true := by decide +kernel

theorem hybD3_blk14 : R5Hyb.hybChain 753158 1117738960722772444833 [754854] 1117723135733059473954 = true := by decide +kernel

theorem hybD3_main (h0 : (1117716319583718320731 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (736374 - 1)) :
    (∀ t, 736374 ≤ t → t ≤ 754853 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723135733059473954 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 754853) :=
  R5Hyb.hyb_blocks_end 736374 1117716319583718320731 754853 1117723135733059473954
    [([737706], 1117709794705091128457), ([738891], 1117710661961676269212), ([740226], 1117679823352914218637), ([741198], 1117751402033335527967), ([742309], 1117724682456668756942), ([743478], 1117714476952377700161), ([744475], 1117696963950993792685), ([745892], 1117719168532838302625), ([747017], 1117705393089178183015), ([748227], 1117719559949778961410), ([749390], 1117695254276464163990), ([750534], 1117691592671327738075), ([751844], 1117719331505025363245), ([753158], 1117738960722772444833), ([754854], 1117723135733059473954)]
    ⟨hybD3_blk0, hybD3_blk1, hybD3_blk2, hybD3_blk3, hybD3_blk4, hybD3_blk5, hybD3_blk6, hybD3_blk7, hybD3_blk8, hybD3_blk9, hybD3_blk10, hybD3_blk11, hybD3_blk12, hybD3_blk13, hybD3_blk14, trivial⟩ rfl rfl h0
