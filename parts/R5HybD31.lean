import parts.R5HybFrame

/-!
# R5HybD31 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD31`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D31.lean (frame copy dropped).  6 blocks `hybD31_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD31_main`: statement of the old end theorem (premise h0 kept); windows t = 1268222 .. 1287425.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD31_blk0 : R5Hyb.hybChain 1268222 1117703594940674296346 [1272272] 1117727984089119748100 = true := by decide +kernel

theorem hybD31_blk1 : R5Hyb.hybChain 1272272 1117727984089119748100 [1275772] 1117733646914335287457 = true := by decide +kernel

theorem hybD31_blk2 : R5Hyb.hybChain 1275772 1117733646914335287457 [1278984] 1117720263066456289650 = true := by decide +kernel

theorem hybD31_blk3 : R5Hyb.hybChain 1278984 1117720263066456289650 [1282002] 1117706593109097779677 = true := by decide +kernel

theorem hybD31_blk4 : R5Hyb.hybChain 1282002 1117706593109097779677 [1284627] 1117712009777649797950 = true := by decide +kernel

theorem hybD31_blk5 : R5Hyb.hybChain 1284627 1117712009777649797950 [1287426] 1117696359393523035568 = true := by decide +kernel

theorem hybD31_main (h0 : (1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1268222 - 1)) :
    (∀ t, 1268222 ≤ t → t ≤ 1287425 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1287425) :=
  R5Hyb.hyb_blocks_end 1268222 1117703594940674296346 1287425 1117696359393523035568
    [([1272272], 1117727984089119748100), ([1275772], 1117733646914335287457), ([1278984], 1117720263066456289650), ([1282002], 1117706593109097779677), ([1284627], 1117712009777649797950), ([1287426], 1117696359393523035568)]
    ⟨hybD31_blk0, hybD31_blk1, hybD31_blk2, hybD31_blk3, hybD31_blk4, hybD31_blk5, trivial⟩ rfl rfl h0
