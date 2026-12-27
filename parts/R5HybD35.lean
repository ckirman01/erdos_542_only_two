import parts.R5HybFrame

/-!
# R5HybD35 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD35`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D35.lean (frame copy dropped).  7 blocks `hybD35_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD35_main`: statement of the old end theorem (premise h0 kept); windows t = 1344805 .. 1364657.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD35_blk0 : R5Hyb.hybChain 1344805 1117722539664975267990 [1347612] 1117707960179374539488 = true := by decide +kernel

theorem hybD35_blk1 : R5Hyb.hybChain 1347612 1117707960179374539488 [1350405] 1117738941599093359304 = true := by decide +kernel

theorem hybD35_blk2 : R5Hyb.hybChain 1350405 1117738941599093359304 [1353355] 1117735830135470255459 = true := by decide +kernel

theorem hybD35_blk3 : R5Hyb.hybChain 1353355 1117735830135470255459 [1356198] 1117728063064360456148 = true := by decide +kernel

theorem hybD35_blk4 : R5Hyb.hybChain 1356198 1117728063064360456148 [1359132] 1117726952738649320744 = true := by decide +kernel

theorem hybD35_blk5 : R5Hyb.hybChain 1359132 1117726952738649320744 [1361922] 1117707584385936161317 = true := by decide +kernel

theorem hybD35_blk6 : R5Hyb.hybChain 1361922 1117707584385936161317 [1364658] 1117717951978442672532 = true := by decide +kernel

theorem hybD35_main (h0 : (1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1344805 - 1)) :
    (∀ t, 1344805 ≤ t → t ≤ 1364657 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1364657) :=
  R5Hyb.hyb_blocks_end 1344805 1117722539664975267990 1364657 1117717951978442672532
    [([1347612], 1117707960179374539488), ([1350405], 1117738941599093359304), ([1353355], 1117735830135470255459), ([1356198], 1117728063064360456148), ([1359132], 1117726952738649320744), ([1361922], 1117707584385936161317), ([1364658], 1117717951978442672532)]
    ⟨hybD35_blk0, hybD35_blk1, hybD35_blk2, hybD35_blk3, hybD35_blk4, hybD35_blk5, hybD35_blk6, trivial⟩ rfl rfl h0
