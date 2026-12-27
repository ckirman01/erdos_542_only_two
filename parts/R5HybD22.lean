import parts.R5HybFrame

/-!
# R5HybD22 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD22`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D22.lean (frame copy dropped).  10 blocks `hybD22_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD22_main`: statement of the old end theorem (premise h0 kept); windows t = 1101800 .. 1119845.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD22_blk0 : R5Hyb.hybChain 1101800 1117719988419852982152 [1103102] 1117715755972894103470 = true := by decide +kernel

theorem hybD22_blk1 : R5Hyb.hybChain 1103102 1117715755972894103470 [1104198] 1117704976180886013505 = true := by decide +kernel

theorem hybD22_blk2 : R5Hyb.hybChain 1104198 1117704976180886013505 [1105748] 1117728101377556590442 = true := by decide +kernel

theorem hybD22_blk3 : R5Hyb.hybChain 1105748 1117728101377556590442 [1107465] 1117712379717959144621 = true := by decide +kernel

theorem hybD22_blk4 : R5Hyb.hybChain 1107465 1117712379717959144621 [1109297] 1117714994260163047395 = true := by decide +kernel

theorem hybD22_blk5 : R5Hyb.hybChain 1109297 1117714994260163047395 [1111026] 1117716486470694789692 = true := by decide +kernel

theorem hybD22_blk6 : R5Hyb.hybChain 1111026 1117716486470694789692 [1112658] 1117716793922674489653 = true := by decide +kernel

theorem hybD22_blk7 : R5Hyb.hybChain 1112658 1117716793922674489653 [1114802] 1117712422890348686424 = true := by decide +kernel

theorem hybD22_blk8 : R5Hyb.hybChain 1114802 1117712422890348686424 [1117168] 1117713994423293912137 = true := by decide +kernel

theorem hybD22_blk9 : R5Hyb.hybChain 1117168 1117713994423293912137 [1119846] 1117719645891485751102 = true := by decide +kernel

theorem hybD22_main (h0 : (1117719988419852982152 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1101800 - 1)) :
    (∀ t, 1101800 ≤ t → t ≤ 1119845 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1119845) :=
  R5Hyb.hyb_blocks_end 1101800 1117719988419852982152 1119845 1117719645891485751102
    [([1103102], 1117715755972894103470), ([1104198], 1117704976180886013505), ([1105748], 1117728101377556590442), ([1107465], 1117712379717959144621), ([1109297], 1117714994260163047395), ([1111026], 1117716486470694789692), ([1112658], 1117716793922674489653), ([1114802], 1117712422890348686424), ([1117168], 1117713994423293912137), ([1119846], 1117719645891485751102)]
    ⟨hybD22_blk0, hybD22_blk1, hybD22_blk2, hybD22_blk3, hybD22_blk4, hybD22_blk5, hybD22_blk6, hybD22_blk7, hybD22_blk8, hybD22_blk9, trivial⟩ rfl rfl h0
