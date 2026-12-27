import parts.R5HybFrame

/-!
# R5HybD25 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD25`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D25.lean (frame copy dropped).  7 blocks `hybD25_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD25_main`: statement of the old end theorem (premise h0 kept); windows t = 1158115 .. 1175635.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD25_blk0 : R5Hyb.hybChain 1158115 1117718918121606181778 [1160600] 1117716223646884187576 = true := by decide +kernel

theorem hybD25_blk1 : R5Hyb.hybChain 1160600 1117716223646884187576 [1163162] 1117708488441277657731 = true := by decide +kernel

theorem hybD25_blk2 : R5Hyb.hybChain 1163162 1117708488441277657731 [1165722] 1117716128294339879101 = true := by decide +kernel

theorem hybD25_blk3 : R5Hyb.hybChain 1165722 1117716128294339879101 [1168378] 1117727526373682208457 = true := by decide +kernel

theorem hybD25_blk4 : R5Hyb.hybChain 1168378 1117727526373682208457 [1170931] 1117717370604806903756 = true := by decide +kernel

theorem hybD25_blk5 : R5Hyb.hybChain 1170931 1117717370604806903756 [1173174] 1117732967419607341126 = true := by decide +kernel

theorem hybD25_blk6 : R5Hyb.hybChain 1173174 1117732967419607341126 [1175636] 1117722261168650338239 = true := by decide +kernel

theorem hybD25_main (h0 : (1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1158115 - 1)) :
    (∀ t, 1158115 ≤ t → t ≤ 1175635 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1175635) :=
  R5Hyb.hyb_blocks_end 1158115 1117718918121606181778 1175635 1117722261168650338239
    [([1160600], 1117716223646884187576), ([1163162], 1117708488441277657731), ([1165722], 1117716128294339879101), ([1168378], 1117727526373682208457), ([1170931], 1117717370604806903756), ([1173174], 1117732967419607341126), ([1175636], 1117722261168650338239)]
    ⟨hybD25_blk0, hybD25_blk1, hybD25_blk2, hybD25_blk3, hybD25_blk4, hybD25_blk5, hybD25_blk6, trivial⟩ rfl rfl h0
