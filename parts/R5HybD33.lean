import parts.R5HybFrame

/-!
# R5HybD33 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD33`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D33.lean (frame copy dropped).  8 blocks `hybD33_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD33_main`: statement of the old end theorem (premise h0 kept); windows t = 1306254 .. 1325921.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD33_blk0 : R5Hyb.hybChain 1306254 1117699569652338814551 [1308538] 1117715564183369261865 = true := by decide +kernel

theorem hybD33_blk1 : R5Hyb.hybChain 1308538 1117715564183369261865 [1310838] 1117716943945339461314 = true := by decide +kernel

theorem hybD33_blk2 : R5Hyb.hybChain 1310838 1117716943945339461314 [1313202] 1117726426343884465571 = true := by decide +kernel

theorem hybD33_blk3 : R5Hyb.hybChain 1313202 1117726426343884465571 [1315585] 1117702512849160447970 = true := by decide +kernel

theorem hybD33_blk4 : R5Hyb.hybChain 1315585 1117702512849160447970 [1318002] 1117729210292617228064 = true := by decide +kernel

theorem hybD33_blk5 : R5Hyb.hybChain 1318002 1117729210292617228064 [1320761] 1117715754677437834001 = true := by decide +kernel

theorem hybD33_blk6 : R5Hyb.hybChain 1320761 1117715754677437834001 [1323516] 1117708749805359676088 = true := by decide +kernel

theorem hybD33_blk7 : R5Hyb.hybChain 1323516 1117708749805359676088 [1325922] 1117701364406191623196 = true := by decide +kernel

theorem hybD33_main (h0 : (1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1306254 - 1)) :
    (∀ t, 1306254 ≤ t → t ≤ 1325921 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1325921) :=
  R5Hyb.hyb_blocks_end 1306254 1117699569652338814551 1325921 1117701364406191623196
    [([1308538], 1117715564183369261865), ([1310838], 1117716943945339461314), ([1313202], 1117726426343884465571), ([1315585], 1117702512849160447970), ([1318002], 1117729210292617228064), ([1320761], 1117715754677437834001), ([1323516], 1117708749805359676088), ([1325922], 1117701364406191623196)]
    ⟨hybD33_blk0, hybD33_blk1, hybD33_blk2, hybD33_blk3, hybD33_blk4, hybD33_blk5, hybD33_blk6, hybD33_blk7, trivial⟩ rfl rfl h0
