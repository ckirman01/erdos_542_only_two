import parts.R5HybFrame

/-!
# R5HybD24 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD24`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D24.lean (frame copy dropped).  8 blocks `hybD24_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD24_main`: statement of the old end theorem (premise h0 kept); windows t = 1138974 .. 1158114.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD24_blk0 : R5Hyb.hybChain 1138974 1117714938528817480202 [1141386] 1117698903199792837079 = true := by decide +kernel

theorem hybD24_blk1 : R5Hyb.hybChain 1141386 1117698903199792837079 [1143654] 1117722655931843443908 = true := by decide +kernel

theorem hybD24_blk2 : R5Hyb.hybChain 1143654 1117722655931843443908 [1146102] 1117718257137859717992 = true := by decide +kernel

theorem hybD24_blk3 : R5Hyb.hybChain 1146102 1117718257137859717992 [1148298] 1117722339686447997725 = true := by decide +kernel

theorem hybD24_blk4 : R5Hyb.hybChain 1148298 1117722339686447997725 [1151106] 1117726852330386188408 = true := by decide +kernel

theorem hybD24_blk5 : R5Hyb.hybChain 1151106 1117726852330386188408 [1153518] 1117726922404213368698 = true := by decide +kernel

theorem hybD24_blk6 : R5Hyb.hybChain 1153518 1117726922404213368698 [1155714] 1117708253129257218075 = true := by decide +kernel

theorem hybD24_blk7 : R5Hyb.hybChain 1155714 1117708253129257218075 [1158115] 1117718918121606181778 = true := by decide +kernel

theorem hybD24_main (h0 : (1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1138974 - 1)) :
    (∀ t, 1138974 ≤ t → t ≤ 1158114 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1158114) :=
  R5Hyb.hyb_blocks_end 1138974 1117714938528817480202 1158114 1117718918121606181778
    [([1141386], 1117698903199792837079), ([1143654], 1117722655931843443908), ([1146102], 1117718257137859717992), ([1148298], 1117722339686447997725), ([1151106], 1117726852330386188408), ([1153518], 1117726922404213368698), ([1155714], 1117708253129257218075), ([1158115], 1117718918121606181778)]
    ⟨hybD24_blk0, hybD24_blk1, hybD24_blk2, hybD24_blk3, hybD24_blk4, hybD24_blk5, hybD24_blk6, hybD24_blk7, trivial⟩ rfl rfl h0
