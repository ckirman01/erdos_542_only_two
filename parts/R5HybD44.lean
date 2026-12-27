import parts.R5HybFrame

/-!
# R5HybD44 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD44`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D44.lean (frame copy dropped).  6 blocks `hybD44_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD44_main`: statement of the old end theorem (premise h0 kept); windows t = 1514535 .. 1534147.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD44_blk0 : R5Hyb.hybChain 1514535 1117732098336415134049 [1518354] 1117716939721387797503 = true := by decide +kernel

theorem hybD44_blk1 : R5Hyb.hybChain 1518354 1117716939721387797503 [1521942] 1117719073506011318387 = true := by decide +kernel

theorem hybD44_blk2 : R5Hyb.hybChain 1521942 1117719073506011318387 [1525305] 1117711800154910308361 = true := by decide +kernel

theorem hybD44_blk3 : R5Hyb.hybChain 1525305 1117711800154910308361 [1528016] 1117724319823883635260 = true := by decide +kernel

theorem hybD44_blk4 : R5Hyb.hybChain 1528016 1117724319823883635260 [1530816] 1117716862293448202145 = true := by decide +kernel

theorem hybD44_blk5 : R5Hyb.hybChain 1530816 1117716862293448202145 [1534148] 1117735082020044165253 = true := by decide +kernel

theorem hybD44_main (h0 : (1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1514535 - 1)) :
    (∀ t, 1514535 ≤ t → t ≤ 1534147 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1534147) :=
  R5Hyb.hyb_blocks_end 1514535 1117732098336415134049 1534147 1117735082020044165253
    [([1518354], 1117716939721387797503), ([1521942], 1117719073506011318387), ([1525305], 1117711800154910308361), ([1528016], 1117724319823883635260), ([1530816], 1117716862293448202145), ([1534148], 1117735082020044165253)]
    ⟨hybD44_blk0, hybD44_blk1, hybD44_blk2, hybD44_blk3, hybD44_blk4, hybD44_blk5, trivial⟩ rfl rfl h0
