import parts.R5HybFrame

/-!
# R5HybD36 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD36`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D36.lean (frame copy dropped).  6 blocks `hybD36_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD36_main`: statement of the old end theorem (premise h0 kept); windows t = 1364658 .. 1383784.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD36_blk0 : R5Hyb.hybChain 1364658 1117717951978442672532 [1367534] 1117717342867951938462 = true := by decide +kernel

theorem hybD36_blk1 : R5Hyb.hybChain 1367534 1117717342867951938462 [1369945] 1117712140048658527185 = true := by decide +kernel

theorem hybD36_blk2 : R5Hyb.hybChain 1369945 1117712140048658527185 [1372926] 1117727377698709905876 = true := by decide +kernel

theorem hybD36_blk3 : R5Hyb.hybChain 1372926 1117727377698709905876 [1375997] 1117718727491106684684 = true := by decide +kernel

theorem hybD36_blk4 : R5Hyb.hybChain 1375997 1117718727491106684684 [1379742] 1117706122364204329595 = true := by decide +kernel

theorem hybD36_blk5 : R5Hyb.hybChain 1379742 1117706122364204329595 [1383785] 1117717090418133429682 = true := by decide +kernel

theorem hybD36_main (h0 : (1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1364658 - 1)) :
    (∀ t, 1364658 ≤ t → t ≤ 1383784 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1383784) :=
  R5Hyb.hyb_blocks_end 1364658 1117717951978442672532 1383784 1117717090418133429682
    [([1367534], 1117717342867951938462), ([1369945], 1117712140048658527185), ([1372926], 1117727377698709905876), ([1375997], 1117718727491106684684), ([1379742], 1117706122364204329595), ([1383785], 1117717090418133429682)]
    ⟨hybD36_blk0, hybD36_blk1, hybD36_blk2, hybD36_blk3, hybD36_blk4, hybD36_blk5, trivial⟩ rfl rfl h0
