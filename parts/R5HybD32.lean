import parts.R5HybFrame

/-!
# R5HybD32 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD32`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D32.lean (frame copy dropped).  8 blocks `hybD32_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD32_main`: statement of the old end theorem (premise h0 kept); windows t = 1287426 .. 1306253.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD32_blk0 : R5Hyb.hybChain 1287426 1117696359393523035568 [1290342] 1117709789071888952919 = true := by decide +kernel

theorem hybD32_blk1 : R5Hyb.hybChain 1290342 1117709789071888952919 [1292950] 1117730162166838894063 = true := by decide +kernel

theorem hybD32_blk2 : R5Hyb.hybChain 1292950 1117730162166838894063 [1295753] 1117724984490705069825 = true := by decide +kernel

theorem hybD32_blk3 : R5Hyb.hybChain 1295753 1117724984490705069825 [1298311] 1117716583539429973523 = true := by decide +kernel

theorem hybD32_blk4 : R5Hyb.hybChain 1298311 1117716583539429973523 [1300398] 1117716354847691870000 = true := by decide +kernel

theorem hybD32_blk5 : R5Hyb.hybChain 1300398 1117716354847691870000 [1302168] 1117720193434084408060 = true := by decide +kernel

theorem hybD32_blk6 : R5Hyb.hybChain 1302168 1117720193434084408060 [1304173] 1117711837594520060845 = true := by decide +kernel

theorem hybD32_blk7 : R5Hyb.hybChain 1304173 1117711837594520060845 [1306254] 1117699569652338814551 = true := by decide +kernel

theorem hybD32_main (h0 : (1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1287426 - 1)) :
    (∀ t, 1287426 ≤ t → t ≤ 1306253 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1306253) :=
  R5Hyb.hyb_blocks_end 1287426 1117696359393523035568 1306253 1117699569652338814551
    [([1290342], 1117709789071888952919), ([1292950], 1117730162166838894063), ([1295753], 1117724984490705069825), ([1298311], 1117716583539429973523), ([1300398], 1117716354847691870000), ([1302168], 1117720193434084408060), ([1304173], 1117711837594520060845), ([1306254], 1117699569652338814551)]
    ⟨hybD32_blk0, hybD32_blk1, hybD32_blk2, hybD32_blk3, hybD32_blk4, hybD32_blk5, hybD32_blk6, hybD32_blk7, trivial⟩ rfl rfl h0
