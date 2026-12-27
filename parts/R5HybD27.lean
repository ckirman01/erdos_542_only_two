import parts.R5HybFrame

/-!
# R5HybD27 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD27`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D27.lean (frame copy dropped).  7 blocks `hybD27_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD27_main`: statement of the old end theorem (premise h0 kept); windows t = 1193395 .. 1212305.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD27_blk0 : R5Hyb.hybChain 1193395 1117728747066861481847 [1196106] 1117699138955122967270 = true := by decide +kernel

theorem hybD27_blk1 : R5Hyb.hybChain 1196106 1117699138955122967270 [1199274] 1117712249101262479899 = true := by decide +kernel

theorem hybD27_blk2 : R5Hyb.hybChain 1199274 1117712249101262479899 [1202034] 1117706421169176494875 = true := by decide +kernel

theorem hybD27_blk3 : R5Hyb.hybChain 1202034 1117706421169176494875 [1204917] 1117710590295627333374 = true := by decide +kernel

theorem hybD27_blk4 : R5Hyb.hybChain 1204917 1117710590295627333374 [1207698] 1117711386551621445072 = true := by decide +kernel

theorem hybD27_blk5 : R5Hyb.hybChain 1207698 1117711386551621445072 [1210255] 1117720685456717283428 = true := by decide +kernel

theorem hybD27_blk6 : R5Hyb.hybChain 1210255 1117720685456717283428 [1212306] 1117724289963404829477 = true := by decide +kernel

theorem hybD27_main (h0 : (1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1193395 - 1)) :
    (∀ t, 1193395 ≤ t → t ≤ 1212305 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1212305) :=
  R5Hyb.hyb_blocks_end 1193395 1117728747066861481847 1212305 1117724289963404829477
    [([1196106], 1117699138955122967270), ([1199274], 1117712249101262479899), ([1202034], 1117706421169176494875), ([1204917], 1117710590295627333374), ([1207698], 1117711386551621445072), ([1210255], 1117720685456717283428), ([1212306], 1117724289963404829477)]
    ⟨hybD27_blk0, hybD27_blk1, hybD27_blk2, hybD27_blk3, hybD27_blk4, hybD27_blk5, hybD27_blk6, trivial⟩ rfl rfl h0
