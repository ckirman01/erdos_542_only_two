import parts.R5HybFrame

/-!
# R5HybD16 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD16`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D16.lean (frame copy dropped).  13 blocks `hybD16_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD16_main`: statement of the old end theorem (premise h0 kept); windows t = 984463 .. 1004461.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD16_blk0 : R5Hyb.hybChain 984463 1117717058706453964434 [986330] 1117739823381928223675 = true := by decide +kernel

theorem hybD16_blk1 : R5Hyb.hybChain 986330 1117739823381928223675 [988584] 1117691580263592461884 = true := by decide +kernel

theorem hybD16_blk2 : R5Hyb.hybChain 988584 1117691580263592461884 [990805] 1117715496458296383168 = true := by decide +kernel

theorem hybD16_blk3 : R5Hyb.hybChain 990805 1117715496458296383168 [992514] 1117724815861768162031 = true := by decide +kernel

theorem hybD16_blk4 : R5Hyb.hybChain 992514 1117724815861768162031 [993934] 1117705399951241259795 = true := by decide +kernel

theorem hybD16_blk5 : R5Hyb.hybChain 993934 1117705399951241259795 [995456] 1117721951569873156083 = true := by decide +kernel

theorem hybD16_blk6 : R5Hyb.hybChain 995456 1117721951569873156083 [997023] 1117727253869450467270 = true := by decide +kernel

theorem hybD16_blk7 : R5Hyb.hybChain 997023 1117727253869450467270 [998202] 1117719934379145573982 = true := by decide +kernel

theorem hybD16_blk8 : R5Hyb.hybChain 998202 1117719934379145573982 [999294] 1117710263867132465332 = true := by decide +kernel

theorem hybD16_blk9 : R5Hyb.hybChain 999294 1117710263867132465332 [1000450] 1117715825768606426143 = true := by decide +kernel

theorem hybD16_blk10 : R5Hyb.hybChain 1000450 1117715825768606426143 [1001442] 1117712303453547768995 = true := by decide +kernel

theorem hybD16_blk11 : R5Hyb.hybChain 1001442 1117712303453547768995 [1002882] 1117716090604083056491 = true := by decide +kernel

theorem hybD16_blk12 : R5Hyb.hybChain 1002882 1117716090604083056491 [1004462] 1117717071749436082958 = true := by decide +kernel

theorem hybD16_main (h0 : (1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (984463 - 1)) :
    (∀ t, 984463 ≤ t → t ≤ 1004461 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717071749436082958 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1004461) :=
  R5Hyb.hyb_blocks_end 984463 1117717058706453964434 1004461 1117717071749436082958
    [([986330], 1117739823381928223675), ([988584], 1117691580263592461884), ([990805], 1117715496458296383168), ([992514], 1117724815861768162031), ([993934], 1117705399951241259795), ([995456], 1117721951569873156083), ([997023], 1117727253869450467270), ([998202], 1117719934379145573982), ([999294], 1117710263867132465332), ([1000450], 1117715825768606426143), ([1001442], 1117712303453547768995), ([1002882], 1117716090604083056491), ([1004462], 1117717071749436082958)]
    ⟨hybD16_blk0, hybD16_blk1, hybD16_blk2, hybD16_blk3, hybD16_blk4, hybD16_blk5, hybD16_blk6, hybD16_blk7, hybD16_blk8, hybD16_blk9, hybD16_blk10, hybD16_blk11, hybD16_blk12, trivial⟩ rfl rfl h0
