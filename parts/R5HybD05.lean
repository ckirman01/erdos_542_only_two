import parts.R5HybFrame

/-!
# R5HybD05 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD05`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D05.lean (frame copy dropped).  16 blocks `hybD5_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD5_main`: statement of the old end theorem (premise h0 kept); windows t = 774654 .. 794383.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD5_blk0 : R5Hyb.hybChain 774654 1117697885212744499261 [776154] 1117727005008389046921 = true := by decide +kernel

theorem hybD5_blk1 : R5Hyb.hybChain 776154 1117727005008389046921 [777606] 1117721394730428842708 = true := by decide +kernel

theorem hybD5_blk2 : R5Hyb.hybChain 777606 1117721394730428842708 [779166] 1117714093006395307164 = true := by decide +kernel

theorem hybD5_blk3 : R5Hyb.hybChain 779166 1117714093006395307164 [780378] 1117719402339928258457 = true := by decide +kernel

theorem hybD5_blk4 : R5Hyb.hybChain 780378 1117719402339928258457 [781746] 1117698204129001690134 = true := by decide +kernel

theorem hybD5_blk5 : R5Hyb.hybChain 781746 1117698204129001690134 [782802] 1117725921927474904073 = true := by decide +kernel

theorem hybD5_blk6 : R5Hyb.hybChain 782802 1117725921927474904073 [784446] 1117727490286127494633 = true := by decide +kernel

theorem hybD5_blk7 : R5Hyb.hybChain 784446 1117727490286127494633 [785825] 1117703903248366857815 = true := by decide +kernel

theorem hybD5_blk8 : R5Hyb.hybChain 785825 1117703903248366857815 [787038] 1117689447872636945586 = true := by decide +kernel

theorem hybD5_blk9 : R5Hyb.hybChain 787038 1117689447872636945586 [788442] 1117713378313036300655 = true := by decide +kernel

theorem hybD5_blk10 : R5Hyb.hybChain 788442 1117713378313036300655 [789594] 1117706649755749985442 = true := by decide +kernel

theorem hybD5_blk11 : R5Hyb.hybChain 789594 1117706649755749985442 [790422] 1117712859432761303668 = true := by decide +kernel

theorem hybD5_blk12 : R5Hyb.hybChain 790422 1117712859432761303668 [791588] 1117710208322216426161 = true := by decide +kernel

theorem hybD5_blk13 : R5Hyb.hybChain 791588 1117710208322216426161 [792701] 1117721427285148518977 = true := by decide +kernel

theorem hybD5_blk14 : R5Hyb.hybChain 792701 1117721427285148518977 [793492] 1117718561509566078858 = true := by decide +kernel

theorem hybD5_blk15 : R5Hyb.hybChain 793492 1117718561509566078858 [794384] 1117719625289815963634 = true := by decide +kernel

theorem hybD5_main (h0 : (1117697885212744499261 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (774654 - 1)) :
    (∀ t, 774654 ≤ t → t ≤ 794383 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719625289815963634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 794383) :=
  R5Hyb.hyb_blocks_end 774654 1117697885212744499261 794383 1117719625289815963634
    [([776154], 1117727005008389046921), ([777606], 1117721394730428842708), ([779166], 1117714093006395307164), ([780378], 1117719402339928258457), ([781746], 1117698204129001690134), ([782802], 1117725921927474904073), ([784446], 1117727490286127494633), ([785825], 1117703903248366857815), ([787038], 1117689447872636945586), ([788442], 1117713378313036300655), ([789594], 1117706649755749985442), ([790422], 1117712859432761303668), ([791588], 1117710208322216426161), ([792701], 1117721427285148518977), ([793492], 1117718561509566078858), ([794384], 1117719625289815963634)]
    ⟨hybD5_blk0, hybD5_blk1, hybD5_blk2, hybD5_blk3, hybD5_blk4, hybD5_blk5, hybD5_blk6, hybD5_blk7, hybD5_blk8, hybD5_blk9, hybD5_blk10, hybD5_blk11, hybD5_blk12, hybD5_blk13, hybD5_blk14, hybD5_blk15, trivial⟩ rfl rfl h0
