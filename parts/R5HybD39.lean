import parts.R5HybFrame

/-!
# R5HybD39 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD39`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D39.lean (frame copy dropped).  11 blocks `hybD39_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD39_main`: statement of the old end theorem (premise h0 kept); windows t = 1423378 .. 1442261.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD39_blk0 : R5Hyb.hybChain 1423378 1117719089312169665347 [1425466] 1117699913738904101229 = true := by decide +kernel

theorem hybD39_blk1 : R5Hyb.hybChain 1425466 1117699913738904101229 [1427442] 1117713333828282580770 = true := by decide +kernel

theorem hybD39_blk2 : R5Hyb.hybChain 1427442 1117713333828282580770 [1429785] 1117719572390189322606 = true := by decide +kernel

theorem hybD39_blk3 : R5Hyb.hybChain 1429785 1117719572390189322606 [1431354] 1117730665395936826561 = true := by decide +kernel

theorem hybD39_blk4 : R5Hyb.hybChain 1431354 1117730665395936826561 [1432936] 1117719441649421094855 = true := by decide +kernel

theorem hybD39_blk5 : R5Hyb.hybChain 1432936 1117719441649421094855 [1434615] 1117724475379374213129 = true := by decide +kernel

theorem hybD39_blk6 : R5Hyb.hybChain 1434615 1117724475379374213129 [1436046] 1117746056208806508681 = true := by decide +kernel

theorem hybD39_blk7 : R5Hyb.hybChain 1436046 1117746056208806508681 [1437836] 1117730302841238433557 = true := by decide +kernel

theorem hybD39_blk8 : R5Hyb.hybChain 1437836 1117730302841238433557 [1439295] 1117698470619030335605 = true := by decide +kernel

theorem hybD39_blk9 : R5Hyb.hybChain 1439295 1117698470619030335605 [1440942] 1117699741916510810215 = true := by decide +kernel

theorem hybD39_blk10 : R5Hyb.hybChain 1440942 1117699741916510810215 [1442262] 1117707914364333782434 = true := by decide +kernel

theorem hybD39_main (h0 : (1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1423378 - 1)) :
    (∀ t, 1423378 ≤ t → t ≤ 1442261 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1442261) :=
  R5Hyb.hyb_blocks_end 1423378 1117719089312169665347 1442261 1117707914364333782434
    [([1425466], 1117699913738904101229), ([1427442], 1117713333828282580770), ([1429785], 1117719572390189322606), ([1431354], 1117730665395936826561), ([1432936], 1117719441649421094855), ([1434615], 1117724475379374213129), ([1436046], 1117746056208806508681), ([1437836], 1117730302841238433557), ([1439295], 1117698470619030335605), ([1440942], 1117699741916510810215), ([1442262], 1117707914364333782434)]
    ⟨hybD39_blk0, hybD39_blk1, hybD39_blk2, hybD39_blk3, hybD39_blk4, hybD39_blk5, hybD39_blk6, hybD39_blk7, hybD39_blk8, hybD39_blk9, hybD39_blk10, trivial⟩ rfl rfl h0
