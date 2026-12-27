import parts.R5HybFrame

/-!
# R5HybD41 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD41`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D41.lean (frame copy dropped).  6 blocks `hybD41_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD41_main`: statement of the old end theorem (premise h0 kept); windows t = 1461342 .. 1478957.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD41_blk0 : R5Hyb.hybChain 1461342 1117717063819923574595 [1463836] 1117702948795753227747 = true := by decide +kernel

theorem hybD41_blk1 : R5Hyb.hybChain 1463836 1117702948795753227747 [1466438] 1117716090818281402765 = true := by decide +kernel

theorem hybD41_blk2 : R5Hyb.hybChain 1466438 1117716090818281402765 [1469226] 1117701438451280999359 = true := by decide +kernel

theorem hybD41_blk3 : R5Hyb.hybChain 1469226 1117701438451280999359 [1472488] 1117717261971611031511 = true := by decide +kernel

theorem hybD41_blk4 : R5Hyb.hybChain 1472488 1117717261971611031511 [1475562] 1117720895701673624250 = true := by decide +kernel

theorem hybD41_blk5 : R5Hyb.hybChain 1475562 1117720895701673624250 [1478958] 1117723649345277275117 = true := by decide +kernel

theorem hybD41_main (h0 : (1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1461342 - 1)) :
    (∀ t, 1461342 ≤ t → t ≤ 1478957 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1478957) :=
  R5Hyb.hyb_blocks_end 1461342 1117717063819923574595 1478957 1117723649345277275117
    [([1463836], 1117702948795753227747), ([1466438], 1117716090818281402765), ([1469226], 1117701438451280999359), ([1472488], 1117717261971611031511), ([1475562], 1117720895701673624250), ([1478958], 1117723649345277275117)]
    ⟨hybD41_blk0, hybD41_blk1, hybD41_blk2, hybD41_blk3, hybD41_blk4, hybD41_blk5, trivial⟩ rfl rfl h0
