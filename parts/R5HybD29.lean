import parts.R5HybFrame

/-!
# R5HybD29 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD29`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D29.lean (frame copy dropped).  12 blocks `hybD29_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD29_main`: statement of the old end theorem (premise h0 kept); windows t = 1231326 .. 1250667.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD29_blk0 : R5Hyb.hybChain 1231326 1117727561217672959613 [1232726] 1117708011278021546917 = true := by decide +kernel

theorem hybD29_blk1 : R5Hyb.hybChain 1232726 1117708011278021546917 [1234420] 1117722510405303217542 = true := by decide +kernel

theorem hybD29_blk2 : R5Hyb.hybChain 1234420 1117722510405303217542 [1235586] 1117716288743771134042 = true := by decide +kernel

theorem hybD29_blk3 : R5Hyb.hybChain 1235586 1117716288743771134042 [1236846] 1117721407300065483253 = true := by decide +kernel

theorem hybD29_blk4 : R5Hyb.hybChain 1236846 1117721407300065483253 [1237964] 1117698719462509076174 = true := by decide +kernel

theorem hybD29_blk5 : R5Hyb.hybChain 1237964 1117698719462509076174 [1239425] 1117695749518578779262 = true := by decide +kernel

theorem hybD29_blk6 : R5Hyb.hybChain 1239425 1117695749518578779262 [1240785] 1117718127191563184486 = true := by decide +kernel

theorem hybD29_blk7 : R5Hyb.hybChain 1240785 1117718127191563184486 [1242606] 1117719266889124408666 = true := by decide +kernel

theorem hybD29_blk8 : R5Hyb.hybChain 1242606 1117719266889124408666 [1244367] 1117705831645639222291 = true := by decide +kernel

theorem hybD29_blk9 : R5Hyb.hybChain 1244367 1117705831645639222291 [1246062] 1117727260175086202486 = true := by decide +kernel

theorem hybD29_blk10 : R5Hyb.hybChain 1246062 1117727260175086202486 [1248162] 1117714839696527720665 = true := by decide +kernel

theorem hybD29_blk11 : R5Hyb.hybChain 1248162 1117714839696527720665 [1250668] 1117696620525661499643 = true := by decide +kernel

theorem hybD29_main (h0 : (1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1231326 - 1)) :
    (∀ t, 1231326 ≤ t → t ≤ 1250667 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1250667) :=
  R5Hyb.hyb_blocks_end 1231326 1117727561217672959613 1250667 1117696620525661499643
    [([1232726], 1117708011278021546917), ([1234420], 1117722510405303217542), ([1235586], 1117716288743771134042), ([1236846], 1117721407300065483253), ([1237964], 1117698719462509076174), ([1239425], 1117695749518578779262), ([1240785], 1117718127191563184486), ([1242606], 1117719266889124408666), ([1244367], 1117705831645639222291), ([1246062], 1117727260175086202486), ([1248162], 1117714839696527720665), ([1250668], 1117696620525661499643)]
    ⟨hybD29_blk0, hybD29_blk1, hybD29_blk2, hybD29_blk3, hybD29_blk4, hybD29_blk5, hybD29_blk6, hybD29_blk7, hybD29_blk8, hybD29_blk9, hybD29_blk10, hybD29_blk11, trivial⟩ rfl rfl h0
