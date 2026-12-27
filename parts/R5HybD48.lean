import parts.R5HybFrame

/-!
# R5HybD48 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD48`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D48.lean (frame copy dropped).  7 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD48_main`: statement of the old end theorem (premise h0 kept); windows t = 1587585 .. 1606293.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD48_blk0 : R5Hyb.hybChain 1587585 1117704236311367767454 [1590114] 1117704930569344016620 = true := by decide +kernel

theorem hybD48_blk1 : R5Hyb.hybChain 1590114 1117704930569344016620 [1592535] 1117716150400349018436 = true := by decide +kernel

theorem hybD48_blk2 : R5Hyb.hybChain 1592535 1117716150400349018436 [1595094] 1117725053185198475556 = true := by decide +kernel

theorem hybD48_blk3 : R5Hyb.hybChain 1595094 1117725053185198475556 [1598082] 1117711647021778153428 = true := by decide +kernel

theorem hybD48_blk4 : R5Hyb.hybChain 1598082 1117711647021778153428 [1601152] 1117717518583458852634 = true := by decide +kernel

theorem hybD48_blk5 : R5Hyb.hybChain 1601152 1117717518583458852634 [1603636] 1117710336993265863266 = true := by decide +kernel

theorem hybD48_blk6 : R5Hyb.hybChain 1603636 1117710336993265863266 [1606294] 1117713907597640063583 = true := by decide +kernel

theorem hybD48_main (h0 : (1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1587585 - 1)) :
    (∀ t, 1587585 ≤ t → t ≤ 1606293 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1606293) :=
  R5Hyb.hyb_blocks_end 1587585 1117704236311367767454 1606293 1117713907597640063583
    [([1590114], 1117704930569344016620), ([1592535], 1117716150400349018436), ([1595094], 1117725053185198475556), ([1598082], 1117711647021778153428), ([1601152], 1117717518583458852634), ([1603636], 1117710336993265863266), ([1606294], 1117713907597640063583)]
    ⟨hybD48_blk0, hybD48_blk1, hybD48_blk2, hybD48_blk3, hybD48_blk4, hybD48_blk5, hybD48_blk6, trivial⟩ rfl rfl h0
