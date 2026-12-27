import parts.R5HybFrame

/-!
# R5HybD49 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD49`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D49.lean (frame copy dropped).  5 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD49_main`: statement of the old end theorem (premise h0 kept); windows t = 1606294 .. 1623485.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD49_blk0 : R5Hyb.hybChain 1606294 1117713907597640063583 [1609705] 1117706758539783414873 = true := by decide +kernel

theorem hybD49_blk1 : R5Hyb.hybChain 1609705 1117706758539783414873 [1612858] 1117702152391582573807 = true := by decide +kernel

theorem hybD49_blk2 : R5Hyb.hybChain 1612858 1117702152391582573807 [1616020] 1117715115562521442134 = true := by decide +kernel

theorem hybD49_blk3 : R5Hyb.hybChain 1616020 1117715115562521442134 [1619688] 1117738715605481023424 = true := by decide +kernel

theorem hybD49_blk4 : R5Hyb.hybChain 1619688 1117738715605481023424 [1623486] 1117718060792330650799 = true := by decide +kernel

theorem hybD49_main (h0 : (1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1606294 - 1)) :
    (∀ t, 1606294 ≤ t → t ≤ 1623485 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1623485) :=
  R5Hyb.hyb_blocks_end 1606294 1117713907597640063583 1623485 1117718060792330650799
    [([1609705], 1117706758539783414873), ([1612858], 1117702152391582573807), ([1616020], 1117715115562521442134), ([1619688], 1117738715605481023424), ([1623486], 1117718060792330650799)]
    ⟨hybD49_blk0, hybD49_blk1, hybD49_blk2, hybD49_blk3, hybD49_blk4, trivial⟩ rfl rfl h0
