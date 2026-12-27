import parts.R5HybFrame

/-!
# R5HybD50 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD50`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D50.lean (frame copy dropped).  4 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD50_main`: statement of the old end theorem (premise h0 kept); windows t = 1623486 .. 1640621.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD50_blk0 : R5Hyb.hybChain 1623486 1117718060792330650799 [1627615] 1117707296307316597289 = true := by decide +kernel

theorem hybD50_blk1 : R5Hyb.hybChain 1627615 1117707296307316597289 [1631778] 1117710967984728375763 = true := by decide +kernel

theorem hybD50_blk2 : R5Hyb.hybChain 1631778 1117710967984728375763 [1636386] 1117715717835253777911 = true := by decide +kernel

theorem hybD50_blk3 : R5Hyb.hybChain 1636386 1117715717835253777911 [1640622] 1117728032492614358696 = true := by decide +kernel

theorem hybD50_main (h0 : (1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1623486 - 1)) :
    (∀ t, 1623486 ≤ t → t ≤ 1640621 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1640621) :=
  R5Hyb.hyb_blocks_end 1623486 1117718060792330650799 1640621 1117728032492614358696
    [([1627615], 1117707296307316597289), ([1631778], 1117710967984728375763), ([1636386], 1117715717835253777911), ([1640622], 1117728032492614358696)]
    ⟨hybD50_blk0, hybD50_blk1, hybD50_blk2, hybD50_blk3, trivial⟩ rfl rfl h0
