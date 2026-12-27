import parts.R5HybFrame

/-!
# R5HybD54 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD54`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D54.lean (frame copy dropped).  5 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD54_main`: statement of the old end theorem (premise h0 kept); windows t = 1696175 .. 1714324.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD54_blk0 : R5Hyb.hybChain 1696175 1117707685911251385002 [1699746] 1117721859010071316324 = true := by decide +kernel

theorem hybD54_blk1 : R5Hyb.hybChain 1699746 1117721859010071316324 [1702830] 1117711031384260804529 = true := by decide +kernel

theorem hybD54_blk2 : R5Hyb.hybChain 1702830 1117711031384260804529 [1706106] 1117715152535070358052 = true := by decide +kernel

theorem hybD54_blk3 : R5Hyb.hybChain 1706106 1117715152535070358052 [1710325] 1117721774301697627665 = true := by decide +kernel

theorem hybD54_blk4 : R5Hyb.hybChain 1710325 1117721774301697627665 [1714325] 1117705469341604751301 = true := by decide +kernel

theorem hybD54_main (h0 : (1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1696175 - 1)) :
    (∀ t, 1696175 ≤ t → t ≤ 1714324 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1714324) :=
  R5Hyb.hyb_blocks_end 1696175 1117707685911251385002 1714324 1117705469341604751301
    [([1699746], 1117721859010071316324), ([1702830], 1117711031384260804529), ([1706106], 1117715152535070358052), ([1710325], 1117721774301697627665), ([1714325], 1117705469341604751301)]
    ⟨hybD54_blk0, hybD54_blk1, hybD54_blk2, hybD54_blk3, hybD54_blk4, trivial⟩ rfl rfl h0
