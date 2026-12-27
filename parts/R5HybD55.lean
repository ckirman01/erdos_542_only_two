import parts.R5HybFrame

/-!
# R5HybD55 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD55`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D55.lean (frame copy dropped).  6 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD55_main`: statement of the old end theorem (premise h0 kept); windows t = 1714325 .. 1733717.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD55_blk0 : R5Hyb.hybChain 1714325 1117705469341604751301 [1718054] 1117721481177891442426 = true := by decide +kernel

theorem hybD55_blk1 : R5Hyb.hybChain 1718054 1117721481177891442426 [1721439] 1117709944879305962035 = true := by decide +kernel

theorem hybD55_blk2 : R5Hyb.hybChain 1721439 1117709944879305962035 [1724668] 1117713910132511278615 = true := by decide +kernel

theorem hybD55_blk3 : R5Hyb.hybChain 1724668 1117713910132511278615 [1728243] 1117720281471782056695 = true := by decide +kernel

theorem hybD55_blk4 : R5Hyb.hybChain 1728243 1117720281471782056695 [1730927] 1117708667571213941936 = true := by decide +kernel

theorem hybD55_blk5 : R5Hyb.hybChain 1730927 1117708667571213941936 [1733718] 1117719753328975792892 = true := by decide +kernel

theorem hybD55_main (h0 : (1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1714325 - 1)) :
    (∀ t, 1714325 ≤ t → t ≤ 1733717 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1733717) :=
  R5Hyb.hyb_blocks_end 1714325 1117705469341604751301 1733717 1117719753328975792892
    [([1718054], 1117721481177891442426), ([1721439], 1117709944879305962035), ([1724668], 1117713910132511278615), ([1728243], 1117720281471782056695), ([1730927], 1117708667571213941936), ([1733718], 1117719753328975792892)]
    ⟨hybD55_blk0, hybD55_blk1, hybD55_blk2, hybD55_blk3, hybD55_blk4, hybD55_blk5, trivial⟩ rfl rfl h0
