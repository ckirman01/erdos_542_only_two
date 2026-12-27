import parts.R5HybFrame

/-!
# R5HybD52 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD52`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D52.lean (frame copy dropped).  5 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD52_main`: statement of the old end theorem (premise h0 kept); windows t = 1659906 .. 1677651.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD52_blk0 : R5Hyb.hybChain 1659906 1117727796554680223622 [1663935] 1117726076986326392130 = true := by decide +kernel

theorem hybD52_blk1 : R5Hyb.hybChain 1663935 1117726076986326392130 [1667662] 1117717833107907476106 = true := by decide +kernel

theorem hybD52_blk2 : R5Hyb.hybChain 1667662 1117717833107907476106 [1671078] 1117703877662341077721 = true := by decide +kernel

theorem hybD52_blk3 : R5Hyb.hybChain 1671078 1117703877662341077721 [1674535] 1117694336051582927343 = true := by decide +kernel

theorem hybD52_blk4 : R5Hyb.hybChain 1674535 1117694336051582927343 [1677652] 1117719192540969064511 = true := by decide +kernel

theorem hybD52_main (h0 : (1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1659906 - 1)) :
    (∀ t, 1659906 ≤ t → t ≤ 1677651 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1677651) :=
  R5Hyb.hyb_blocks_end 1659906 1117727796554680223622 1677651 1117719192540969064511
    [([1663935], 1117726076986326392130), ([1667662], 1117717833107907476106), ([1671078], 1117703877662341077721), ([1674535], 1117694336051582927343), ([1677652], 1117719192540969064511)]
    ⟨hybD52_blk0, hybD52_blk1, hybD52_blk2, hybD52_blk3, hybD52_blk4, trivial⟩ rfl rfl h0
