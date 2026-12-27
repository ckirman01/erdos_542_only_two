import parts.R5HybFrame

/-!
# R5HybD13 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD13`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D13.lean (frame copy dropped).  7 blocks `hybD13_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD13_main`: statement of the old end theorem (premise h0 kept); windows t = 928446 .. 947392.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD13_blk0 : R5Hyb.hybChain 928446 1117690156707949799831 [931165] 1117723789492753893826 = true := by decide +kernel

theorem hybD13_blk1 : R5Hyb.hybChain 931165 1117723789492753893826 [933644] 1117706285282713268487 = true := by decide +kernel

theorem hybD13_blk2 : R5Hyb.hybChain 933644 1117706285282713268487 [936495] 1117718764493535717973 = true := by decide +kernel

theorem hybD13_blk3 : R5Hyb.hybChain 936495 1117718764493535717973 [939303] 1117731758842694949264 = true := by decide +kernel

theorem hybD13_blk4 : R5Hyb.hybChain 939303 1117731758842694949264 [941718] 1117729377161129008421 = true := by decide +kernel

theorem hybD13_blk5 : R5Hyb.hybChain 941718 1117729377161129008421 [944646] 1117691690751428146488 = true := by decide +kernel

theorem hybD13_blk6 : R5Hyb.hybChain 944646 1117691690751428146488 [947393] 1117694292431438897108 = true := by decide +kernel

theorem hybD13_main (h0 : (1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (928446 - 1)) :
    (∀ t, 928446 ≤ t → t ≤ 947392 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 947392) :=
  R5Hyb.hyb_blocks_end 928446 1117690156707949799831 947392 1117694292431438897108
    [([931165], 1117723789492753893826), ([933644], 1117706285282713268487), ([936495], 1117718764493535717973), ([939303], 1117731758842694949264), ([941718], 1117729377161129008421), ([944646], 1117691690751428146488), ([947393], 1117694292431438897108)]
    ⟨hybD13_blk0, hybD13_blk1, hybD13_blk2, hybD13_blk3, hybD13_blk4, hybD13_blk5, hybD13_blk6, trivial⟩ rfl rfl h0
