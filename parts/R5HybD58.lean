import parts.R5HybFrame

/-!
# R5HybD58 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD58`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D58.lean (frame copy dropped).  14 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD58_main`: statement of the old end theorem (premise h0 kept); windows t = 1773006 .. 1791941.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD58_blk0 : R5Hyb.hybChain 1773006 1117725602251877162386 [1774326] 1117702827811791559684 = true := by decide +kernel

theorem hybD58_blk1 : R5Hyb.hybChain 1774326 1117702827811791559684 [1775554] 1117715053679300790491 = true := by decide +kernel

theorem hybD58_blk2 : R5Hyb.hybChain 1775554 1117715053679300790491 [1777002] 1117711900889817651627 = true := by decide +kernel

theorem hybD58_blk3 : R5Hyb.hybChain 1777002 1117711900889817651627 [1778334] 1117719023402915396887 = true := by decide +kernel

theorem hybD58_blk4 : R5Hyb.hybChain 1778334 1117719023402915396887 [1779694] 1117703233306211065364 = true := by decide +kernel

theorem hybD58_blk5 : R5Hyb.hybChain 1779694 1117703233306211065364 [1781275] 1117718851929765996148 = true := by decide +kernel

theorem hybD58_blk6 : R5Hyb.hybChain 1781275 1117718851929765996148 [1782786] 1117720549669668439299 = true := by decide +kernel

theorem hybD58_blk7 : R5Hyb.hybChain 1782786 1117720549669668439299 [1784238] 1117702913071328371972 = true := by decide +kernel

theorem hybD58_blk8 : R5Hyb.hybChain 1784238 1117702913071328371972 [1785414] 1117703920758312219363 = true := by decide +kernel

theorem hybD58_blk9 : R5Hyb.hybChain 1785414 1117703920758312219363 [1786845] 1117712153069144808647 = true := by decide +kernel

theorem hybD58_blk10 : R5Hyb.hybChain 1786845 1117712153069144808647 [1788111] 1117725570240241529729 = true := by decide +kernel

theorem hybD58_blk11 : R5Hyb.hybChain 1788111 1117725570240241529729 [1789320] 1117720268680009291511 = true := by decide +kernel

theorem hybD58_blk12 : R5Hyb.hybChain 1789320 1117720268680009291511 [1790681] 1117717654510256346730 = true := by decide +kernel

theorem hybD58_blk13 : R5Hyb.hybChain 1790681 1117717654510256346730 [1791942] 1117703878936323794761 = true := by decide +kernel

theorem hybD58_main (h0 : (1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1773006 - 1)) :
    (∀ t, 1773006 ≤ t → t ≤ 1791941 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703878936323794761 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1791941) :=
  R5Hyb.hyb_blocks_end 1773006 1117725602251877162386 1791941 1117703878936323794761
    [([1774326], 1117702827811791559684), ([1775554], 1117715053679300790491), ([1777002], 1117711900889817651627), ([1778334], 1117719023402915396887), ([1779694], 1117703233306211065364), ([1781275], 1117718851929765996148), ([1782786], 1117720549669668439299), ([1784238], 1117702913071328371972), ([1785414], 1117703920758312219363), ([1786845], 1117712153069144808647), ([1788111], 1117725570240241529729), ([1789320], 1117720268680009291511), ([1790681], 1117717654510256346730), ([1791942], 1117703878936323794761)]
    ⟨hybD58_blk0, hybD58_blk1, hybD58_blk2, hybD58_blk3, hybD58_blk4, hybD58_blk5, hybD58_blk6, hybD58_blk7, hybD58_blk8, hybD58_blk9, hybD58_blk10, hybD58_blk11, hybD58_blk12, hybD58_blk13, trivial⟩ rfl rfl h0
