import parts.R5HybFrame

/-!
# R5HybD37 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD37`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D37.lean (frame copy dropped).  5 blocks `hybD37_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD37_main`: statement of the old end theorem (premise h0 kept); windows t = 1383785 .. 1403772.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD37_blk0 : R5Hyb.hybChain 1383785 1117717090418133429682 [1388112] 1117724091609676726226 = true := by decide +kernel

theorem hybD37_blk1 : R5Hyb.hybChain 1388112 1117724091609676726226 [1392191] 1117729599165309592218 = true := by decide +kernel

theorem hybD37_blk2 : R5Hyb.hybChain 1392191 1117729599165309592218 [1396416] 1117722795136539829276 = true := by decide +kernel

theorem hybD37_blk3 : R5Hyb.hybChain 1396416 1117722795136539829276 [1400181] 1117716402257503195070 = true := by decide +kernel

theorem hybD37_blk4 : R5Hyb.hybChain 1400181 1117716402257503195070 [1403773] 1117704497206679539216 = true := by decide +kernel

theorem hybD37_main (h0 : (1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1383785 - 1)) :
    (∀ t, 1383785 ≤ t → t ≤ 1403772 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1403772) :=
  R5Hyb.hyb_blocks_end 1383785 1117717090418133429682 1403772 1117704497206679539216
    [([1388112], 1117724091609676726226), ([1392191], 1117729599165309592218), ([1396416], 1117722795136539829276), ([1400181], 1117716402257503195070), ([1403773], 1117704497206679539216)]
    ⟨hybD37_blk0, hybD37_blk1, hybD37_blk2, hybD37_blk3, hybD37_blk4, trivial⟩ rfl rfl h0
