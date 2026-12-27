import parts.R5HybFrame

/-!
# R5HybD07 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD07`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D07.lean (frame copy dropped).  11 blocks `hybD7_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD7_main`: statement of the old end theorem (premise h0 kept); windows t = 814134 .. 833693.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD7_blk0 : R5Hyb.hybChain 814134 1117714872222803594156 [815605] 1117736372165235630196 = true := by decide +kernel

theorem hybD7_blk1 : R5Hyb.hybChain 815605 1117736372165235630196 [816785] 1117705807829599827551 = true := by decide +kernel

theorem hybD7_blk2 : R5Hyb.hybChain 816785 1117705807829599827551 [818214] 1117693424740720133888 = true := by decide +kernel

theorem hybD7_blk3 : R5Hyb.hybChain 818214 1117693424740720133888 [819796] 1117700106872629113342 = true := by decide +kernel

theorem hybD7_blk4 : R5Hyb.hybChain 819796 1117700106872629113342 [821528] 1117677951086272127055 = true := by decide +kernel

theorem hybD7_blk5 : R5Hyb.hybChain 821528 1117677951086272127055 [823458] 1117705951945691014345 = true := by decide +kernel

theorem hybD7_blk6 : R5Hyb.hybChain 823458 1117705951945691014345 [825294] 1117725152008963807795 = true := by decide +kernel

theorem hybD7_blk7 : R5Hyb.hybChain 825294 1117725152008963807795 [827538] 1117709307140322219599 = true := by decide +kernel

theorem hybD7_blk8 : R5Hyb.hybChain 827538 1117709307140322219599 [829662] 1117713377628100533893 = true := by decide +kernel

theorem hybD7_blk9 : R5Hyb.hybChain 829662 1117713377628100533893 [831606] 1117714497861810456104 = true := by decide +kernel

theorem hybD7_blk10 : R5Hyb.hybChain 831606 1117714497861810456104 [833694] 1117699042368285814357 = true := by decide +kernel

theorem hybD7_main (h0 : (1117714872222803594156 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (814134 - 1)) :
    (∀ t, 814134 ≤ t → t ≤ 833693 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 833693) :=
  R5Hyb.hyb_blocks_end 814134 1117714872222803594156 833693 1117699042368285814357
    [([815605], 1117736372165235630196), ([816785], 1117705807829599827551), ([818214], 1117693424740720133888), ([819796], 1117700106872629113342), ([821528], 1117677951086272127055), ([823458], 1117705951945691014345), ([825294], 1117725152008963807795), ([827538], 1117709307140322219599), ([829662], 1117713377628100533893), ([831606], 1117714497861810456104), ([833694], 1117699042368285814357)]
    ⟨hybD7_blk0, hybD7_blk1, hybD7_blk2, hybD7_blk3, hybD7_blk4, hybD7_blk5, hybD7_blk6, hybD7_blk7, hybD7_blk8, hybD7_blk9, hybD7_blk10, trivial⟩ rfl rfl h0
