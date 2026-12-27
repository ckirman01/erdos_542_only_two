import parts.R5HybFrame

/-!
# R5HybD14 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD14`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D14.lean (frame copy dropped).  8 blocks `hybD14_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD14_main`: statement of the old end theorem (premise h0 kept); windows t = 947393 .. 965754.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD14_blk0 : R5Hyb.hybChain 947393 1117694292431438897108 [950406] 1117730071141390926383 = true := by decide +kernel

theorem hybD14_blk1 : R5Hyb.hybChain 950406 1117730071141390926383 [952817] 1117729800662289276800 = true := by decide +kernel

theorem hybD14_blk2 : R5Hyb.hybChain 952817 1117729800662289276800 [955162] 1117722737568426174439 = true := by decide +kernel

theorem hybD14_blk3 : R5Hyb.hybChain 955162 1117722737568426174439 [957231] 1117719485585105122168 = true := by decide +kernel

theorem hybD14_blk4 : R5Hyb.hybChain 957231 1117719485585105122168 [959459] 1117744073312202367294 = true := by decide +kernel

theorem hybD14_blk5 : R5Hyb.hybChain 959459 1117744073312202367294 [961494] 1117707920385245572479 = true := by decide +kernel

theorem hybD14_blk6 : R5Hyb.hybChain 961494 1117707920385245572479 [963549] 1117719802547419925656 = true := by decide +kernel

theorem hybD14_blk7 : R5Hyb.hybChain 963549 1117719802547419925656 [965755] 1117711945498858211581 = true := by decide +kernel

theorem hybD14_main (h0 : (1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (947393 - 1)) :
    (∀ t, 947393 ≤ t → t ≤ 965754 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 965754) :=
  R5Hyb.hyb_blocks_end 947393 1117694292431438897108 965754 1117711945498858211581
    [([950406], 1117730071141390926383), ([952817], 1117729800662289276800), ([955162], 1117722737568426174439), ([957231], 1117719485585105122168), ([959459], 1117744073312202367294), ([961494], 1117707920385245572479), ([963549], 1117719802547419925656), ([965755], 1117711945498858211581)]
    ⟨hybD14_blk0, hybD14_blk1, hybD14_blk2, hybD14_blk3, hybD14_blk4, hybD14_blk5, hybD14_blk6, hybD14_blk7, trivial⟩ rfl rfl h0
