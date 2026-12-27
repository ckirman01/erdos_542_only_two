import parts.R5HybFrame

/-!
# R5HybD23 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD23`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D23.lean (frame copy dropped).  7 blocks `hybD23_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD23_main`: statement of the old end theorem (premise h0 kept); windows t = 1119846 .. 1138973.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD23_blk0 : R5Hyb.hybChain 1119846 1117719645891485751102 [1122862] 1117718377090613985791 = true := by decide +kernel

theorem hybD23_blk1 : R5Hyb.hybChain 1122862 1117718377090613985791 [1125942] 1117692611289241918233 = true := by decide +kernel

theorem hybD23_blk2 : R5Hyb.hybChain 1125942 1117692611289241918233 [1129037] 1117712811772559776136 = true := by decide +kernel

theorem hybD23_blk3 : R5Hyb.hybChain 1129037 1117712811772559776136 [1131738] 1117728597341599335604 = true := by decide +kernel

theorem hybD23_blk4 : R5Hyb.hybChain 1131738 1117728597341599335604 [1133936] 1117719558905813379108 = true := by decide +kernel

theorem hybD23_blk5 : R5Hyb.hybChain 1133936 1117719558905813379108 [1136116] 1117721359664522806299 = true := by decide +kernel

theorem hybD23_blk6 : R5Hyb.hybChain 1136116 1117721359664522806299 [1138974] 1117714938528817480202 = true := by decide +kernel

theorem hybD23_main (h0 : (1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1119846 - 1)) :
    (∀ t, 1119846 ≤ t → t ≤ 1138973 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1138973) :=
  R5Hyb.hyb_blocks_end 1119846 1117719645891485751102 1138973 1117714938528817480202
    [([1122862], 1117718377090613985791), ([1125942], 1117692611289241918233), ([1129037], 1117712811772559776136), ([1131738], 1117728597341599335604), ([1133936], 1117719558905813379108), ([1136116], 1117721359664522806299), ([1138974], 1117714938528817480202)]
    ⟨hybD23_blk0, hybD23_blk1, hybD23_blk2, hybD23_blk3, hybD23_blk4, hybD23_blk5, hybD23_blk6, trivial⟩ rfl rfl h0
