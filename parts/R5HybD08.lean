import parts.R5HybFrame

/-!
# R5HybD08 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD08`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D08.lean (frame copy dropped).  8 blocks `hybD8_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD8_main`: statement of the old end theorem (premise h0 kept); windows t = 833694 .. 851149.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD8_blk0 : R5Hyb.hybChain 833694 1117699042368285814357 [835711] 1117720078268329910910 = true := by decide +kernel

theorem hybD8_blk1 : R5Hyb.hybChain 835711 1117720078268329910910 [837425] 1117712685128542498829 = true := by decide +kernel

theorem hybD8_blk2 : R5Hyb.hybChain 837425 1117712685128542498829 [839345] 1117708920088178477039 = true := by decide +kernel

theorem hybD8_blk3 : R5Hyb.hybChain 839345 1117708920088178477039 [841304] 1117713480314603041390 = true := by decide +kernel

theorem hybD8_blk4 : R5Hyb.hybChain 841304 1117713480314603041390 [843444] 1117672859916143036600 = true := by decide +kernel

theorem hybD8_blk5 : R5Hyb.hybChain 843444 1117672859916143036600 [845945] 1117717614564551398319 = true := by decide +kernel

theorem hybD8_blk6 : R5Hyb.hybChain 845945 1117717614564551398319 [848434] 1117729022130055528669 = true := by decide +kernel

theorem hybD8_blk7 : R5Hyb.hybChain 848434 1117729022130055528669 [851150] 1117714036418894983666 = true := by decide +kernel

theorem hybD8_main (h0 : (1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (833694 - 1)) :
    (∀ t, 833694 ≤ t → t ≤ 851149 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 851149) :=
  R5Hyb.hyb_blocks_end 833694 1117699042368285814357 851149 1117714036418894983666
    [([835711], 1117720078268329910910), ([837425], 1117712685128542498829), ([839345], 1117708920088178477039), ([841304], 1117713480314603041390), ([843444], 1117672859916143036600), ([845945], 1117717614564551398319), ([848434], 1117729022130055528669), ([851150], 1117714036418894983666)]
    ⟨hybD8_blk0, hybD8_blk1, hybD8_blk2, hybD8_blk3, hybD8_blk4, hybD8_blk5, hybD8_blk6, hybD8_blk7, trivial⟩ rfl rfl h0
