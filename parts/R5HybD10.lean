import parts.R5HybFrame

/-!
# R5HybD10 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD10`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D10.lean (frame copy dropped).  12 blocks `hybD10_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD10_main`: statement of the old end theorem (premise h0 kept); windows t = 871045 .. 890595.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD10_blk0 : R5Hyb.hybChain 871045 1117712164816887378632 [872418] 1117714449486427187804 = true := by decide +kernel

theorem hybD10_blk1 : R5Hyb.hybChain 872418 1117714449486427187804 [873615] 1117751773245013924375 = true := by decide +kernel

theorem hybD10_blk2 : R5Hyb.hybChain 873615 1117751773245013924375 [875046] 1117708528954738024173 = true := by decide +kernel

theorem hybD10_blk3 : R5Hyb.hybChain 875046 1117708528954738024173 [876990] 1117704266324284840025 = true := by decide +kernel

theorem hybD10_blk4 : R5Hyb.hybChain 876990 1117704266324284840025 [878628] 1117732213359706756899 = true := by decide +kernel

theorem hybD10_blk5 : R5Hyb.hybChain 878628 1117732213359706756899 [880518] 1117720272828812012338 = true := by decide +kernel

theorem hybD10_blk6 : R5Hyb.hybChain 880518 1117720272828812012338 [882006] 1117709692125420656988 = true := by decide +kernel

theorem hybD10_blk7 : R5Hyb.hybChain 882006 1117709692125420656988 [883348] 1117695728716178370542 = true := by decide +kernel

theorem hybD10_blk8 : R5Hyb.hybChain 883348 1117695728716178370542 [885198] 1117681072131957708278 = true := by decide +kernel

theorem hybD10_blk9 : R5Hyb.hybChain 885198 1117681072131957708278 [887262] 1117714449016560277053 = true := by decide +kernel

theorem hybD10_blk10 : R5Hyb.hybChain 887262 1117714449016560277053 [889042] 1117747471645698810814 = true := by decide +kernel

theorem hybD10_blk11 : R5Hyb.hybChain 889042 1117747471645698810814 [890596] 1117711369294217216208 = true := by decide +kernel

theorem hybD10_main (h0 : (1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (871045 - 1)) :
    (∀ t, 871045 ≤ t → t ≤ 890595 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 890595) :=
  R5Hyb.hyb_blocks_end 871045 1117712164816887378632 890595 1117711369294217216208
    [([872418], 1117714449486427187804), ([873615], 1117751773245013924375), ([875046], 1117708528954738024173), ([876990], 1117704266324284840025), ([878628], 1117732213359706756899), ([880518], 1117720272828812012338), ([882006], 1117709692125420656988), ([883348], 1117695728716178370542), ([885198], 1117681072131957708278), ([887262], 1117714449016560277053), ([889042], 1117747471645698810814), ([890596], 1117711369294217216208)]
    ⟨hybD10_blk0, hybD10_blk1, hybD10_blk2, hybD10_blk3, hybD10_blk4, hybD10_blk5, hybD10_blk6, hybD10_blk7, hybD10_blk8, hybD10_blk9, hybD10_blk10, hybD10_blk11, trivial⟩ rfl rfl h0
