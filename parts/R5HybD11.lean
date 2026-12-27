import parts.R5HybFrame

/-!
# R5HybD11 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD11`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D11.lean (frame copy dropped).  11 blocks `hybD11_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD11_main`: statement of the old end theorem (premise h0 kept); windows t = 890596 .. 909732.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD11_blk0 : R5Hyb.hybChain 890596 1117711369294217216208 [891885] 1117724653037743274904 = true := by decide +kernel

theorem hybD11_blk1 : R5Hyb.hybChain 891885 1117724653037743274904 [893418] 1117732910022235570637 = true := by decide +kernel

theorem hybD11_blk2 : R5Hyb.hybChain 893418 1117732910022235570637 [894905] 1117706777596465715896 = true := by decide +kernel

theorem hybD11_blk3 : R5Hyb.hybChain 894905 1117706777596465715896 [896709] 1117716545742102590674 = true := by decide +kernel

theorem hybD11_blk4 : R5Hyb.hybChain 896709 1117716545742102590674 [898505] 1117692750947011158840 = true := by decide +kernel

theorem hybD11_blk5 : R5Hyb.hybChain 898505 1117692750947011158840 [900212] 1117722911565759841719 = true := by decide +kernel

theorem hybD11_blk6 : R5Hyb.hybChain 900212 1117722911565759841719 [901902] 1117733848493773375354 = true := by decide +kernel

theorem hybD11_blk7 : R5Hyb.hybChain 901902 1117733848493773375354 [903846] 1117716723945143582581 = true := by decide +kernel

theorem hybD11_blk8 : R5Hyb.hybChain 903846 1117716723945143582581 [905538] 1117712427647419983655 = true := by decide +kernel

theorem hybD11_blk9 : R5Hyb.hybChain 905538 1117712427647419983655 [907470] 1117720183497458994285 = true := by decide +kernel

theorem hybD11_blk10 : R5Hyb.hybChain 907470 1117720183497458994285 [909733] 1117708713979966403729 = true := by decide +kernel

theorem hybD11_main (h0 : (1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (890596 - 1)) :
    (∀ t, 890596 ≤ t → t ≤ 909732 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 909732) :=
  R5Hyb.hyb_blocks_end 890596 1117711369294217216208 909732 1117708713979966403729
    [([891885], 1117724653037743274904), ([893418], 1117732910022235570637), ([894905], 1117706777596465715896), ([896709], 1117716545742102590674), ([898505], 1117692750947011158840), ([900212], 1117722911565759841719), ([901902], 1117733848493773375354), ([903846], 1117716723945143582581), ([905538], 1117712427647419983655), ([907470], 1117720183497458994285), ([909733], 1117708713979966403729)]
    ⟨hybD11_blk0, hybD11_blk1, hybD11_blk2, hybD11_blk3, hybD11_blk4, hybD11_blk5, hybD11_blk6, hybD11_blk7, hybD11_blk8, hybD11_blk9, hybD11_blk10, trivial⟩ rfl rfl h0
