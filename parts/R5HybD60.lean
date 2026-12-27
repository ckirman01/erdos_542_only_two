import parts.R5HybFrame

/-!
# R5HybD60 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD60`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D60.lean (frame copy dropped).  11 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD60_main`: statement of the old end theorem (premise h0 kept); windows t = 1811922 .. 1829678.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD60_blk0 : R5Hyb.hybChain 1811922 1117710564364787607033 [1813550] 1117715984444417940155 = true := by decide +kernel

theorem hybD60_blk1 : R5Hyb.hybChain 1813550 1117715984444417940155 [1815116] 1117724797868475034584 = true := by decide +kernel

theorem hybD60_blk2 : R5Hyb.hybChain 1815116 1117724797868475034584 [1816626] 1117724930185956187195 = true := by decide +kernel

theorem hybD60_blk3 : R5Hyb.hybChain 1816626 1117724930185956187195 [1817984] 1117720212612816966097 = true := by decide +kernel

theorem hybD60_blk4 : R5Hyb.hybChain 1817984 1117720212612816966097 [1819446] 1117720744103724890625 = true := by decide +kernel

theorem hybD60_blk5 : R5Hyb.hybChain 1819446 1117720744103724890625 [1821066] 1117723328840335237068 = true := by decide +kernel

theorem hybD60_blk6 : R5Hyb.hybChain 1821066 1117723328840335237068 [1822746] 1117712238876993624026 = true := by decide +kernel

theorem hybD60_blk7 : R5Hyb.hybChain 1822746 1117712238876993624026 [1824342] 1117723304289024700382 = true := by decide +kernel

theorem hybD60_blk8 : R5Hyb.hybChain 1824342 1117723304289024700382 [1825878] 1117718801076905525541 = true := by decide +kernel

theorem hybD60_blk9 : R5Hyb.hybChain 1825878 1117718801076905525541 [1827657] 1117703627141236883599 = true := by decide +kernel

theorem hybD60_blk10 : R5Hyb.hybChain 1827657 1117703627141236883599 [1829679] 1117707718349467644743 = true := by decide +kernel

theorem hybD60_main (h0 : (1117710564364787607033 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1811922 - 1)) :
    (∀ t, 1811922 ≤ t → t ≤ 1829678 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1829678) :=
  R5Hyb.hyb_blocks_end 1811922 1117710564364787607033 1829678 1117707718349467644743
    [([1813550], 1117715984444417940155), ([1815116], 1117724797868475034584), ([1816626], 1117724930185956187195), ([1817984], 1117720212612816966097), ([1819446], 1117720744103724890625), ([1821066], 1117723328840335237068), ([1822746], 1117712238876993624026), ([1824342], 1117723304289024700382), ([1825878], 1117718801076905525541), ([1827657], 1117703627141236883599), ([1829679], 1117707718349467644743)]
    ⟨hybD60_blk0, hybD60_blk1, hybD60_blk2, hybD60_blk3, hybD60_blk4, hybD60_blk5, hybD60_blk6, hybD60_blk7, hybD60_blk8, hybD60_blk9, hybD60_blk10, trivial⟩ rfl rfl h0
