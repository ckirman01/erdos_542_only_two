import parts.R5HybFrame

/-!
# R5HybD12 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD12`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D12.lean (frame copy dropped).  6 blocks `hybD12_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD12_main`: statement of the old end theorem (premise h0 kept); windows t = 909733 .. 928445.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD12_blk0 : R5Hyb.hybChain 909733 1117708713979966403729 [912186] 1117711555002799086489 = true := by decide +kernel

theorem hybD12_blk1 : R5Hyb.hybChain 912186 1117711555002799086489 [915315] 1117739382932156685973 = true := by decide +kernel

theorem hybD12_blk2 : R5Hyb.hybChain 915315 1117739382932156685973 [918474] 1117732357158891539334 = true := by decide +kernel

theorem hybD12_blk3 : R5Hyb.hybChain 918474 1117732357158891539334 [921692] 1117700358630066991624 = true := by decide +kernel

theorem hybD12_blk4 : R5Hyb.hybChain 921692 1117700358630066991624 [925155] 1117714054186022589186 = true := by decide +kernel

theorem hybD12_blk5 : R5Hyb.hybChain 925155 1117714054186022589186 [928446] 1117690156707949799831 = true := by decide +kernel

theorem hybD12_main (h0 : (1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (909733 - 1)) :
    (∀ t, 909733 ≤ t → t ≤ 928445 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 928445) :=
  R5Hyb.hyb_blocks_end 909733 1117708713979966403729 928445 1117690156707949799831
    [([912186], 1117711555002799086489), ([915315], 1117739382932156685973), ([918474], 1117732357158891539334), ([921692], 1117700358630066991624), ([925155], 1117714054186022589186), ([928446], 1117690156707949799831)]
    ⟨hybD12_blk0, hybD12_blk1, hybD12_blk2, hybD12_blk3, hybD12_blk4, hybD12_blk5, trivial⟩ rfl rfl h0
