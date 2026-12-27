import parts.R5HybFrame

/-!
# R5HybD26 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD26`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D26.lean (frame copy dropped).  7 blocks `hybD26_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD26_main`: statement of the old end theorem (premise h0 kept); windows t = 1175636 .. 1193394.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD26_blk0 : R5Hyb.hybChain 1175636 1117722261168650338239 [1178286] 1117719107200262052051 = true := by decide +kernel

theorem hybD26_blk1 : R5Hyb.hybChain 1178286 1117719107200262052051 [1180393] 1117696284194814733218 = true := by decide +kernel

theorem hybD26_blk2 : R5Hyb.hybChain 1180393 1117696284194814733218 [1182714] 1117701768195897472806 = true := by decide +kernel

theorem hybD26_blk3 : R5Hyb.hybChain 1182714 1117701768195897472806 [1185201] 1117710471799265642254 = true := by decide +kernel

theorem hybD26_blk4 : R5Hyb.hybChain 1185201 1117710471799265642254 [1187862] 1117736535292721487153 = true := by decide +kernel

theorem hybD26_blk5 : R5Hyb.hybChain 1187862 1117736535292721487153 [1190406] 1117704981866000856053 = true := by decide +kernel

theorem hybD26_blk6 : R5Hyb.hybChain 1190406 1117704981866000856053 [1193395] 1117728747066861481847 = true := by decide +kernel

theorem hybD26_main (h0 : (1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1175636 - 1)) :
    (∀ t, 1175636 ≤ t → t ≤ 1193394 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1193394) :=
  R5Hyb.hyb_blocks_end 1175636 1117722261168650338239 1193394 1117728747066861481847
    [([1178286], 1117719107200262052051), ([1180393], 1117696284194814733218), ([1182714], 1117701768195897472806), ([1185201], 1117710471799265642254), ([1187862], 1117736535292721487153), ([1190406], 1117704981866000856053), ([1193395], 1117728747066861481847)]
    ⟨hybD26_blk0, hybD26_blk1, hybD26_blk2, hybD26_blk3, hybD26_blk4, hybD26_blk5, hybD26_blk6, trivial⟩ rfl rfl h0
