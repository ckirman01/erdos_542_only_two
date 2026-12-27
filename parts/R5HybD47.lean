import parts.R5HybFrame

/-!
# R5HybD47 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD47`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D47.lean (frame copy dropped).  8 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD47_main`: statement of the old end theorem (premise h0 kept); windows t = 1568980 .. 1587584.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD47_blk0 : R5Hyb.hybChain 1568980 1117716177012021047781 [1571357] 1117724275565604559933 = true := by decide +kernel

theorem hybD47_blk1 : R5Hyb.hybChain 1571357 1117724275565604559933 [1573854] 1117718829454802691297 = true := by decide +kernel

theorem hybD47_blk2 : R5Hyb.hybChain 1573854 1117718829454802691297 [1576004] 1117729563137188140703 = true := by decide +kernel

theorem hybD47_blk3 : R5Hyb.hybChain 1576004 1117729563137188140703 [1578269] 1117710780533876900548 = true := by decide +kernel

theorem hybD47_blk4 : R5Hyb.hybChain 1578269 1117710780533876900548 [1580562] 1117707737851223603323 = true := by decide +kernel

theorem hybD47_blk5 : R5Hyb.hybChain 1580562 1117707737851223603323 [1582906] 1117710314098848363397 = true := by decide +kernel

theorem hybD47_blk6 : R5Hyb.hybChain 1582906 1117710314098848363397 [1585146] 1117704265282946353261 = true := by decide +kernel

theorem hybD47_blk7 : R5Hyb.hybChain 1585146 1117704265282946353261 [1587585] 1117704236311367767454 = true := by decide +kernel

theorem hybD47_main (h0 : (1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1568980 - 1)) :
    (∀ t, 1568980 ≤ t → t ≤ 1587584 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1587584) :=
  R5Hyb.hyb_blocks_end 1568980 1117716177012021047781 1587584 1117704236311367767454
    [([1571357], 1117724275565604559933), ([1573854], 1117718829454802691297), ([1576004], 1117729563137188140703), ([1578269], 1117710780533876900548), ([1580562], 1117707737851223603323), ([1582906], 1117710314098848363397), ([1585146], 1117704265282946353261), ([1587585], 1117704236311367767454)]
    ⟨hybD47_blk0, hybD47_blk1, hybD47_blk2, hybD47_blk3, hybD47_blk4, hybD47_blk5, hybD47_blk6, hybD47_blk7, trivial⟩ rfl rfl h0
