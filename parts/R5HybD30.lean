import parts.R5HybFrame

/-!
# R5HybD30 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD30`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D30.lean (frame copy dropped).  6 blocks `hybD30_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD30_main`: statement of the old end theorem (premise h0 kept); windows t = 1250668 .. 1268221.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD30_blk0 : R5Hyb.hybChain 1250668 1117696620525661499643 [1253085] 1117714121536797092522 = true := by decide +kernel

theorem hybD30_blk1 : R5Hyb.hybChain 1253085 1117714121536797092522 [1255854] 1117732378727472681433 = true := by decide +kernel

theorem hybD30_blk2 : R5Hyb.hybChain 1255854 1117732378727472681433 [1258266] 1117716284038396207861 = true := by decide +kernel

theorem hybD30_blk3 : R5Hyb.hybChain 1258266 1117716284038396207861 [1261086] 1117707824873631798490 = true := by decide +kernel

theorem hybD30_blk4 : R5Hyb.hybChain 1261086 1117707824873631798490 [1264686] 1117715238342109198741 = true := by decide +kernel

theorem hybD30_blk5 : R5Hyb.hybChain 1264686 1117715238342109198741 [1268222] 1117703594940674296346 = true := by decide +kernel

theorem hybD30_main (h0 : (1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1250668 - 1)) :
    (∀ t, 1250668 ≤ t → t ≤ 1268221 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1268221) :=
  R5Hyb.hyb_blocks_end 1250668 1117696620525661499643 1268221 1117703594940674296346
    [([1253085], 1117714121536797092522), ([1255854], 1117732378727472681433), ([1258266], 1117716284038396207861), ([1261086], 1117707824873631798490), ([1264686], 1117715238342109198741), ([1268222], 1117703594940674296346)]
    ⟨hybD30_blk0, hybD30_blk1, hybD30_blk2, hybD30_blk3, hybD30_blk4, hybD30_blk5, trivial⟩ rfl rfl h0
