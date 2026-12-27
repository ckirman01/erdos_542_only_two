import parts.R5HybFrame

/-!
# R5HybD42 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD42`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D42.lean (frame copy dropped).  5 blocks `hybD42_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD42_main`: statement of the old end theorem (premise h0 kept); windows t = 1478958 .. 1495603.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD42_blk0 : R5Hyb.hybChain 1478958 1117723649345277275117 [1482198] 1117727587501335909157 = true := by decide +kernel

theorem hybD42_blk1 : R5Hyb.hybChain 1482198 1117727587501335909157 [1485270] 1117715373385328712595 = true := by decide +kernel

theorem hybD42_blk2 : R5Hyb.hybChain 1485270 1117715373385328712595 [1488558] 1117708087927245999700 = true := by decide +kernel

theorem hybD42_blk3 : R5Hyb.hybChain 1488558 1117708087927245999700 [1491720] 1117725679892033088851 = true := by decide +kernel

theorem hybD42_blk4 : R5Hyb.hybChain 1491720 1117725679892033088851 [1495604] 1117738647588610009912 = true := by decide +kernel

theorem hybD42_main (h0 : (1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1478958 - 1)) :
    (∀ t, 1478958 ≤ t → t ≤ 1495603 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1495603) :=
  R5Hyb.hyb_blocks_end 1478958 1117723649345277275117 1495603 1117738647588610009912
    [([1482198], 1117727587501335909157), ([1485270], 1117715373385328712595), ([1488558], 1117708087927245999700), ([1491720], 1117725679892033088851), ([1495604], 1117738647588610009912)]
    ⟨hybD42_blk0, hybD42_blk1, hybD42_blk2, hybD42_blk3, hybD42_blk4, trivial⟩ rfl rfl h0
