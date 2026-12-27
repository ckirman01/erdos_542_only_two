import parts.R5HybFrame

/-!
# R5HybD43 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD43`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D43.lean (frame copy dropped).  5 blocks `hybD43_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD43_main`: statement of the old end theorem (premise h0 kept); windows t = 1495604 .. 1514534.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD43_blk0 : R5Hyb.hybChain 1495604 1117738647588610009912 [1499498] 1117718925413859196011 = true := by decide +kernel

theorem hybD43_blk1 : R5Hyb.hybChain 1499498 1117718925413859196011 [1503246] 1117718789176118187430 = true := by decide +kernel

theorem hybD43_blk2 : R5Hyb.hybChain 1503246 1117718789176118187430 [1506714] 1117714572881662480377 = true := by decide +kernel

theorem hybD43_blk3 : R5Hyb.hybChain 1506714 1117714572881662480377 [1510314] 1117707660663898455271 = true := by decide +kernel

theorem hybD43_blk4 : R5Hyb.hybChain 1510314 1117707660663898455271 [1514535] 1117732098336415134049 = true := by decide +kernel

theorem hybD43_main (h0 : (1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1495604 - 1)) :
    (∀ t, 1495604 ≤ t → t ≤ 1514534 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1514534) :=
  R5Hyb.hyb_blocks_end 1495604 1117738647588610009912 1514534 1117732098336415134049
    [([1499498], 1117718925413859196011), ([1503246], 1117718789176118187430), ([1506714], 1117714572881662480377), ([1510314], 1117707660663898455271), ([1514535], 1117732098336415134049)]
    ⟨hybD43_blk0, hybD43_blk1, hybD43_blk2, hybD43_blk3, hybD43_blk4, trivial⟩ rfl rfl h0
