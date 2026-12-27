import parts.R5HybFrame

/-!
# R5HybD38 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD38`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D38.lean (frame copy dropped).  7 blocks `hybD38_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD38_main`: statement of the old end theorem (premise h0 kept); windows t = 1403773 .. 1423377.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD38_blk0 : R5Hyb.hybChain 1403773 1117704497206679539216 [1406980] 1117700443698230195493 = true := by decide +kernel

theorem hybD38_blk1 : R5Hyb.hybChain 1406980 1117700443698230195493 [1410294] 1117721634171041410962 = true := by decide +kernel

theorem hybD38_blk2 : R5Hyb.hybChain 1410294 1117721634171041410962 [1413019] 1117723142373556616412 = true := by decide +kernel

theorem hybD38_blk3 : R5Hyb.hybChain 1413019 1117723142373556616412 [1415838] 1117713832172213428232 = true := by decide +kernel

theorem hybD38_blk4 : R5Hyb.hybChain 1415838 1117713832172213428232 [1418682] 1117711286849348302223 = true := by decide +kernel

theorem hybD38_blk5 : R5Hyb.hybChain 1418682 1117711286849348302223 [1421030] 1117697059695012729457 = true := by decide +kernel

theorem hybD38_blk6 : R5Hyb.hybChain 1421030 1117697059695012729457 [1423378] 1117719089312169665347 = true := by decide +kernel

theorem hybD38_main (h0 : (1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1403773 - 1)) :
    (∀ t, 1403773 ≤ t → t ≤ 1423377 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1423377) :=
  R5Hyb.hyb_blocks_end 1403773 1117704497206679539216 1423377 1117719089312169665347
    [([1406980], 1117700443698230195493), ([1410294], 1117721634171041410962), ([1413019], 1117723142373556616412), ([1415838], 1117713832172213428232), ([1418682], 1117711286849348302223), ([1421030], 1117697059695012729457), ([1423378], 1117719089312169665347)]
    ⟨hybD38_blk0, hybD38_blk1, hybD38_blk2, hybD38_blk3, hybD38_blk4, hybD38_blk5, hybD38_blk6, trivial⟩ rfl rfl h0
