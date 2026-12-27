import parts.R5HybFrame

/-!
# R5HybD09 (task t94, package P7 part 1)   module `parts.r5p7d1.R5HybD09`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D09.lean (frame copy dropped).  10 blocks `hybD9_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD9_main`: statement of the old end theorem (premise h0 kept); windows t = 851150 .. 871044.
Measured: see parts/r5p7d1/R5P7d1Status.lean.
-/

theorem hybD9_blk0 : R5Hyb.hybChain 851150 1117714036418894983666 [853698] 1117739653126657958461 = true := by decide +kernel

theorem hybD9_blk1 : R5Hyb.hybChain 853698 1117739653126657958461 [856302] 1117719911441888537165 = true := by decide +kernel

theorem hybD9_blk2 : R5Hyb.hybChain 856302 1117719911441888537165 [859226] 1117718715613332564241 = true := by decide +kernel

theorem hybD9_blk3 : R5Hyb.hybChain 859226 1117718715613332564241 [861666] 1117700010098663704973 = true := by decide +kernel

theorem hybD9_blk4 : R5Hyb.hybChain 861666 1117700010098663704973 [863588] 1117710625633087016793 = true := by decide +kernel

theorem hybD9_blk5 : R5Hyb.hybChain 863588 1117710625633087016793 [865182] 1117674582487928929037 = true := by decide +kernel

theorem hybD9_blk6 : R5Hyb.hybChain 865182 1117674582487928929037 [867095] 1117711045275036737937 = true := by decide +kernel

theorem hybD9_blk7 : R5Hyb.hybChain 867095 1117711045275036737937 [868352] 1117708663938676408881 = true := by decide +kernel

theorem hybD9_blk8 : R5Hyb.hybChain 868352 1117708663938676408881 [869718] 1117748218152672500465 = true := by decide +kernel

theorem hybD9_blk9 : R5Hyb.hybChain 869718 1117748218152672500465 [871045] 1117712164816887378632 = true := by decide +kernel

theorem hybD9_main (h0 : (1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (851150 - 1)) :
    (∀ t, 851150 ≤ t → t ≤ 871044 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 871044) :=
  R5Hyb.hyb_blocks_end 851150 1117714036418894983666 871044 1117712164816887378632
    [([853698], 1117739653126657958461), ([856302], 1117719911441888537165), ([859226], 1117718715613332564241), ([861666], 1117700010098663704973), ([863588], 1117710625633087016793), ([865182], 1117674582487928929037), ([867095], 1117711045275036737937), ([868352], 1117708663938676408881), ([869718], 1117748218152672500465), ([871045], 1117712164816887378632)]
    ⟨hybD9_blk0, hybD9_blk1, hybD9_blk2, hybD9_blk3, hybD9_blk4, hybD9_blk5, hybD9_blk6, hybD9_blk7, hybD9_blk8, hybD9_blk9, trivial⟩ rfl rfl h0
