import parts.R5HybFrame

/-!
# R5HybD40 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD40`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D40.lean (frame copy dropped).  10 blocks `hybD40_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD40_main`: statement of the old end theorem (premise h0 kept); windows t = 1442262 .. 1461341.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD40_blk0 : R5Hyb.hybChain 1442262 1117707914364333782434 [1443690] 1117693463586323064207 = true := by decide +kernel

theorem hybD40_blk1 : R5Hyb.hybChain 1443690 1117693463586323064207 [1445334] 1117707617943175466386 = true := by decide +kernel

theorem hybD40_blk2 : R5Hyb.hybChain 1445334 1117707617943175466386 [1446798] 1117706492663531616606 = true := by decide +kernel

theorem hybD40_blk3 : R5Hyb.hybChain 1446798 1117706492663531616606 [1448742] 1117717814767156082993 = true := by decide +kernel

theorem hybD40_blk4 : R5Hyb.hybChain 1448742 1117717814767156082993 [1450465] 1117732050230039818669 = true := by decide +kernel

theorem hybD40_blk5 : R5Hyb.hybChain 1450465 1117732050230039818669 [1452416] 1117709155377603123162 = true := by decide +kernel

theorem hybD40_blk6 : R5Hyb.hybChain 1452416 1117709155377603123162 [1454474] 1117714672637883363617 = true := by decide +kernel

theorem hybD40_blk7 : R5Hyb.hybChain 1454474 1117714672637883363617 [1457058] 1117720803637523054926 = true := by decide +kernel

theorem hybD40_blk8 : R5Hyb.hybChain 1457058 1117720803637523054926 [1459090] 1117717777108081809404 = true := by decide +kernel

theorem hybD40_blk9 : R5Hyb.hybChain 1459090 1117717777108081809404 [1461342] 1117717063819923574595 = true := by decide +kernel

theorem hybD40_main (h0 : (1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1442262 - 1)) :
    (∀ t, 1442262 ≤ t → t ≤ 1461341 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1461341) :=
  R5Hyb.hyb_blocks_end 1442262 1117707914364333782434 1461341 1117717063819923574595
    [([1443690], 1117693463586323064207), ([1445334], 1117707617943175466386), ([1446798], 1117706492663531616606), ([1448742], 1117717814767156082993), ([1450465], 1117732050230039818669), ([1452416], 1117709155377603123162), ([1454474], 1117714672637883363617), ([1457058], 1117720803637523054926), ([1459090], 1117717777108081809404), ([1461342], 1117717063819923574595)]
    ⟨hybD40_blk0, hybD40_blk1, hybD40_blk2, hybD40_blk3, hybD40_blk4, hybD40_blk5, hybD40_blk6, hybD40_blk7, hybD40_blk8, hybD40_blk9, trivial⟩ rfl rfl h0
