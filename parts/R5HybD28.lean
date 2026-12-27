import parts.R5HybFrame

/-!
# R5HybD28 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD28`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D28.lean (frame copy dropped).  10 blocks `hybD28_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD28_main`: statement of the old end theorem (premise h0 kept); windows t = 1212306 .. 1231325.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD28_blk0 : R5Hyb.hybChain 1212306 1117724289963404829477 [1214634] 1117728327894011449966 = true := by decide +kernel

theorem hybD28_blk1 : R5Hyb.hybChain 1214634 1117728327894011449966 [1216945] 1117722484755453604416 = true := by decide +kernel

theorem hybD28_blk2 : R5Hyb.hybChain 1216945 1117722484755453604416 [1218902] 1117717316565476448484 = true := by decide +kernel

theorem hybD28_blk3 : R5Hyb.hybChain 1218902 1117717316565476448484 [1220802] 1117716877883085432551 = true := by decide +kernel

theorem hybD28_blk4 : R5Hyb.hybChain 1220802 1117716877883085432551 [1222415] 1117723847241470590810 = true := by decide +kernel

theorem hybD28_blk5 : R5Hyb.hybChain 1222415 1117723847241470590810 [1224618] 1117709389951948520308 = true := by decide +kernel

theorem hybD28_blk6 : R5Hyb.hybChain 1224618 1117709389951948520308 [1226199] 1117720365271852204546 = true := by decide +kernel

theorem hybD28_blk7 : R5Hyb.hybChain 1226199 1117720365271852204546 [1228065] 1117715786020759869555 = true := by decide +kernel

theorem hybD28_blk8 : R5Hyb.hybChain 1228065 1117715786020759869555 [1229488] 1117715303507125002218 = true := by decide +kernel

theorem hybD28_blk9 : R5Hyb.hybChain 1229488 1117715303507125002218 [1231326] 1117727561217672959613 = true := by decide +kernel

theorem hybD28_main (h0 : (1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1212306 - 1)) :
    (∀ t, 1212306 ≤ t → t ≤ 1231325 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1231325) :=
  R5Hyb.hyb_blocks_end 1212306 1117724289963404829477 1231325 1117727561217672959613
    [([1214634], 1117728327894011449966), ([1216945], 1117722484755453604416), ([1218902], 1117717316565476448484), ([1220802], 1117716877883085432551), ([1222415], 1117723847241470590810), ([1224618], 1117709389951948520308), ([1226199], 1117720365271852204546), ([1228065], 1117715786020759869555), ([1229488], 1117715303507125002218), ([1231326], 1117727561217672959613)]
    ⟨hybD28_blk0, hybD28_blk1, hybD28_blk2, hybD28_blk3, hybD28_blk4, hybD28_blk5, hybD28_blk6, hybD28_blk7, hybD28_blk8, hybD28_blk9, trivial⟩ rfl rfl h0
