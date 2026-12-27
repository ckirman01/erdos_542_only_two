import parts.R5HybFrame

/-!
# R5HybD34 (task t95, package P7 part 2)   module `parts.r5p7d2.R5HybD34`   imports parts.r5p6a.R5HybFrame
Old file parts/hybD/D34.lean (frame copy dropped).  7 blocks `hybD34_blk0 ..`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem `hybD34_main`: statement of the old end theorem (premise h0 kept); windows t = 1325922 .. 1344804.
Measured: see parts/r5p7d2/R5P7d2Status.lean.
-/

theorem hybD34_blk0 : R5Hyb.hybChain 1325922 1117701364406191623196 [1328442] 1117706139762169208200 = true := by decide +kernel

theorem hybD34_blk1 : R5Hyb.hybChain 1328442 1117706139762169208200 [1331394] 1117716127953049455711 = true := by decide +kernel

theorem hybD34_blk2 : R5Hyb.hybChain 1331394 1117716127953049455711 [1334118] 1117724362906547244157 = true := by decide +kernel

theorem hybD34_blk3 : R5Hyb.hybChain 1334118 1117724362906547244157 [1336699] 1117718444306325449729 = true := by decide +kernel

theorem hybD34_blk4 : R5Hyb.hybChain 1336699 1117718444306325449729 [1339206] 1117714206977848219001 = true := by decide +kernel

theorem hybD34_blk5 : R5Hyb.hybChain 1339206 1117714206977848219001 [1342014] 1117720723941084235848 = true := by decide +kernel

theorem hybD34_blk6 : R5Hyb.hybChain 1342014 1117720723941084235848 [1344805] 1117722539664975267990 = true := by decide +kernel

theorem hybD34_main (h0 : (1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1325922 - 1)) :
    (∀ t, 1325922 ≤ t → t ≤ 1344804 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1344804) :=
  R5Hyb.hyb_blocks_end 1325922 1117701364406191623196 1344804 1117722539664975267990
    [([1328442], 1117706139762169208200), ([1331394], 1117716127953049455711), ([1334118], 1117724362906547244157), ([1336699], 1117718444306325449729), ([1339206], 1117714206977848219001), ([1342014], 1117720723941084235848), ([1344805], 1117722539664975267990)]
    ⟨hybD34_blk0, hybD34_blk1, hybD34_blk2, hybD34_blk3, hybD34_blk4, hybD34_blk5, hybD34_blk6, trivial⟩ rfl rfl h0
