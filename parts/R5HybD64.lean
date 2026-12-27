import parts.R5HybFrame

/-!
# R5HybD64 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD64`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D64.lean (frame copy dropped).  8 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD64_main`: statement of the old end theorem (premise h0 kept); windows t = 1886298 .. 1904773.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD64_blk0 : R5Hyb.hybChain 1886298 1117722735358856795131 [1889055] 1117715170420892820982 = true := by decide +kernel

theorem hybD64_blk1 : R5Hyb.hybChain 1889055 1117715170420892820982 [1891146] 1117723552853094906309 = true := by decide +kernel

theorem hybD64_blk2 : R5Hyb.hybChain 1891146 1117723552853094906309 [1893246] 1117708349066401512739 = true := by decide +kernel

theorem hybD64_blk3 : R5Hyb.hybChain 1893246 1117708349066401512739 [1895526] 1117704010173440554754 = true := by decide +kernel

theorem hybD64_blk4 : R5Hyb.hybChain 1895526 1117704010173440554754 [1898090] 1117718041785970778261 = true := by decide +kernel

theorem hybD64_blk5 : R5Hyb.hybChain 1898090 1117718041785970778261 [1900283] 1117719832891514647173 = true := by decide +kernel

theorem hybD64_blk6 : R5Hyb.hybChain 1900283 1117719832891514647173 [1902246] 1117715675886166598833 = true := by decide +kernel

theorem hybD64_blk7 : R5Hyb.hybChain 1902246 1117715675886166598833 [1904774] 1117722063405215905937 = true := by decide +kernel

theorem hybD64_main (h0 : (1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1886298 - 1)) :
    (∀ t, 1886298 ≤ t → t ≤ 1904773 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1904773) :=
  R5Hyb.hyb_blocks_end 1886298 1117722735358856795131 1904773 1117722063405215905937
    [([1889055], 1117715170420892820982), ([1891146], 1117723552853094906309), ([1893246], 1117708349066401512739), ([1895526], 1117704010173440554754), ([1898090], 1117718041785970778261), ([1900283], 1117719832891514647173), ([1902246], 1117715675886166598833), ([1904774], 1117722063405215905937)]
    ⟨hybD64_blk0, hybD64_blk1, hybD64_blk2, hybD64_blk3, hybD64_blk4, hybD64_blk5, hybD64_blk6, hybD64_blk7, trivial⟩ rfl rfl h0
