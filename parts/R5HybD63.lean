import parts.R5HybFrame

/-!
# R5HybD63 (task t96, package P7 part 3)   module `parts.r5p7d3.R5HybD63`   imports parts.r5p6a.R5HybFrame
Old file(s) parts/hybD/D63.lean (frame copy dropped).  10 blocks `hybD<i>_blk<k>`, one `decide +kernel` each (text of the old file with `R5Hyb.hybChain`),
joined by the general lemma `R5Hyb.hyb_blocks_end`.  Root theorem(s) `hybD63_main`: statement of the old end theorem (premise h0 kept); windows t = 1867190 .. 1886297.
Measured: see parts/r5p7d3/R5P7d3Status.lean.
-/

theorem hybD63_blk0 : R5Hyb.hybChain 1867190 1117720481623232214487 [1869162] 1117709783577815168520 = true := by decide +kernel

theorem hybD63_blk1 : R5Hyb.hybChain 1869162 1117709783577815168520 [1870913] 1117703201603944036346 = true := by decide +kernel

theorem hybD63_blk2 : R5Hyb.hybChain 1870913 1117703201603944036346 [1872762] 1117702778810143287622 = true := by decide +kernel

theorem hybD63_blk3 : R5Hyb.hybChain 1872762 1117702778810143287622 [1874673] 1117713085700465112616 = true := by decide +kernel

theorem hybD63_blk4 : R5Hyb.hybChain 1874673 1117713085700465112616 [1876134] 1117708332259635586358 = true := by decide +kernel

theorem hybD63_blk5 : R5Hyb.hybChain 1876134 1117708332259635586358 [1877982] 1117715626284048533887 = true := by decide +kernel

theorem hybD63_blk6 : R5Hyb.hybChain 1877982 1117715626284048533887 [1880158] 1117718591542694757990 = true := by decide +kernel

theorem hybD63_blk7 : R5Hyb.hybChain 1880158 1117718591542694757990 [1882338] 1117723715444885342572 = true := by decide +kernel

theorem hybD63_blk8 : R5Hyb.hybChain 1882338 1117723715444885342572 [1884174] 1117710594010253617220 = true := by decide +kernel

theorem hybD63_blk9 : R5Hyb.hybChain 1884174 1117710594010253617220 [1886298] 1117722735358856795131 = true := by decide +kernel

theorem hybD63_main (h0 : (1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1867190 - 1)) :
    (∀ t, 1867190 ≤ t → t ≤ 1886297 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1886297) :=
  R5Hyb.hyb_blocks_end 1867190 1117720481623232214487 1886297 1117722735358856795131
    [([1869162], 1117709783577815168520), ([1870913], 1117703201603944036346), ([1872762], 1117702778810143287622), ([1874673], 1117713085700465112616), ([1876134], 1117708332259635586358), ([1877982], 1117715626284048533887), ([1880158], 1117718591542694757990), ([1882338], 1117723715444885342572), ([1884174], 1117710594010253617220), ([1886298], 1117722735358856795131)]
    ⟨hybD63_blk0, hybD63_blk1, hybD63_blk2, hybD63_blk3, hybD63_blk4, hybD63_blk5, hybD63_blk6, hybD63_blk7, hybD63_blk8, hybD63_blk9, trivial⟩ rfl rfl h0
