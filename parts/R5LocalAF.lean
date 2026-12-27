import parts.R5Mertens

/-!
# R5LocalAF (task t97, package P9)   module `parts.r5p9.R5LocalAF`
Section E1 / `namespace LocalAF` (E2Bound, MertensLimit-free library constants, `abs_vonMangoldtErrorTwo_le` wrappers; 370 lines).
The old files had 3 copies of it (L3Final l.196-565, l.3599-3968, l.4382-4751) and `parts.r5p8.R5Mertens` has a 4th at l.35-404: `diff` shows
the four texts (370 lines each) IDENTICAL.  No name may be defined twice in the tree, and R5Mertens (P8, not owned by this task) already
defines root `LocalAF`, so this module is the re-export of it: it imports R5Mertens and adds nothing.  Every P9 module that needs `LocalAF.*`
imports this module (or R5Buchstab, which imports R5WinFrame <- R5Mertens).
-/

theorem r5localaf_trivial : True := trivial
