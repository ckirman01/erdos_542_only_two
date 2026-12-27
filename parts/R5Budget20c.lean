import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# R5Budget20c (task t97, package P9/P4): module `parts.r5p9.R5Budget20c`
Text of parts/budget20c/Budget20c.lean (= W2Final l.1752-2624, checked identical apart from the header line), namespace `Budget20c`:
Part I (defs, step lemmas, `fAll`, `fAbel`, ...) and Part II (the conditional join `join_all` with abstract `D`, the numbers, and the
predicates `HMid HAbel HAbel3 HAbel4 HLow HLow3 HTail`).  Imports Mathlib only (it does not need R5Rc).  The old header follows.
-/

/-!
# Budget20c (t49): budget of `w2_close` at t0 = 20 with the PROVED window levels (python /work/build/ledger.py, q.py: exact rationals, not committed)
[line with measured numbers left out]
PROVED levels (f = antitone envelope; D = w2D): [1,1.8) nodes20d (w20_hD_final, R1W20HD.lean t98w20 / R1W20HD0.lean t98w20d0, raised to vFirst=.11836);
[line with measured numbers left out]
(w20low/W20LowHD2.lean), w20low3_hD2 (w20low3/W20Low3HD2.lean), C0 = 91/25 (needs only C0 >= 1.641).
[line with measured numbers left out]
Lean: Part I = Budget20b copy (hD2_compat, fAll_anti...). Part II (`join_all`): from the proved theorems as named hypotheses HMid, HAbel, HAbel3, HAbel4, HLow, HLow3 (statement text, w2D := D)
 and the ASSUMED tail HTail D ft (+ ft antitone, 0 <= ft <= .104 on (21/5,oo), integrable, integral <= Itail) it derives for f = fJ ft: antitone, nonneg, f 1 <= 1,
 hI (right sums <= 6019/10000 + Itail, via the copied w2_rightsum_le_integral and step_integral/areaTot_le), hD, hD0 (t0 = 20, kappa = 3/100), hD2 (C0 = 91/25).
 Numbers: L20_lo, margin_tail (tail <= .067), margin_I64, margin_t46, hstart_num, C0_min, hKk_num.
GAPS: the sieve (HTail incl. its lower window) for r > 21/5 is assumed; hstart/hKU/table facts are not re-derived here; D is abstract (not tied to the frame's w2D by a theorem, only by text).
-/

namespace Budget20c

/-! ### Copied definitions (verbatim from the files named in the header) -/

/-- W20MidHD / R1W20HD0: `nodes = [(b₀,v₀), …]`: `f x = v_i` on `[b_{i-1}, b_i)`, then `C exp(-al (x - b_last))`. -/
noncomputable def w2StepAux : List (ℚ × ℚ) → ℚ → ℚ → ℚ → ℝ → ℝ
  | [], a, C, al, x => (C : ℝ) * Real.exp (-(al : ℝ) * (x - (a : ℝ)))
  | (b, v) :: rest, _, C, al, x => if x < (b : ℝ) then (v : ℝ) else w2StepAux rest b C al x

noncomputable def w2Step (nodes : List (ℚ × ℚ)) (C al : ℚ) : ℝ → ℝ := w2StepAux nodes 1 C al

def farRawD : List (ℕ × ℕ) := [(215, 84648), (216, 83676), (217, 82720), (218, 81778), (219, 80850), (220, 79936), (221, 79034), (222, 78145), (223, 77268), (224, 76401), (225, 75546), (226, 74701), (227, 73866), (228, 73041), (229, 72226), (230, 71419), (231, 70621), (232, 69832), (233, 69052), (234, 68279), (235, 67515), (236, 66758), (237, 66009), (238, 65267), (239, 64532), (240, 63805), (241, 63084), (242, 62370), (243, 61663), (244, 60962), (245, 60268), (246, 59579), (247, 58898), (248, 58222), (249, 57552), (250, 56888), (251, 56229), (252, 55577), (253, 54930), (254, 54288), (255, 53652), (256, 53021), (257, 52396), (258, 51775), (259, 51160), (260, 50550), (261, 49945), (262, 49345), (263, 48749), (264, 48159), (265, 47573), (266, 46991), (267, 46415), (268, 45843), (269, 45275), (270, 44712), (271, 44153), (272, 43599), (273, 43048), (274, 42502), (275, 41961), (276, 41423), (277, 40889), (278, 40360), (279, 39834), (280, 39312), (281, 38795), (282, 38281), (283, 37771), (284, 37264), (285, 36762), (286, 36263), (287, 35767), (288, 35275), (289, 34787), (290, 34303), (291, 33821), (292, 33344), (293, 32869), (294, 32398), (295, 31931), (296, 31466), (297, 31005), (298, 30547), (299, 30093), (300, 29641), (301, 29193), (302, 28747), (303, 28305), (304, 27866), (305, 27430), (306, 26997), (307, 26566), (308, 26139), (309, 25714), (310, 25293), (311, 24874), (312, 24458), (313, 24045), (314, 23634), (315, 23226), (316, 22821), (317, 22419), (318, 22019), (319, 21621), (320, 21227), (321, 20835), (322, 20445), (323, 20058), (324, 19673), (325, 19291), (326, 18912), (327, 18534), (328, 18159), (329, 17787), (330, 17417), (331, 17049), (332, 16683), (333, 16320), (334, 15959), (335, 15600), (336, 15243), (337, 14889), (338, 14537), (339, 14187), (340, 13839), (341, 13493), (342, 13149), (343, 12808), (344, 12468), (345, 12130), (346, 11795), (347, 11461), (348, 11130), (349, 10800), (350, 10473), (351, 10147), (352, 9823), (353, 9501), (354, 9181), (355, 8863), (356, 8547), (357, 8232), (358, 7920), (359, 7609), (360, 7300), (361, 6993)]

def farNodesD : List (ℚ × ℚ) := farRawD.map (fun p => ((p.1 : ℚ) / 200, (p.2 : ℚ) / 100000))

/-- the nodes of `f` on `[1, 1.805)` (t21). -/
def nodes20d : List (ℚ × ℚ) := (41 / 40, 872 / 1000) :: (107 / 100, 86 / 100) :: farNodesD

def midRaw : List (ℕ × ℕ × ℕ × ℕ) := [(428, 11836, 3, 0), (447, 11836, 4, 1), (461, 11836, 4, 1), (471, 11836, 4, 1), (479, 11836, 4, 1), (486, 11836, 4, 1), (491, 11836, 4, 1), (496, 11836, 4, 1), (500, 11836, 4, 1), (503, 11836, 4, 1), (506, 11836, 4, 1), (509, 11836, 4, 1), (511, 11836, 4, 1), (513, 11836, 4, 1), (515, 11836, 4, 1), (517, 11836, 4, 1), (519, 11836, 4, 1), (520, 11836, 4, 1), (521, 11836, 4, 1), (522, 11836, 4, 1), (523, 11836, 4, 1), (524, 11836, 4, 1), (525, 11836, 4, 1), (526, 11836, 4, 1), (527, 11836, 4, 1), (528, 11836, 4, 1), (529, 11836, 4, 2), (530, 11836, 4, 2), (531, 11836, 4, 2), (532, 11836, 4, 2), (533, 11836, 4, 2), (534, 11836, 4, 2), (535, 11836, 4, 2), (536, 11836, 4, 2), (537, 11836, 4, 2), (538, 11836, 4, 2), (539, 11836, 4, 2), (540, 11836, 4, 2), (541, 11836, 4, 2), (542, 11836, 4, 2), (543, 11836, 4, 2), (544, 11836, 4, 2), (545, 11836, 4, 2), (546, 11836, 4, 2), (547, 11836, 4, 2), (548, 11836, 4, 2), (549, 11834, 4, 2), (550, 11833, 4, 2), (551, 11830, 4, 2), (552, 11827, 4, 2), (553, 11823, 4, 2), (554, 11819, 4, 2), (555, 11814, 4, 2), (556, 11809, 4, 2), (557, 11803, 4, 2), (558, 11796, 4, 2), (559, 11789, 4, 2), (560, 11781, 4, 2), (561, 11773, 4, 2), (562, 11764, 4, 2), (563, 11755, 4, 2), (564, 11745, 4, 2), (565, 11735, 4, 2), (566, 11724, 4, 2), (567, 11713, 4, 2), (568, 11701, 4, 2), (569, 11689, 4, 2), (570, 11676, 4, 2), (571, 11662, 4, 2), (572, 11649, 4, 2), (573, 11634, 4, 2), (574, 11620, 4, 2), (575, 11604, 4, 2), (576, 11589, 4, 2), (577, 11573, 4, 2), (578, 11556, 4, 2), (579, 11539, 4, 2), (580, 11522, 4, 2), (581, 11504, 4, 2), (582, 11486, 4, 2), (583, 11467, 4, 2), (584, 11448, 4, 2), (585, 11428, 4, 2), (586, 11408, 4, 2), (587, 11388, 4, 2), (588, 11367, 4, 2), (589, 11346, 4, 2), (590, 11325, 4, 2), (591, 11303, 4, 2), (592, 11281, 4, 2), (593, 11258, 4, 2), (594, 11235, 4, 2), (595, 11212, 4, 2), (596, 11188, 4, 2), (597, 11164, 4, 2), (598, 11140, 4, 2), (599, 11115, 4, 2), (600, 11090, 4, 2)]

/-- `midProj midNodes` of W20MidHD (`midNodes` only adds two theta levels, unused here). -/
def midProj : List (ℚ × ℚ) := midRaw.map (fun n => ((n.1 : ℚ) / 200, (n.2.1 : ℚ) / 100000))

def vFirst : ℚ := 2959 / 25000
def vLast : ℚ := 1109 / 10000

noncomputable def fMid (x : ℝ) : ℝ :=
  if x < 2 then (vFirst : ℝ) else w2StepAux midProj 2 vLast 0 x

/-- t22's step function on `[1, 3]` (`fAll` of W20MidHD, with `R1W.midProj R1W.midNodes = midProj`). -/
noncomputable def fAll (x : ℝ) : ℝ :=
  if x < 9 / 5 then max (w2Step nodes20d 0 0 x) (vFirst : ℝ) else fMid x

noncomputable def w20X (r : ℝ) : ℝ :=
  if r ≤ (3/2 : ℝ) then (0 : ℝ) else
  if r ≤ (8/5 : ℝ) then (0 : ℝ) else
  if r ≤ (17/10 : ℝ) then (259/10000 : ℝ) else
  if r ≤ (9/5 : ℝ) then (773/10000 : ℝ) else
  if r ≤ (37/20 : ℝ) then (497/5000 : ℝ) else
  if r ≤ (19/10 : ℝ) then (611/5000 : ℝ) else
  if r ≤ (39/20 : ℝ) then (359/2500 : ℝ) else
  if r ≤ (2 : ℝ) then (821/5000 : ℝ) else
  if r ≤ (201/100 : ℝ) then (1671/10000 : ℝ) else
  if r ≤ (51/25 : ℝ) then (221/1250 : ℝ) else
  if r ≤ (207/100 : ℝ) then (1667/10000 : ℝ) else
  if r ≤ (21/10 : ℝ) then (1573/10000 : ℝ) else
  if r ≤ (213/100 : ℝ) then (149/1000 : ℝ) else
  if r ≤ (54/25 : ℝ) then (1411/10000 : ℝ) else
  if r ≤ (219/100 : ℝ) then (67/500 : ℝ) else
  if r ≤ (111/50 : ℝ) then (319/2500 : ℝ) else
  if r ≤ (9/4 : ℝ) then (1217/10000 : ℝ) else
  if r ≤ (57/25 : ℝ) then (291/2500 : ℝ) else
  if r ≤ (231/100 : ℝ) then (223/2000 : ℝ) else
  if r ≤ (12/5 : ℝ) then (261/2000 : ℝ) else
  if r ≤ (5/2 : ℝ) then (1229/10000 : ℝ) else
  if r ≤ (13/5 : ℝ) then (1139/10000 : ℝ) else
  if r ≤ (27/10 : ℝ) then (541/5000 : ℝ) else
  if r ≤ (14/5 : ℝ) then (1049/10000 : ℝ) else
  if r ≤ (29/10 : ℝ) then (519/5000 : ℝ) else
  if r ≤ (3 : ℝ) then (261/2500 : ℝ) else
  if r ≤ (76/25 : ℝ) then (221/2500 : ℝ) else
  if r ≤ (77/25 : ℝ) then (897/10000 : ℝ) else
  if r ≤ (78/25 : ℝ) then (913/10000 : ℝ) else
  if r ≤ (79/25 : ℝ) then (929/10000 : ℝ) else
  if r ≤ (16/5 : ℝ) then (237/2500 : ℝ) else
  if r ≤ (81/25 : ℝ) then (967/10000 : ℝ) else
  if r ≤ (82/25 : ℝ) then (987/10000 : ℝ) else
  if r ≤ (83/25 : ℝ) then (1009/10000 : ℝ) else
  if r ≤ (84/25 : ℝ) then (1031/10000 : ℝ) else
  if r ≤ (17/5 : ℝ) then (527/5000 : ℝ) else
  if r ≤ (86/25 : ℝ) then (539/5000 : ℝ) else
  if r ≤ (87/25 : ℝ) then (1103/10000 : ℝ) else
  if r ≤ (88/25 : ℝ) then (1129/10000 : ℝ) else
  if r ≤ (89/25 : ℝ) then (289/2500 : ℝ) else
  if r ≤ (18/5 : ℝ) then (591/5000 : ℝ) else
  if r ≤ (91/25 : ℝ) then (1209/10000 : ℝ) else
  if r ≤ (92/25 : ℝ) then (1237/10000 : ℝ) else
  if r ≤ (93/25 : ℝ) then (253/2000 : ℝ) else
  if r ≤ (94/25 : ℝ) then (647/5000 : ℝ) else
  if r ≤ (19/5 : ℝ) then (1323/10000 : ℝ) else
  if r ≤ (96/25 : ℝ) then (169/1250 : ℝ) else
  if r ≤ (97/25 : ℝ) then (691/5000 : ℝ) else
  if r ≤ (98/25 : ℝ) then (1411/10000 : ℝ) else
  if r ≤ (99/25 : ℝ) then (1441/10000 : ℝ) else
  if r ≤ (4 : ℝ) then (92/625 : ℝ) else
  if r ≤ (101/25 : ℝ) then (751/5000 : ℝ) else
  if r ≤ (102/25 : ℝ) then (383/2500 : ℝ) else
  if r ≤ (103/25 : ℝ) then (1563/10000 : ℝ) else
  if r ≤ (104/25 : ℝ) then (797/5000 : ℝ) else
  if r ≤ (21/5 : ℝ) then (13/80 : ℝ) else
  1

noncomputable def w3S (r : ℝ) : ℝ :=
  if r ≤ (16/5 : ℝ) then (1 : ℝ) else
  if r ≤ (81/25 : ℝ) then (477/5000 : ℝ) else
  if r ≤ (82/25 : ℝ) then (241/2500 : ℝ) else
  if r ≤ (83/25 : ℝ) then (39/400 : ℝ) else
  if r ≤ (84/25 : ℝ) then (197/2000 : ℝ) else
  if r ≤ (85/25 : ℝ) then (99/1000 : ℝ) else
  if r ≤ (86/25 : ℝ) then (997/10000 : ℝ) else
  if r ≤ (87/25 : ℝ) then (503/5000 : ℝ) else
  if r ≤ (88/25 : ℝ) then (253/2500 : ℝ) else
  if r ≤ (89/25 : ℝ) then (127/1250 : ℝ) else
  if r ≤ (90/25 : ℝ) then (1021/10000 : ℝ) else
  if r ≤ (91/25 : ℝ) then (1029/10000 : ℝ) else
  if r ≤ (92/25 : ℝ) then (1031/10000 : ℝ) else
  if r ≤ (93/25 : ℝ) then (207/2000 : ℝ) else
  if r ≤ (94/25 : ℝ) then (13/125 : ℝ) else
  if r ≤ (95/25 : ℝ) then (523/5000 : ℝ) else
  if r ≤ (96/25 : ℝ) then (131/1250 : ℝ) else
  if r ≤ (97/25 : ℝ) then (1051/10000 : ℝ) else
  if r ≤ (98/25 : ℝ) then (1057/10000 : ℝ) else
  if r ≤ (99/25 : ℝ) then (1061/10000 : ℝ) else
  if r ≤ (100/25 : ℝ) then (133/1250 : ℝ) else
  if r ≤ (101/25 : ℝ) then (267/2500 : ℝ) else
  if r ≤ (102/25 : ℝ) then (1073/10000 : ℝ) else
  if r ≤ (103/25 : ℝ) then (1077/10000 : ℝ) else
  if r ≤ (104/25 : ℝ) then (27/250 : ℝ) else
  if r ≤ (105/25 : ℝ) then (217/2000 : ℝ) else
  1

noncomputable def w20low3X (r : ℝ) : ℝ := if r ≤ (16/5 : ℝ) then w20X r else min (w20X r) (w3S r)

/-! ### The step lemmas -/

/-- values nonincreasing from `p`, tail `C ≤` last value. -/
def chainOK : List (ℚ × ℚ) → ℚ → ℚ → Bool
  | [], p, C => decide (C ≤ p)
  | (_, v) :: rest, p, C => decide (v ≤ p) && chainOK rest v C

theorem step_anti : ∀ (nodes : List (ℚ × ℚ)) (a p C : ℚ), chainOK nodes p C = true →
    ∀ x y : ℝ, x ≤ y → w2StepAux nodes a C 0 y ≤ w2StepAux nodes a C 0 x ∧ w2StepAux nodes a C 0 x ≤ p
  | [], a, p, C, h, x, y, _ => by
      simp only [chainOK, decide_eq_true_eq] at h
      simp only [w2StepAux, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact ⟨le_rfl, by exact_mod_cast h⟩
  | (b, v) :: rest, a, p, C, h, x, y, hxy => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hv, hrest⟩ := h
      have hvp : (v : ℝ) ≤ p := by exact_mod_cast hv
      have ih := step_anti rest b v C hrest
      simp only [w2StepAux]
      by_cases hx : x < (b : ℝ)
      · rw [if_pos hx]
        by_cases hy : y < (b : ℝ)
        · rw [if_pos hy]; exact ⟨le_rfl, hvp⟩
        · rw [if_neg hy]; exact ⟨(ih y y le_rfl).2, hvp⟩
      · rw [if_neg hx, if_neg (by intro h; linarith)]
        obtain ⟨h1, h2⟩ := ih x y hxy
        exact ⟨h1, h2.trans hvp⟩

theorem step_low : ∀ (nodes : List (ℚ × ℚ)) (a m C : ℚ),
    (∀ n ∈ nodes, m ≤ n.2) → m ≤ C → ∀ x : ℝ, (m : ℝ) ≤ w2StepAux nodes a C 0 x
  | [], a, m, C, _, hC, x => by
      simp only [w2StepAux, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact_mod_cast hC
  | (b, v) :: rest, a, m, C, h, hC, x => by
      simp only [w2StepAux]
      by_cases hx : x < (b : ℝ)
      · rw [if_pos hx]; exact_mod_cast h (b, v) (by simp)
      · rw [if_neg hx]
        exact step_low rest b m C (fun n hn => h n (List.mem_cons_of_mem _ hn)) hC x

theorem step_high : ∀ (nodes : List (ℚ × ℚ)) (a m C : ℚ),
    (∀ n ∈ nodes, n.2 ≤ m) → C ≤ m → ∀ x : ℝ, w2StepAux nodes a C 0 x ≤ (m : ℝ)
  | [], a, m, C, _, hC, x => by
      simp only [w2StepAux, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact_mod_cast hC
  | (b, v) :: rest, a, m, C, h, hC, x => by
      simp only [w2StepAux]
      by_cases hx : x < (b : ℝ)
      · rw [if_pos hx]; exact_mod_cast h (b, v) (by simp)
      · rw [if_neg hx]
        exact step_high rest b m C (fun n hn => h n (List.mem_cons_of_mem _ hn)) hC x

theorem chk_nodes20d : chainOK nodes20d 1 0 = true := by decide +kernel
theorem chk_mid : chainOK midProj vFirst vLast = true := by decide +kernel
theorem low_nodes20d : ∀ n ∈ nodes20d, (0 : ℚ) ≤ n.2 := by decide +kernel
theorem low_mid : ∀ n ∈ midProj, vLast ≤ n.2 := by decide +kernel

/-- `fAll` is antitone (t22 left this to python). -/
theorem fAll_anti : Antitone fAll := by
  have hmid : ∀ x y : ℝ, x ≤ y → fMid y ≤ fMid x ∧ fMid x ≤ (vFirst : ℝ) := by
    intro x y hxy
    have key := step_anti midProj 2 vFirst vLast chk_mid
    unfold fMid
    by_cases hx : x < 2
    · rw [if_pos hx]
      by_cases hy : y < 2
      · rw [if_pos hy]; exact ⟨le_rfl, le_rfl⟩
      · rw [if_neg hy]; exact ⟨(key y y le_rfl).2, le_rfl⟩
    · rw [if_neg hx, if_neg (by intro h; linarith)]
      exact key x y hxy
  have hst := step_anti nodes20d 1 1 0 (by decide +kernel)
  intro x y hxy
  unfold fAll
  by_cases hx : x < 9 / 5
  · rw [if_pos hx]
    by_cases hy : y < 9 / 5
    · rw [if_pos hy]
      exact max_le_max (hst x y hxy).1 le_rfl
    · rw [if_neg hy]
      exact (hmid y y le_rfl).2.trans (le_max_right _ _)
  · rw [if_neg hx, if_neg (by intro h; linarith)]
    exact (hmid x y hxy).1

theorem fAll_ge_vLast (x : ℝ) : (vLast : ℝ) ≤ fAll x := by
  unfold fAll
  have hvf : (vLast : ℝ) ≤ vFirst := by norm_num [vLast, vFirst]
  by_cases hx : x < 9 / 5
  · rw [if_pos hx]; exact hvf.trans (le_max_right _ _)
  · rw [if_neg hx]; unfold fMid
    by_cases h2 : x < 2
    · rw [if_pos h2]; exact hvf
    · rw [if_neg h2]; exact step_low midProj 2 vLast vLast low_mid le_rfl x

theorem fAll_nonneg (x : ℝ) : 0 ≤ fAll x :=
  le_trans (by norm_num [vLast]) (fAll_ge_vLast x)

theorem fAll_one_le : fAll 1 ≤ 1 := by
  unfold fAll
  rw [if_pos (by norm_num)]
  refine max_le ?_ (by norm_num [vFirst])
  have := step_high nodes20d 1 1 0 (by decide +kernel) (by norm_num) 1
  simpa [w2Step] using this

/-! ### `w20X` is at most `.1768` up to `21/5` -/

theorem ite_le_of {p : Prop} [Decidable p] {a b m : ℝ} (h1 : p → a ≤ m) (h2 : ¬p → b ≤ m) :
    (if p then a else b) ≤ m := by
  by_cases h : p
  · rw [if_pos h]; exact h1 h
  · rw [if_neg h]; exact h2 h

theorem w20X_le (r : ℝ) (hr : r ≤ 21 / 5) : w20X r ≤ 1768 / 10000 := by
  unfold w20X
  repeat' refine ite_le_of (fun _ => ?_) (fun _ => ?_)
  all_goals first | (exfalso; linarith) | norm_num

/-- on `(3, 21/5]` the maximum of `w20X` is `13/80 = .1625` (last cell). -/
theorem w20X_le3 (r : ℝ) (hr3 : 3 < r) (hr : r ≤ 21 / 5) : w20X r ≤ 13 / 80 := by
  unfold w20X
  repeat' refine ite_le_of (fun _ => ?_) (fun _ => ?_)
  all_goals first | (exfalso; linarith) | norm_num

theorem w20low3X_le (r : ℝ) (hr : r ≤ 21 / 5) : w20low3X r ≤ 1768 / 10000 := by
  unfold w20low3X
  split_ifs
  · exact w20X_le r hr
  · exact (min_le_left _ _).trans (w20X_le r hr)

theorem w20low3X_le3 (r : ℝ) (hr3 : 3 < r) (hr : r ≤ 21 / 5) : w20low3X r ≤ 13 / 80 := by
  unfold w20low3X
  split_ifs
  · exact w20X_le3 r hr3 hr
  · exact (min_le_left _ _).trans (w20X_le3 r hr3 hr)

/-- the proved `f` on `[1, 4]`: `fAll` on `[1, 3]`, the flat level `G` on `(3, 4.2]`
(`G = 116/1000` t24, `G = 110/1000` t34, and `(4, 4.2]` only if the 4th layer is proved). -/
noncomputable def fFin (G : ℝ) (r : ℝ) : ℝ := if r ≤ 3 then fAll r else G

/-- THE COMPATIBILITY: `hD2` (`-C0 f ≤ D`) is served by `C0 = 91/25` with `w20low3X`, on `[1, 21/5]`,
for any flat level `G ≥ .045` on `(3, 4.2]`. -/
theorem hD2_compat (G : ℝ) (hG : 9 / 200 ≤ G) (r : ℝ) (_ : 1 ≤ r) (hr : r ≤ 21 / 5) :
    w20low3X r ≤ (91 / 25) * fFin G r := by
  have h1 := w20low3X_le r hr
  unfold fFin
  split_ifs with h3r
  · have := fAll_ge_vLast r
    have h3 : (vLast : ℝ) = 1109 / 10000 := by norm_num [vLast]
    nlinarith
  · have h1 := w20low3X_le3 r (not_le.1 h3r) hr
    have h2 : (91 / 25 : ℝ) * (9 / 200) ≤ 91 / 25 * G := by
      apply mul_le_mul_of_nonneg_left hG; norm_num
    linarith

theorem hD2_compat_t24 (r : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ 21 / 5) :
    w20low3X r ≤ (91 / 25) * fFin (116 / 1000) r := hD2_compat _ (by norm_num) r h1 h2

theorem hD2_compat_t34 (r : ℝ) (h1 : 1 ≤ r) (h2 : r ≤ 21 / 5) :
    w20low3X r ≤ (91 / 25) * fFin (110 / 1000) r := hD2_compat _ (by norm_num) r h1 h2

/-- `fFin G` is antitone on `[1, ∞)` for `G ≤ vLast` (t24: `.116` is NOT: it needs the raise of `fAll` on `[2.75, 3]`). -/
theorem fFin_anti (G : ℝ) (hG : G ≤ 1109 / 10000) : AntitoneOn (fFin G) (Set.Ici 1) := by
  intro x _ y _ hxy
  unfold fFin
  by_cases hx : x ≤ 3
  · rw [if_pos hx]
    by_cases hy : y ≤ 3
    · rw [if_pos hy]; exact fAll_anti hxy
    · rw [if_neg hy]
      have := fAll_ge_vLast x
      have h3 : (vLast : ℝ) = 1109 / 10000 := by norm_num [vLast]
      linarith
  · rw [if_neg hx, if_neg (by intro h; linarith)]

theorem fFin_nonneg (G : ℝ) (hG : 0 ≤ G) (r : ℝ) : 0 ≤ fFin G r := by
  unfold fFin; split_ifs
  · exact fAll_nonneg r
  · exact hG

section Join

/-! ## Part II: the conditional join (Mathlib only).
`D` stands for `w2D` of WayTwoClose.lean (an arbitrary function `ℝ → ℝ → ℝ`): every hypothesis below is the statement text of a
theorem proved in another file of parts/, with `w2D` replaced by `D` (so the join holds for any `D` satisfying them). -/

/-- COPIED from t35 `W20AbelHD.lean`: the 628 nodes of the Abel tier on `[2, 3]` (`R1W.midRawA`). -/
def midRawA : List (ℕ × ℕ × ℕ × ℕ) := [(4140, 10776, 3, 0), (4280, 10776, 4, 0), (4483, 10776, 4, 1), (4628, 10776, 4, 1), (4736, 10776, 4, 1), (4820, 10776, 4, 1), (4888, 10776, 4, 1), (4943, 10776, 4, 1), (4989, 10776, 4, 1), (5028, 10776, 4, 1), (5062, 10776, 4, 1), (5091, 10776, 4, 1), (5117, 10776, 4, 1), (5139, 10776, 4, 1), (5159, 10776, 4, 1), (5177, 10776, 4, 1), (5193, 10776, 4, 1), (5208, 10776, 4, 1), (5221, 10776, 4, 1), (5233, 10776, 4, 1), (5244, 10776, 4, 1), (5254, 10776, 4, 1), (5263, 10776, 4, 1), (5272, 10776, 4, 1), (5280, 10776, 4, 1), (5289, 10776, 4, 2), (5297, 10776, 4, 2), (5305, 10776, 4, 2), (5312, 10776, 4, 2), (5319, 10776, 4, 2), (5325, 10776, 4, 2), (5331, 10776, 4, 2), (5337, 10776, 4, 2), (5342, 10776, 4, 2), (5347, 10776, 4, 2), (5352, 10776, 4, 2), (5357, 10776, 4, 2), (5361, 10776, 4, 2), (5365, 10776, 4, 2), (5369, 10776, 4, 2), (5373, 10776, 4, 2), (5377, 10776, 4, 2), (5381, 10776, 4, 2), (5384, 10776, 4, 2), (5387, 10776, 4, 2), (5390, 10776, 4, 2), (5393, 10776, 4, 2), (5396, 10776, 4, 2), (5399, 10776, 4, 2), (5402, 10776, 4, 2), (5405, 10776, 4, 2), (5408, 10776, 4, 2), (5410, 10776, 4, 2), (5412, 10776, 4, 2), (5414, 10776, 4, 2), (5416, 10776, 4, 2), (5418, 10776, 4, 2), (5420, 10776, 4, 2), (5422, 10776, 4, 2), (5424, 10776, 4, 2), (5426, 10776, 4, 2), (5428, 10776, 4, 2), (5430, 10776, 4, 2), (5432, 10776, 4, 2), (5434, 10776, 4, 2), (5436, 10776, 4, 2), (5438, 10776, 4, 2), (5440, 10776, 4, 2), (5441, 10776, 4, 2), (5442, 10776, 4, 2), (5443, 10776, 4, 2), (5444, 10776, 4, 2), (5445, 10776, 4, 2), (5446, 10776, 4, 2), (5447, 10776, 4, 2), (5448, 10776, 4, 2), (5449, 10776, 4, 2), (5450, 10776, 4, 2), (5451, 10776, 4, 2), (5452, 10776, 4, 2), (5453, 10776, 4, 2), (5454, 10776, 4, 2), (5455, 10776, 4, 2), (5456, 10776, 4, 2), (5457, 10776, 4, 2), (5458, 10776, 4, 2), (5459, 10776, 4, 2), (5460, 10776, 4, 2), (5461, 10776, 4, 2), (5462, 10776, 4, 2), (5463, 10776, 4, 2), (5464, 10776, 4, 2), (5465, 10776, 4, 2), (5466, 10776, 4, 2), (5467, 10776, 4, 2), (5468, 10776, 4, 2), (5469, 10776, 4, 2), (5470, 10776, 4, 2), (5471, 10776, 4, 2), (5472, 10776, 4, 2), (5473, 10776, 4, 2), (5474, 10776, 4, 2), (5475, 10776, 4, 2), (5476, 10776, 4, 2), (5477, 10776, 4, 2), (5478, 10776, 4, 2), (5479, 10776, 4, 2), (5480, 10776, 4, 2), (5481, 10776, 4, 2), (5482, 10776, 4, 2), (5483, 10776, 4, 2), (5484, 10776, 4, 2), (5485, 10776, 4, 2), (5486, 10776, 4, 2), (5487, 10776, 4, 2), (5488, 10776, 4, 2), (5489, 10776, 4, 2), (5490, 10776, 4, 2), (5491, 10776, 4, 2), (5492, 10776, 4, 2), (5493, 10776, 4, 2), (5494, 10776, 4, 2), (5495, 10776, 4, 2), (5496, 10776, 4, 2), (5497, 10776, 4, 2), (5498, 10776, 4, 2), (5499, 10776, 4, 2), (5500, 10776, 4, 2), (5501, 10776, 4, 2), (5502, 10776, 4, 2), (5503, 10776, 4, 2), (5504, 10776, 4, 2), (5505, 10776, 4, 2), (5506, 10776, 4, 2), (5507, 10776, 4, 2), (5508, 10776, 4, 2), (5509, 10776, 4, 2), (5510, 10776, 4, 2), (5511, 10776, 4, 2), (5512, 10776, 4, 2), (5513, 10776, 4, 2), (5514, 10776, 4, 2), (5515, 10776, 4, 2), (5516, 10776, 4, 2), (5517, 10776, 4, 2), (5518, 10776, 4, 2), (5519, 10776, 4, 2), (5520, 10776, 4, 2), (5521, 10776, 4, 2), (5522, 10776, 4, 2), (5523, 10776, 4, 2), (5524, 10776, 4, 2), (5525, 10776, 4, 2), (5526, 10776, 4, 2), (5527, 10776, 4, 2), (5528, 10776, 4, 2), (5529, 10776, 4, 2), (5530, 10776, 4, 2), (5531, 10776, 4, 2), (5532, 10776, 4, 2), (5533, 10776, 4, 2), (5534, 10776, 4, 2), (5535, 10775, 4, 2), (5536, 10775, 4, 2), (5537, 10775, 4, 2), (5538, 10775, 4, 2), (5539, 10775, 4, 2), (5540, 10775, 4, 2), (5541, 10775, 4, 2), (5542, 10775, 4, 2), (5543, 10775, 4, 2), (5544, 10775, 4, 2), (5545, 10774, 4, 2), (5546, 10774, 4, 2), (5547, 10774, 4, 2), (5548, 10774, 4, 2), (5549, 10774, 4, 2), (5550, 10774, 4, 2), (5551, 10773, 4, 2), (5552, 10773, 4, 2), (5553, 10773, 4, 2), (5554, 10773, 4, 2), (5555, 10773, 4, 2), (5556, 10773, 4, 2), (5557, 10772, 4, 2), (5558, 10772, 4, 2), (5559, 10772, 4, 2), (5560, 10772, 4, 2), (5561, 10771, 4, 2), (5562, 10771, 4, 2), (5563, 10771, 4, 2), (5564, 10771, 4, 2), (5565, 10770, 4, 2), (5566, 10770, 4, 2), (5567, 10770, 4, 2), (5568, 10770, 4, 2), (5569, 10769, 4, 2), (5570, 10769, 4, 2), (5571, 10769, 4, 2), (5572, 10769, 4, 2), (5573, 10768, 4, 2), (5574, 10768, 4, 2), (5575, 10768, 4, 2), (5576, 10767, 4, 2), (5577, 10767, 4, 2), (5578, 10767, 4, 2), (5579, 10766, 4, 2), (5580, 10766, 4, 2), (5581, 10766, 4, 2), (5582, 10765, 4, 2), (5583, 10765, 4, 2), (5584, 10765, 4, 2), (5585, 10764, 4, 2), (5586, 10764, 4, 2), (5587, 10763, 4, 2), (5588, 10763, 4, 2), (5589, 10763, 4, 2), (5590, 10762, 4, 2), (5591, 10762, 4, 2), (5592, 10761, 4, 2), (5593, 10761, 4, 2), (5594, 10761, 4, 2), (5595, 10760, 4, 2), (5596, 10760, 4, 2), (5597, 10759, 4, 2), (5598, 10759, 4, 2), (5599, 10758, 4, 2), (5600, 10758, 4, 2), (5601, 10758, 4, 2), (5602, 10757, 4, 2), (5603, 10757, 4, 2), (5604, 10756, 4, 2), (5605, 10756, 4, 2), (5606, 10755, 4, 2), (5607, 10755, 4, 2), (5608, 10754, 4, 2), (5609, 10754, 4, 2), (5610, 10753, 4, 2), (5611, 10753, 4, 2), (5612, 10752, 4, 2), (5613, 10752, 4, 2), (5614, 10751, 4, 2), (5615, 10751, 4, 2), (5616, 10750, 4, 2), (5617, 10749, 4, 2), (5618, 10749, 4, 2), (5619, 10748, 4, 2), (5620, 10748, 4, 2), (5621, 10747, 4, 2), (5622, 10747, 4, 2), (5623, 10746, 4, 2), (5624, 10745, 4, 2), (5625, 10745, 4, 2), (5626, 10744, 4, 2), (5627, 10744, 4, 2), (5628, 10743, 4, 2), (5629, 10742, 4, 2), (5630, 10742, 4, 2), (5631, 10741, 4, 2), (5632, 10741, 4, 2), (5633, 10740, 4, 2), (5634, 10739, 4, 2), (5635, 10739, 4, 2), (5636, 10738, 4, 2), (5637, 10737, 4, 2), (5638, 10737, 4, 2), (5639, 10736, 4, 2), (5640, 10735, 4, 2), (5641, 10735, 4, 2), (5642, 10734, 4, 2), (5643, 10733, 4, 2), (5644, 10733, 4, 2), (5645, 10732, 4, 2), (5646, 10731, 4, 2), (5647, 10731, 4, 2), (5648, 10730, 4, 2), (5649, 10729, 4, 2), (5650, 10728, 4, 2), (5651, 10728, 4, 2), (5652, 10727, 4, 2), (5653, 10726, 4, 2), (5654, 10725, 4, 2), (5655, 10725, 4, 2), (5656, 10724, 4, 2), (5657, 10723, 4, 2), (5658, 10722, 4, 2), (5659, 10722, 4, 2), (5660, 10721, 4, 2), (5661, 10720, 4, 2), (5662, 10719, 4, 2), (5663, 10718, 4, 2), (5664, 10718, 4, 2), (5665, 10717, 4, 2), (5666, 10716, 4, 2), (5667, 10715, 4, 2), (5668, 10714, 4, 2), (5669, 10714, 4, 2), (5670, 10713, 4, 2), (5671, 10712, 4, 2), (5672, 10711, 4, 2), (5673, 10710, 4, 2), (5674, 10709, 4, 2), (5675, 10709, 4, 2), (5676, 10708, 4, 2), (5677, 10707, 4, 2), (5678, 10706, 4, 2), (5679, 10705, 4, 2), (5680, 10704, 4, 2), (5681, 10703, 4, 2), (5682, 10702, 4, 2), (5683, 10702, 4, 2), (5684, 10701, 4, 2), (5685, 10700, 4, 2), (5686, 10699, 4, 2), (5687, 10698, 4, 2), (5688, 10697, 4, 2), (5689, 10696, 4, 2), (5690, 10695, 4, 2), (5691, 10694, 4, 2), (5692, 10693, 4, 2), (5693, 10692, 4, 2), (5694, 10691, 4, 2), (5695, 10690, 4, 2), (5696, 10689, 4, 2), (5697, 10688, 4, 2), (5698, 10688, 4, 2), (5699, 10687, 4, 2), (5700, 10686, 4, 2), (5701, 10685, 4, 2), (5702, 10684, 4, 2), (5703, 10683, 4, 2), (5704, 10682, 4, 2), (5705, 10681, 4, 2), (5706, 10680, 4, 2), (5707, 10679, 4, 2), (5708, 10678, 4, 2), (5709, 10676, 4, 2), (5710, 10675, 4, 2), (5711, 10674, 4, 2), (5712, 10673, 4, 2), (5713, 10672, 4, 2), (5714, 10671, 4, 2), (5715, 10670, 4, 2), (5716, 10669, 4, 2), (5717, 10668, 4, 2), (5718, 10667, 4, 2), (5719, 10666, 4, 2), (5720, 10665, 4, 2), (5721, 10664, 4, 2), (5722, 10663, 4, 2), (5723, 10662, 4, 2), (5724, 10661, 4, 2), (5725, 10659, 4, 2), (5726, 10658, 4, 2), (5727, 10657, 4, 2), (5728, 10656, 4, 2), (5729, 10655, 4, 2), (5730, 10654, 4, 2), (5731, 10653, 4, 2), (5732, 10652, 4, 2), (5733, 10650, 4, 2), (5734, 10649, 4, 2), (5735, 10648, 4, 2), (5736, 10647, 4, 2), (5737, 10646, 4, 2), (5738, 10645, 4, 2), (5739, 10643, 4, 2), (5740, 10642, 4, 2), (5741, 10641, 4, 2), (5742, 10640, 4, 2), (5743, 10639, 4, 2), (5744, 10638, 4, 2), (5745, 10636, 4, 2), (5746, 10635, 4, 2), (5747, 10634, 4, 2), (5748, 10633, 4, 2), (5749, 10631, 4, 2), (5750, 10630, 4, 2), (5751, 10629, 4, 2), (5752, 10628, 4, 2), (5753, 10627, 4, 2), (5754, 10625, 4, 2), (5755, 10624, 4, 2), (5756, 10623, 4, 2), (5757, 10622, 4, 2), (5758, 10620, 4, 2), (5759, 10619, 4, 2), (5760, 10618, 4, 2), (5761, 10616, 4, 2), (5762, 10615, 4, 2), (5763, 10614, 4, 2), (5764, 10613, 4, 2), (5765, 10611, 4, 2), (5766, 10610, 4, 2), (5767, 10609, 4, 2), (5768, 10607, 4, 2), (5769, 10606, 4, 2), (5770, 10605, 4, 2), (5771, 10603, 4, 2), (5772, 10602, 4, 2), (5773, 10601, 4, 2), (5774, 10599, 4, 2), (5775, 10598, 4, 2), (5776, 10597, 4, 2), (5777, 10595, 4, 2), (5778, 10594, 4, 2), (5779, 10593, 4, 2), (5780, 10591, 4, 2), (5781, 10590, 4, 2), (5782, 10589, 4, 2), (5783, 10587, 4, 2), (5784, 10586, 4, 2), (5785, 10585, 4, 2), (5786, 10583, 4, 2), (5787, 10582, 4, 2), (5788, 10580, 4, 2), (5789, 10579, 4, 2), (5790, 10578, 4, 2), (5791, 10576, 4, 2), (5792, 10575, 4, 2), (5793, 10573, 4, 2), (5794, 10572, 4, 2), (5795, 10570, 4, 2), (5796, 10569, 4, 2), (5797, 10568, 4, 2), (5798, 10566, 4, 2), (5799, 10565, 4, 2), (5800, 10563, 4, 2), (5801, 10562, 4, 2), (5802, 10560, 4, 2), (5803, 10559, 4, 2), (5804, 10557, 4, 2), (5805, 10556, 4, 2), (5806, 10554, 4, 2), (5807, 10553, 4, 2), (5808, 10551, 4, 2), (5809, 10550, 4, 2), (5810, 10548, 4, 2), (5811, 10547, 4, 2), (5812, 10545, 4, 2), (5813, 10544, 4, 2), (5814, 10542, 4, 2), (5815, 10541, 4, 2), (5816, 10539, 4, 2), (5817, 10538, 4, 2), (5818, 10536, 4, 2), (5819, 10535, 4, 2), (5820, 10533, 4, 2), (5821, 10532, 4, 2), (5822, 10530, 4, 2), (5823, 10529, 4, 2), (5824, 10527, 4, 2), (5825, 10525, 4, 2), (5826, 10524, 4, 2), (5827, 10522, 4, 2), (5828, 10521, 4, 2), (5829, 10519, 4, 2), (5830, 10518, 4, 2), (5831, 10516, 4, 2), (5832, 10514, 4, 2), (5833, 10513, 4, 2), (5834, 10511, 4, 2), (5835, 10510, 4, 2), (5836, 10508, 4, 2), (5837, 10506, 4, 2), (5838, 10505, 4, 2), (5839, 10503, 4, 2), (5840, 10502, 4, 2), (5841, 10500, 4, 2), (5842, 10498, 4, 2), (5843, 10497, 4, 2), (5844, 10495, 4, 2), (5845, 10493, 4, 2), (5846, 10492, 4, 2), (5847, 10490, 4, 2), (5848, 10488, 4, 2), (5849, 10487, 4, 2), (5850, 10485, 4, 2), (5851, 10483, 4, 2), (5852, 10482, 4, 2), (5853, 10480, 4, 2), (5854, 10478, 4, 2), (5855, 10477, 4, 2), (5856, 10475, 4, 2), (5857, 10473, 4, 2), (5858, 10472, 4, 2), (5859, 10470, 4, 2), (5860, 10468, 4, 2), (5861, 10466, 4, 2), (5862, 10465, 4, 2), (5863, 10463, 4, 2), (5864, 10461, 4, 2), (5865, 10459, 4, 2), (5866, 10458, 4, 2), (5867, 10456, 4, 2), (5868, 10454, 4, 2), (5869, 10453, 4, 2), (5870, 10451, 4, 2), (5871, 10449, 4, 2), (5872, 10447, 4, 2), (5873, 10445, 4, 2), (5874, 10444, 4, 2), (5875, 10442, 4, 2), (5876, 10440, 4, 2), (5877, 10438, 4, 2), (5878, 10437, 4, 2), (5879, 10435, 4, 2), (5880, 10433, 4, 2), (5881, 10431, 4, 2), (5882, 10429, 4, 2), (5883, 10428, 4, 2), (5884, 10426, 4, 2), (5885, 10424, 4, 2), (5886, 10422, 4, 2), (5887, 10420, 4, 2), (5888, 10419, 4, 2), (5889, 10417, 4, 2), (5890, 10415, 4, 2), (5891, 10413, 4, 2), (5892, 10411, 4, 2), (5893, 10409, 4, 2), (5894, 10408, 4, 2), (5895, 10406, 4, 2), (5896, 10404, 4, 2), (5897, 10402, 4, 2), (5898, 10400, 4, 2), (5899, 10398, 4, 2), (5900, 10396, 4, 2), (5901, 10394, 4, 2), (5902, 10393, 4, 2), (5903, 10391, 4, 2), (5904, 10389, 4, 2), (5905, 10387, 4, 2), (5906, 10385, 4, 2), (5907, 10383, 4, 2), (5908, 10381, 4, 2), (5909, 10379, 4, 2), (5910, 10377, 4, 2), (5911, 10375, 4, 2), (5912, 10374, 4, 2), (5913, 10372, 4, 2), (5914, 10370, 4, 2), (5915, 10368, 4, 2), (5916, 10366, 4, 2), (5917, 10364, 4, 2), (5918, 10362, 4, 2), (5919, 10360, 4, 2), (5920, 10358, 4, 2), (5921, 10356, 4, 2), (5922, 10354, 4, 2), (5923, 10352, 4, 2), (5924, 10350, 4, 2), (5925, 10348, 4, 2), (5926, 10346, 4, 2), (5927, 10344, 4, 2), (5928, 10342, 4, 2), (5929, 10340, 4, 2), (5930, 10338, 4, 2), (5931, 10336, 4, 2), (5932, 10334, 4, 2), (5933, 10332, 4, 2), (5934, 10330, 4, 2), (5935, 10328, 4, 2), (5936, 10326, 4, 2), (5937, 10324, 4, 2), (5938, 10322, 4, 2), (5939, 10320, 4, 2), (5940, 10318, 4, 2), (5941, 10316, 4, 2), (5942, 10314, 4, 2), (5943, 10312, 4, 2), (5944, 10310, 4, 2), (5945, 10308, 4, 2), (5946, 10306, 4, 2), (5947, 10304, 4, 2), (5948, 10302, 4, 2), (5949, 10300, 4, 2), (5950, 10298, 4, 2), (5951, 10296, 4, 2), (5952, 10294, 4, 2), (5953, 10292, 4, 2), (5954, 10289, 4, 2), (5955, 10287, 4, 2), (5956, 10285, 4, 2), (5957, 10283, 4, 2), (5958, 10281, 4, 2), (5959, 10279, 4, 2), (5960, 10277, 4, 2), (5961, 10275, 4, 2), (5962, 10273, 4, 2), (5963, 10271, 4, 2), (5964, 10268, 4, 2), (5965, 10266, 4, 2), (5966, 10264, 4, 2), (5967, 10262, 4, 2), (5968, 10260, 4, 2), (5969, 10258, 4, 2), (5970, 10256, 4, 2), (5971, 10254, 4, 2), (5972, 10251, 4, 2), (5973, 10249, 4, 2), (5974, 10247, 4, 2), (5975, 10245, 4, 2), (5976, 10243, 4, 2), (5977, 10241, 4, 2), (5978, 10238, 4, 2), (5979, 10236, 4, 2), (5980, 10234, 4, 2), (5981, 10232, 4, 2), (5982, 10230, 4, 2), (5983, 10228, 4, 2), (5984, 10225, 4, 2), (5985, 10223, 4, 2), (5986, 10221, 4, 2), (5987, 10219, 4, 2), (5988, 10217, 4, 2), (5989, 10214, 4, 2), (5990, 10212, 4, 2), (5991, 10210, 4, 2), (5992, 10208, 4, 2), (5993, 10205, 4, 2), (5994, 10203, 4, 2), (5995, 10201, 4, 2), (5996, 10199, 4, 2), (5997, 10197, 4, 2), (5998, 10194, 4, 2), (5999, 10192, 4, 2), (6000, 10190, 4, 2)]

def midAProj : List (ℚ × ℚ) := midRawA.map (fun n => ((n.1 : ℚ) / 2000, (n.2.1 : ℚ) / 100000))
def vLastA : ℚ := 1019 / 10000

/-- `fAbel` of W20AbelHD (`R1W.midProj R1W.midNodesA` is `midAProj`: `midProj` keeps the first two components). -/
noncomputable def fAbel (x : ℝ) : ℝ := w2StepAux midAProj 2 vLastA 0 x

theorem chk_midA : chainOK midAProj (10776 / 100000) vLastA = true := by decide +kernel

theorem fAbel_anti : Antitone fAbel := fun x y hxy => (step_anti midAProj 2 _ vLastA chk_midA x y hxy).1
theorem fAbel_le (x : ℝ) : fAbel x ≤ 10776 / 100000 := by
  have := (step_anti midAProj 2 _ vLastA chk_midA x x le_rfl).2
  unfold fAbel
  have e : (((10776 : ℚ) / 100000 : ℚ) : ℝ) = 10776 / 100000 := by norm_num
  rw [e] at this
  exact this

/-- the join step function on `[1, 21/5]`: `fAll` on `[1,2)`, `max (fAbel) .104` on `[2,3]`, `.104` on `(3, 21/5]`. -/
noncomputable def envB (r : ℝ) : ℝ :=
  if r < 2 then fAll r else if r ≤ 3 then max (fAbel r) (104 / 1000) else 104 / 1000

/-- `f` of `w2_close` for a tail `ft` (the sieve level, assumed). -/
noncomputable def fJ (ft : ℝ → ℝ) (r : ℝ) : ℝ := if r ≤ 21 / 5 then envB r else ft r

theorem fAll_ge_vFirst_of_lt2 (x : ℝ) (hx : x < 2) : (vFirst : ℝ) ≤ fAll x := by
  unfold fAll
  by_cases h : x < 9 / 5
  · rw [if_pos h]; exact le_max_right _ _
  · rw [if_neg h]; unfold fMid; rw [if_pos hx]

theorem fAll_ge_104 (x : ℝ) : (104 / 1000 : ℝ) ≤ fAll x := by
  have := fAll_ge_vLast x
  have h3 : (vLast : ℝ) = 1109 / 10000 := by norm_num [vLast]
  linarith

theorem envB_ge_104 (x : ℝ) : (104 / 1000 : ℝ) ≤ envB x := by
  unfold envB
  split_ifs
  · exact fAll_ge_104 x
  · exact le_max_right _ _
  · exact le_rfl

theorem envB_anti : AntitoneOn envB (Set.Ici 1) := by
  intro x _ y _ hxy
  have hv : (vFirst : ℝ) = 2959 / 25000 := by norm_num [vFirst]
  unfold envB
  by_cases hx2 : x < 2
  · rw [if_pos hx2]
    by_cases hy2 : y < 2
    · rw [if_pos hy2]; exact fAll_anti hxy
    · rw [if_neg hy2]
      have h1 := fAll_ge_vFirst_of_lt2 x hx2
      have h2 := fAbel_le y
      split_ifs
      · exact max_le (by linarith) (by linarith)
      · linarith
  · rw [if_neg hx2, if_neg (by intro h; linarith)]
    by_cases hx3 : x ≤ 3
    · rw [if_pos hx3]
      by_cases hy3 : y ≤ 3
      · rw [if_pos hy3]; exact max_le_max (fAbel_anti hxy) le_rfl
      · rw [if_neg hy3]; exact le_max_right _ _
    · rw [if_neg hx3, if_neg (by intro h; linarith)]

theorem fJ_anti (ft : ℝ → ℝ) (hA : AntitoneOn ft (Set.Ioi (21 / 5))) (hB : ∀ r, 21 / 5 < r → ft r ≤ 104 / 1000) :
    AntitoneOn (fJ ft) (Set.Ici 1) := by
  intro x hx y hy hxy
  unfold fJ
  by_cases hx5 : x ≤ 21 / 5
  · rw [if_pos hx5]
    by_cases hy5 : y ≤ 21 / 5
    · rw [if_pos hy5]; exact envB_anti hx hy hxy
    · rw [if_neg hy5]; exact (hB y (not_le.1 hy5)).trans (envB_ge_104 x)
  · rw [if_neg hx5, if_neg (by intro h; linarith)]
    exact hA (Set.mem_Ioi.2 (not_le.1 hx5)) (Set.mem_Ioi.2 (by linarith [not_le.1 hx5])) hxy

theorem fJ_nonneg (ft : ℝ → ℝ) (h0 : ∀ r, 21 / 5 < r → 0 ≤ ft r) (r : ℝ) : 0 ≤ fJ ft r := by
  unfold fJ
  split_ifs with h
  · exact le_trans (by norm_num) (envB_ge_104 r)
  · exact h0 r (not_le.1 h)

theorem fJ_one_le (ft : ℝ → ℝ) : fJ ft 1 ≤ 1 := by
  unfold fJ envB
  rw [if_pos (by norm_num), if_pos (by norm_num)]
  exact fAll_one_le

/-! ### Step-function areas -/

/-- area of the step function `w2StepAux nodes a C 0` on `[a, L]` (cap `L`, `a ≤ L`). -/
def areaC : List (ℚ × ℚ) → ℚ → ℚ → ℚ → ℚ
  | [], a, L, C => C * (L - a)
  | (b, v) :: rest, a, L, C => if L ≤ b then v * (L - a) else v * (b - a) + areaC rest b L C

def sortedOK : List (ℚ × ℚ) → ℚ → Bool
  | [], _ => true
  | (b, _) :: rest, a => decide (a ≤ b) && sortedOK rest b

theorem step_integral : ∀ (nodes : List (ℚ × ℚ)) (a p C L : ℚ), chainOK nodes p C = true →
    sortedOK nodes a = true → a ≤ L →
    ∫ x in (a : ℝ)..(L : ℝ), w2StepAux nodes a C 0 x ≤ ((areaC nodes a L C : ℚ) : ℝ)
  | [], a, p, C, L, h, hs, haL => by
      have hc : ∀ x : ℝ, w2StepAux [] a C 0 x = (C : ℝ) := fun x => by
        simp only [w2StepAux, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      simp only [hc, intervalIntegral.integral_const, areaC, smul_eq_mul]
      push_cast
      apply le_of_eq; ring
  | (b, v) :: rest, a, p, C, L, h, hs, haL => by
      simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hv, hrest⟩ := h
      simp only [sortedOK, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hab, hsr⟩ := hs
      have hch : chainOK ((b, v) :: rest) v C = true := by
        simp [chainOK, hrest]
      have hanti : Antitone (w2StepAux ((b, v) :: rest) a C 0) :=
        fun x y hxy => (step_anti ((b, v) :: rest) a v C hch x y hxy).1
      have hle : ∀ x, w2StepAux ((b, v) :: rest) a C 0 x ≤ v := fun x =>
        (step_anti ((b, v) :: rest) a v C hch x x le_rfl).2
      have hint : ∀ u w : ℝ, IntervalIntegrable (w2StepAux ((b, v) :: rest) a C 0) MeasureTheory.volume u w :=
        fun u w => hanti.intervalIntegrable
      have haL' : (a : ℝ) ≤ L := by exact_mod_cast haL
      by_cases hLb : L ≤ b
      · have h1 : ∫ x in (a : ℝ)..(L : ℝ), w2StepAux ((b, v) :: rest) a C 0 x ≤ ∫ x in (a : ℝ)..(L : ℝ), (v : ℝ) :=
          intervalIntegral.integral_mono_on haL' (hint _ _) intervalIntegrable_const (fun x _ => hle x)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        simp only [areaC, if_pos hLb]
        push_cast
        nlinarith
      · push_neg at hLb
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        have hbL : (b : ℝ) ≤ L := by exact_mod_cast hLb.le
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b L)]
        have h1 : ∫ x in (a : ℝ)..(b : ℝ), w2StepAux ((b, v) :: rest) a C 0 x ≤ ∫ x in (a : ℝ)..(b : ℝ), (v : ℝ) :=
          intervalIntegral.integral_mono_on hab' (hint _ _) intervalIntegrable_const (fun x _ => hle x)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have h2 : ∫ x in (b : ℝ)..(L : ℝ), w2StepAux ((b, v) :: rest) a C 0 x =
            ∫ x in (b : ℝ)..(L : ℝ), w2StepAux rest b C 0 x := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hbL] at hx
          simp only [w2StepAux]
          rw [if_neg (not_lt.2 hx.1)]
        rw [h2]
        have h3 := step_integral rest b v C L hrest hsr hLb.le
        simp only [areaC, if_neg (not_le.2 hLb)]
        push_cast
        linarith

theorem step_max (m : ℚ) : ∀ (nodes : List (ℚ × ℚ)) (a C : ℚ) (x : ℝ),
    max (w2StepAux nodes a C 0 x) (m : ℝ) =
      w2StepAux (nodes.map (fun p => (p.1, max p.2 m))) a (max C m) 0 x
  | [], a, C, x => by
      simp only [w2StepAux, List.map_nil, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      push_cast; rfl
  | (b, v) :: rest, a, C, x => by
      simp only [List.map_cons, w2StepAux]
      by_cases hx : x < (b : ℝ)
      · rw [if_pos hx, if_pos hx]; push_cast; rfl
      · rw [if_neg hx, if_neg hx]; exact step_max m rest b C x

theorem step_after : ∀ (nodes : List (ℚ × ℚ)) (a C : ℚ) (x : ℝ), (∀ n ∈ nodes, (n.1 : ℝ) ≤ x) →
    w2StepAux nodes a C 0 x = (C : ℝ)
  | [], a, C, x, _ => by
      simp only [w2StepAux, Rat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
  | (b, v) :: rest, a, C, x, h => by
      simp only [w2StepAux]
      rw [if_neg (not_lt.2 (h (b, v) (by simp)))]
      exact step_after rest b C x (fun n hn => h n (List.mem_cons_of_mem _ hn))

def nodes20m : List (ℚ × ℚ) := nodes20d.map (fun p => (p.1, max p.2 vFirst))
def midAM : List (ℚ × ℚ) := midAProj.map (fun p => (p.1, max p.2 (104 / 1000)))

theorem chk_n20m : chainOK nodes20m 1 vFirst = true := by decide +kernel
theorem srt_n20m : sortedOK nodes20m 1 = true := by decide +kernel
theorem low_n20m : ∀ n ∈ nodes20m, vFirst ≤ n.2 := by decide +kernel
theorem chk_midAM : chainOK midAM 1 (104 / 1000) = true := by decide +kernel
theorem srt_midAM : sortedOK midAM 2 = true := by decide +kernel
theorem le3_midAProj : ∀ n ∈ midAProj, n.1 ≤ 3 := by decide +kernel

theorem fAll_le_step (x : ℝ) (hx : x ≤ 9 / 5) : fAll x ≤ w2StepAux nodes20m 1 vFirst 0 x := by
  by_cases h : x < 9 / 5
  · have e := step_max vFirst nodes20d 1 0 x
    have e0 : (max (0 : ℚ) vFirst) = vFirst := by norm_num [vFirst]
    rw [e0] at e
    unfold fAll
    rw [if_pos h]
    simp only [w2Step]
    rw [e]; rfl
  · have hx' : x = 9 / 5 := le_antisymm hx (not_lt.1 h)
    have hf : fAll x = vFirst := by
      unfold fAll; rw [if_neg h]; unfold fMid; rw [if_pos (by rw [hx']; norm_num)]
    rw [hf]
    exact step_low nodes20m 1 vFirst vFirst low_n20m le_rfl x

theorem fAll_9_5 : fAll (9 / 5) = vFirst := by
  unfold fAll; rw [if_neg (by norm_num)]; unfold fMid; rw [if_pos (by norm_num)]

theorem envB_int_aux (u w : ℝ) (hu : 1 ≤ u) (hw : 1 ≤ w) :
    IntervalIntegrable envB MeasureTheory.volume u w :=
  AntitoneOn.intervalIntegrable (envB_anti.mono (fun x hx => le_trans (le_min hu hw) hx.1))

theorem fAll_int_aux (u w : ℝ) : IntervalIntegrable fAll MeasureTheory.volume u w :=
  fAll_anti.intervalIntegrable

theorem step_ia (nodes : List (ℚ × ℚ)) (a p C : ℚ) (h : chainOK nodes p C = true) (u w : ℝ) :
    IntervalIntegrable (w2StepAux nodes a C 0) MeasureTheory.volume u w :=
  have hanti : Antitone (w2StepAux nodes a C 0) := fun x y hxy => (step_anti nodes a p C h x y hxy).1
  hanti.intervalIntegrable

def areaTot : ℚ :=
  areaC nodes20m 1 (9 / 5) vFirst + vFirst * (1 / 5) + areaC midAM 2 3 (104 / 1000) + 104 / 1000 * (6 / 5)

theorem areaTot_le : areaTot ≤ 6019 / 10000 := by unfold areaTot; decide +kernel

theorem envB_int : ∫ x in (1 : ℝ)..(21 / 5), envB x ≤ ((areaTot : ℚ) : ℝ) := by
  have hv : (vFirst : ℝ) = 2959 / 25000 := by norm_num [vFirst]
  -- piece 1: [1, 9/5]
  have p1 : ∫ x in (1 : ℝ)..(9 / 5), envB x ≤ ((areaC nodes20m 1 (9 / 5) vFirst : ℚ) : ℝ) := by
    have hs := step_integral nodes20m 1 1 vFirst (9 / 5) chk_n20m srt_n20m (by norm_num)
    have e1 : ((1 : ℚ) : ℝ) = 1 := by norm_num
    have e2 : ((9 / 5 : ℚ) : ℝ) = 9 / 5 := by norm_num
    rw [e1, e2] at hs
    refine le_trans ?_ hs
    refine intervalIntegral.integral_mono_on (by norm_num) (envB_int_aux _ _ le_rfl (by norm_num))
      (step_ia nodes20m 1 1 vFirst chk_n20m _ _) ?_
    intro x hx
    have h2 : envB x = fAll x := by
      unfold envB; rw [if_pos (by linarith [hx.2])]
    rw [h2]; exact fAll_le_step x hx.2
  -- piece 2: [9/5, 2]
  have p2 : ∫ x in (9 / 5 : ℝ)..2, envB x ≤ (vFirst : ℝ) * (1 / 5) := by
    have h1 : ∫ x in (9 / 5 : ℝ)..2, envB x ≤ ∫ x in (9 / 5 : ℝ)..2, (vFirst : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (envB_int_aux _ _ (by norm_num) (by norm_num))
        intervalIntegrable_const ?_
      intro x hx
      by_cases h2 : x < 2
      · have : envB x = fAll x := by unfold envB; rw [if_pos h2]
        rw [this]
        have := fAll_anti hx.1
        rw [fAll_9_5] at this
        exact this
      · have hx2 : x = 2 := le_antisymm hx.2 (not_lt.1 h2)
        unfold envB
        rw [if_neg h2, if_pos (by rw [hx2]; norm_num)]
        have := fAbel_le x
        refine max_le (by rw [hv]; linarith) (by rw [hv]; norm_num)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  -- piece 3: [2, 3]
  have p3 : ∫ x in (2 : ℝ)..3, envB x ≤ ((areaC midAM 2 3 (104 / 1000) : ℚ) : ℝ) := by
    have hs := step_integral midAM 2 1 (104 / 1000) 3 chk_midAM srt_midAM (by norm_num)
    have e1 : ((2 : ℚ) : ℝ) = 2 := by norm_num
    have e2 : ((3 : ℚ) : ℝ) = 3 := by norm_num
    rw [e1, e2] at hs
    refine le_trans ?_ hs
    refine intervalIntegral.integral_mono_on (by norm_num) (envB_int_aux _ _ (by norm_num) (by norm_num))
      (step_ia midAM 2 1 (104 / 1000) chk_midAM _ _) ?_
    intro x hx
    have h2 : envB x = max (fAbel x) (104 / 1000) := by
      unfold envB; rw [if_neg (by linarith [hx.1]), if_pos hx.2]
    rw [h2]
    have e := step_max (104 / 1000) midAProj 2 vLastA x
    have e0 : (max vLastA (104 / 1000) : ℚ) = 104 / 1000 := by norm_num [vLastA]
    have e2 : ((104 / 1000 : ℚ) : ℝ) = 104 / 1000 := by norm_num
    rw [e0, e2] at e
    unfold fAbel
    exact le_of_eq e
  -- piece 4: [3, 21/5]
  have p4 : ∫ x in (3 : ℝ)..(21 / 5), envB x ≤ (104 / 1000 : ℝ) * (6 / 5) := by
    have h1 : ∫ x in (3 : ℝ)..(21 / 5), envB x ≤ ∫ x in (3 : ℝ)..(21 / 5), (104 / 1000 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (envB_int_aux _ _ (by norm_num) (by norm_num))
        intervalIntegrable_const ?_
      intro x hx
      unfold envB
      rw [if_neg (by linarith [hx.1])]
      by_cases h3 : x ≤ 3
      · rw [if_pos h3]
        have hx3 : x = 3 := le_antisymm h3 hx.1
        have : fAbel x = 1019 / 10000 := by
          have := step_after midAProj 2 vLastA x (fun n hn => by
            have := le3_midAProj n hn
            have : (n.1 : ℝ) ≤ 3 := by exact_mod_cast this
            linarith)
          rw [hx3] at this ⊢
          simpa [fAbel, vLastA] using this
        rw [this]; norm_num
      · rw [if_neg h3]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num
  have i1 := envB_int_aux 1 (9 / 5) (by norm_num) (by norm_num)
  have i2 := envB_int_aux (9 / 5) 2 (by norm_num) (by norm_num)
  have i3 := envB_int_aux 2 3 (by norm_num) (by norm_num)
  have i4 := envB_int_aux 3 (21 / 5) (by norm_num) (by norm_num)
  have i12 := envB_int_aux 1 2 (by norm_num) (by norm_num)
  have i13 := envB_int_aux 1 3 (by norm_num) (by norm_num)
  have h12 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have h13 := intervalIntegral.integral_add_adjacent_intervals i12 i3
  have h14 := intervalIntegral.integral_add_adjacent_intervals i13 i4
  unfold areaTot
  push_cast
  linarith

/-- COPIED from WayTwoClose.lean (t29), `w2_rightsum_le_integral`: (I) with `I = ∫_{(1,∞)} f`. -/
theorem w2_rightsum_le_integral (f : ℝ → ℝ) (hf : AntitoneOn f (Set.Ici 1))
    (hf0 : ∀ x, 1 ≤ x → 0 ≤ f x) (hint : MeasureTheory.IntegrableOn f (Set.Ici 1)) :
    ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1)) ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
  intro N r hr hr0
  have hr1 : ∀ j, 1 ≤ r j := fun j => hr0 ▸ hr (Nat.zero_le j)
  have hII : ∀ j, IntervalIntegrable f MeasureTheory.volume (r j) (r (j + 1)) := by
    intro j
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hr (Nat.le_succ j))]
    refine hint.mono_set ?_
    intro x hx
    exact Set.mem_Ici.mpr (le_trans (hr1 j) hx.1.le)
  have hterm : ∀ j ∈ Finset.range N,
      (r (j + 1) - r j) * f (r (j + 1)) ≤ ∫ x in (r j)..(r (j + 1)), f x := by
    intro j _
    have h1 : ∫ _ in (r j)..(r (j + 1)), f (r (j + 1)) = (r (j + 1) - r j) * f (r (j + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← h1]
    apply intervalIntegral.integral_mono_on (hr (Nat.le_succ j)) intervalIntegrable_const (hII j)
    intro x hx
    exact hf (Set.mem_Ici.mpr (le_trans (hr1 j) hx.1)) (Set.mem_Ici.mpr (hr1 (j + 1))) hx.2
  calc ∑ j ∈ Finset.range N, (r (j + 1) - r j) * f (r (j + 1))
      ≤ ∑ j ∈ Finset.range N, ∫ x in (r j)..(r (j + 1)), f x := Finset.sum_le_sum hterm
    _ = ∫ x in (r 0)..(r N), f x :=
        intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hII k)
    _ = ∫ x in Set.Ioc 1 (r N), f x := by
        rw [intervalIntegral.integral_of_le (hr (Nat.zero_le N)), hr0]
    _ ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
        apply MeasureTheory.setIntegral_mono_set (hint.mono_set Set.Ioi_subset_Ici_self)
        · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall (fun x hx => hf0 x (le_of_lt hx)))
        · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)

/-- THE `hI` OF THE JOIN: right-endpoint sums of `fJ ft` are at most `6019/10000 + Itail`, where `Itail` bounds
the integral of the (assumed, integrable, antitone, `≤ .104`) tail `ft` over `(21/5, ∞)`. -/
theorem join_hI (ft : ℝ → ℝ) (hA : AntitoneOn ft (Set.Ioi (21 / 5))) (h0 : ∀ r, 21 / 5 < r → 0 ≤ ft r)
    (hB : ∀ r, 21 / 5 < r → ft r ≤ 104 / 1000)
    (hint : MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5))) (Itail : ℝ)
    (hI : ∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ Itail) :
    ∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * fJ ft (r (j + 1)) ≤ 6019 / 10000 + Itail := by
  have hAn := fJ_anti ft hA hB
  have h2 : MeasureTheory.IntegrableOn (fJ ft) (Set.Ioi (21 / 5)) := by
    refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioi
    unfold fJ
    rw [if_neg (not_le.2 hx)]
  have h1 : MeasureTheory.IntegrableOn (fJ ft) (Set.Icc 1 (21 / 5)) :=
    (hAn.mono Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have hint' : MeasureTheory.IntegrableOn (fJ ft) (Set.Ici 1) := by
    refine (h1.union h2).mono_set ?_
    intro x hx
    by_cases h : x ≤ 21 / 5
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (not_le.1 h)
  intro N r hr hr0
  refine (w2_rightsum_le_integral (fJ ft) hAn (fun x _ => fJ_nonneg ft h0 x) hint' N r hr hr0).trans ?_
  have h1' : MeasureTheory.IntegrableOn (fJ ft) (Set.Ioc 1 (21 / 5)) := h1.mono_set Set.Ioc_subset_Icc_self
  have hsplit : ∫ x in Set.Ioi (1 : ℝ), fJ ft x =
      (∫ x in Set.Ioc (1 : ℝ) (21 / 5), fJ ft x) + ∫ x in Set.Ioi (21 / 5 : ℝ), fJ ft x := by
    have := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl (21 / 5 : ℝ)))
      measurableSet_Ioi h1' h2
    rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num)] at this
    exact this
  have hb : ∫ x in Set.Ioc (1 : ℝ) (21 / 5), fJ ft x ≤ 6019 / 10000 := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have e : ∫ x in (1 : ℝ)..(21 / 5), fJ ft x = ∫ x in (1 : ℝ)..(21 / 5), envB x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [fJ]
      rw [if_pos hx.2]
    rw [e]
    refine envB_int.trans ?_
    have := (Rat.cast_le (K := ℝ)).2 areaTot_le
    push_cast at this
    exact this
  have ht : ∫ x in Set.Ioi (21 / 5 : ℝ), fJ ft x = ∫ x in Set.Ioi (21 / 5 : ℝ), ft x := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [fJ]
    rw [if_neg (not_le.2 hx)]
  rw [hsplit, ht]
  linarith

/-! ### The named hypotheses (statement text of the proved theorems, `w2D` replaced by `D`) -/

/-- `w20_mid_hD_d0` (parts/w20mid/W20MidHD.lean, t22): `[1,3]`, level `fAll`; the `[1,1.8)` part is `w20_hD_final` of
parts/t98w20/R1W20HD.lean and parts/t98w20d0/R1W20HD0.lean. -/
def HMid (D : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → r ≤ 3 → D (r * t) t ≤ fAll r) ∧
  (∀ r : ℝ, 1 ≤ r → r ≤ 3 → D (r * 20) 20 ≤ fAll r - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20abel_hD`, `w20abel_hD0` (parts/abeltheta/W20AbelHD.lean, t35): `[2,3]`, level `fAbel`. -/
def HAbel (D : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 2 ≤ r → r ≤ 3 → D (r * t) t ≤ fAbel r) ∧
  (∀ r : ℝ, 2 ≤ r → r ≤ 3 → D (r * 20) 20 ≤ fAbel r - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `abel3all_hD`, `abel3all_hD0` (parts/abel3all/W20Abel3AllG.lean, t41/t45): `[3,4]`, level `1019/10000`. -/
def HAbel3 (D : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 3 ≤ r → r ≤ 4 → D (r * t) t ≤ 1019 / 10000) ∧
  (∀ r : ℝ, 3 ≤ r → r ≤ 4 → D (r * 20) 20 ≤ 1019 / 10000 - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20l4_hD`, `w20l4_hD0` (parts/abel4/W20Abel4HD.lean, t43): `[4, 21/5]`, level `104/1000`. -/
def HAbel4 (D : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 → D (r * t) t ≤ 104 / 1000) ∧
  (∀ r : ℝ, 4 ≤ r → r ≤ 21 / 5 → D (r * 20) 20 ≤ 104 / 1000 - 3 / 100 * Real.exp (-(20 * (r - 1))))

/-- `w20low_hD2` (parts/w20low/W20LowHD2.lean, t25/t28): the lower window on `[1, 21/5]`. -/
def HLow (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ t r : ℝ, 20 ≤ t → 1 ≤ r → r ≤ 21 / 5 → -w20X r ≤ D (r * t + Real.log 4) t

/-- `w20low3_hD2` (parts/w20low3/W20Low3HD2.lean, t28): the lower window on `[3, 21/5]`, sharper level. -/
def HLow3 (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ t r : ℝ, 20 ≤ t → 3 ≤ r → r ≤ 21 / 5 → -w20low3X r ≤ D (r * t + Real.log 4) t

/-- ASSUMED, NOT PROVED: the sieve for `r > 21/5` (and its lower window), at the level `ft`. -/
def HTail (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 20 < t → ∀ r : ℝ, 21 / 5 < r → D (r * t) t ≤ ft r) ∧
  (∀ r : ℝ, 21 / 5 < r → D (r * 20) 20 ≤ ft r - 3 / 100 * Real.exp (-(20 * (r - 1)))) ∧
  (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 21 / 5 < r → -(91 / 25 : ℝ) * ft r ≤ D (r * t + Real.log 4) t)

theorem join_hD (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) (hM : HMid D) (hA : HAbel D) (h3 : HAbel3 D) (h4 : HAbel4 D)
    (hT : HTail D ft) :
    ∀ t : ℝ, 20 < t → ∀ r : ℝ, 1 ≤ r → D (r * t) t ≤ fJ ft r := by
  intro t ht r hr
  unfold fJ
  by_cases h5 : r ≤ 21 / 5
  · rw [if_pos h5]
    unfold envB
    by_cases h2 : r < 2
    · rw [if_pos h2]; exact hM.1 t ht.le r hr (by linarith)
    · rw [if_neg h2]
      by_cases h3' : r ≤ 3
      · rw [if_pos h3']; exact (hA.1 t ht.le r (not_lt.1 h2) h3').trans (le_max_left _ _)
      · rw [if_neg h3']
        by_cases h4' : r ≤ 4
        · exact (h3.1 t ht r (by linarith) h4').trans (by norm_num)
        · exact h4.1 t ht r (by linarith) h5
  · rw [if_neg h5]; exact hT.1 t ht r (not_le.1 h5)

theorem join_hD0 (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) (hM : HMid D) (hA : HAbel D) (h3 : HAbel3 D) (h4 : HAbel4 D)
    (hT : HTail D ft) :
    ∀ r : ℝ, 1 ≤ r → D (r * 20) 20 ≤ fJ ft r - 3 / 100 * Real.exp (-(20 * (r - 1))) := by
  intro r hr
  unfold fJ
  by_cases h5 : r ≤ 21 / 5
  · rw [if_pos h5]
    unfold envB
    by_cases h2 : r < 2
    · rw [if_pos h2]; exact hM.2 r hr (by linarith)
    · rw [if_neg h2]
      by_cases h3' : r ≤ 3
      · rw [if_pos h3']
        have := hA.2 r (not_lt.1 h2) h3'
        have := le_max_left (fAbel r) (104 / 1000)
        linarith [hA.2 r (not_lt.1 h2) h3']
      · rw [if_neg h3']
        by_cases h4' : r ≤ 4
        · have := h3.2 r (by linarith) h4'
          linarith
        · exact h4.2 r (by linarith) h5
  · rw [if_neg h5]; exact hT.2.1 r (not_le.1 h5)

theorem join_hD2 (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) (hL : HLow D) (hL3 : HLow3 D) (hT : HTail D ft) :
    ∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → -(91 / 25 : ℝ) * fJ ft r ≤ D (r * t + Real.log 4) t := by
  intro t ht r hr
  unfold fJ
  by_cases h5 : r ≤ 21 / 5
  · rw [if_pos h5]
    have hlow : -w20low3X r ≤ D (r * t + Real.log 4) t := by
      by_cases h3 : r ≤ 3
      · have e : w20low3X r = w20X r := by
          simp only [w20low3X]; rw [if_pos (by linarith)]
        rw [e]; exact hL t r ht hr h5
      · exact hL3 t r ht (by linarith [not_le.1 h3]) h5
    have hcomp : w20low3X r ≤ (91 / 25 : ℝ) * envB r := by
      by_cases h2 : r < 2
      · have e : envB r = fAll r := by unfold envB; rw [if_pos h2]
        have := hD2_compat (1 / 10) (by norm_num) r hr h5
        unfold fFin at this
        rw [if_pos (by linarith)] at this
        rw [e]; exact this
      · have := w20low3X_le r h5
        have := envB_ge_104 r
        nlinarith
    nlinarith
  · rw [if_neg h5]; exact hT.2.2 t ht r (not_le.1 h5)

/-- THE CONDITIONAL JOIN: every hypothesis of `w2_close` that concerns `f` and the windows, for `f = fJ ft`,
`t0 = 20`, `kappa = 3/100`, `C0 = 91/25`, `I = 6019/10000 + Itail`, from the proved window theorems and the assumed tail. -/
theorem join_all (D : ℝ → ℝ → ℝ) (ft : ℝ → ℝ) (hM : HMid D) (hA : HAbel D) (h3 : HAbel3 D) (h4 : HAbel4 D)
    (hL : HLow D) (hL3 : HLow3 D) (hT : HTail D ft)
    (hfA : AntitoneOn ft (Set.Ioi (21 / 5))) (hf0 : ∀ r, 21 / 5 < r → 0 ≤ ft r)
    (hfB : ∀ r, 21 / 5 < r → ft r ≤ 104 / 1000)
    (hint : MeasureTheory.IntegrableOn ft (Set.Ioi (21 / 5))) (Itail : ℝ)
    (hI : ∫ x in Set.Ioi (21 / 5 : ℝ), ft x ≤ Itail) :
    AntitoneOn (fJ ft) (Set.Ici 1) ∧ (∀ x, 1 ≤ x → 0 ≤ fJ ft x) ∧ fJ ft 1 ≤ 1 ∧
    (∀ (N : ℕ) (r : ℕ → ℝ), Monotone r → r 0 = 1 →
      ∑ j ∈ Finset.range N, (r (j + 1) - r j) * fJ ft (r (j + 1)) ≤ 6019 / 10000 + Itail) ∧
    (∀ t : ℝ, 20 < t → ∀ r : ℝ, 1 ≤ r → D (r * t) t ≤ fJ ft r) ∧
    (∀ r : ℝ, 1 ≤ r → D (r * 20) 20 ≤ fJ ft r - 3 / 100 * Real.exp (-(20 * (r - 1)))) ∧
    (∀ t : ℝ, 20 ≤ t → ∀ r : ℝ, 1 ≤ r → -(91 / 25 : ℝ) * fJ ft r ≤ D (r * t + Real.log 4) t) :=
  ⟨fJ_anti ft hfA hfB, fun x _ => fJ_nonneg ft hf0 x, fJ_one_le ft,
    join_hI ft hfA hf0 hfB hint Itail hI, join_hD D ft hM hA h3 h4 hT, join_hD0 D ft hM hA h3 h4 hT,
    join_hD2 D ft hL hL3 hT⟩

/-! ### The numbers of the closing inequality (eps in [2824, 2825]/10^7, s = .022, c = .77616, t0 = 20, K = 3640) -/

/-- `L(20) = 1 - t0 eps/(s c) > .66911` at the worst `eps = 2825e-7`. -/
theorem L20_lo : (66911 / 100000 : ℝ) < 1 - 20 * (2825 / 10 ^ 7) / ((22 / 1000) * (77616 / 100000)) := by
  norm_num

/-- `s - t0 eps/(c (1 - I)) > 0` for every `I = .6019 + T` with the tail integral `T <= .067`. -/
theorem margin_tail (T : ℝ) (hT : T ≤ 67 / 1000) (hT0 : 0 ≤ T) :
    20 * (2825 / 10 ^ 7 : ℝ) / ((77616 / 100000) * (1 - (6019 / 10000 + T))) < 22 / 1000 := by
  have h1 : (0 : ℝ) < (77616 / 100000) * (1 - (6019 / 10000 + T)) := by nlinarith
  rw [div_lt_iff₀ h1]
  nlinarith

/-- [line with measured numbers left out] -/
theorem margin_t46 : (66911 / 100000 : ℝ) - (6019 / 10000 + 292 / 10000) > 38 / 1000 ∧
    (66911 / 100000 : ℝ) - (6019 / 10000 + 343 / 10000) > 32 / 1000 ∧
    (66911 / 100000 : ℝ) - (6019 / 10000 + 41 / 1000) > 26 / 1000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- with `I = 64/100` (the value of `StartSharp.start_sharp_hstart`): tail `<= .0381` and the margin. -/
theorem margin_I64 :
    20 * (2825 / 10 ^ 7 : ℝ) / ((77616 / 100000) * (1 - 64 / 100)) < 22 / 1000 := by norm_num

/-- `hstart` at `I = .64`, `C0 = 91/25`, `w U >= 1.34 (31/32)` (`StartSharp.start_sharp_hstart`). -/
theorem hstart_num : 1 + (91 / 25 : ℝ) ≤ (134 / 100 * (31 / 32)) / ((77616 / 100000) * (1 - 64 / 100)) := by
  norm_num

/-- `hD2` needs `C0 >= 1.641`: with `C0 = 91/25 = 3.64` it is far from binding. -/
theorem C0_min : (1768 / 10000 : ℝ) / (10776 / 100000) < 1641 / 1000 := by norm_num

/-- `e^20 >= 4.85e8`. -/
theorem exp20_ge : (485000000 : ℝ) ≤ Real.exp 20 := by
  have h : (27182818283 / 10000000000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (485000000 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 20 := by norm_num
    _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h 20

/-- `hKk`: `K = 3640 <= kappa eps e^20` for `eps >= 2824e-7`, `kappa = 3/100`. -/
theorem hKk_num (eps : ℝ) (he : 2824 / 10 ^ 7 ≤ eps) : (3640 : ℝ) ≤ (3 / 100) * eps * Real.exp 20 := by
  have h := exp20_ge
  have h3 : (2824 / 10 ^ 7 : ℝ) * 485000000 ≤ eps * Real.exp 20 :=
    mul_le_mul he h (by norm_num) (by linarith)
  nlinarith

end Join

end Budget20c
