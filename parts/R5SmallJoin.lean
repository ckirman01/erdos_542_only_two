import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import parts.R5Rc
import parts.R5BandFrame
import parts.R5T4bFrame
import parts.R5Sharp4bEps
import parts.R5LowTail
import parts.R5WinScanP1
import parts.R5WinScanP2
import parts.R5WinScanP3
import parts.R5WinScanP4
import parts.R5HybA1
import parts.R5HybA2
import parts.R5HybA3
import parts.R5HybA4
import parts.R5HybB1
import parts.R5HybB2
import parts.R5HybB3
import parts.R5HybB4
import parts.R5HybB5
import parts.R5HybB6
import parts.R5HybC1
import parts.R5HybC2
import parts.R5HybC3
import parts.R5HybC4
import parts.R5HybC5
import parts.R5HybD01
import parts.R5HybD02
import parts.R5HybD03
import parts.R5HybD04
import parts.R5HybD05
import parts.R5HybD06
import parts.R5HybD07
import parts.R5HybD08
import parts.R5HybD09
import parts.R5HybD10
import parts.R5HybD11
import parts.R5HybD12
import parts.R5HybD13
import parts.R5HybD14
import parts.R5HybD15
import parts.R5HybD16
import parts.R5HybD17
import parts.R5HybD18
import parts.R5HybD19
import parts.R5HybD20
import parts.R5HybD21
import parts.R5HybD22
import parts.R5HybD23
import parts.R5HybD24
import parts.R5HybD25
import parts.R5HybD26
import parts.R5HybD27
import parts.R5HybD28
import parts.R5HybD29
import parts.R5HybD30
import parts.R5HybD31
import parts.R5HybD32
import parts.R5HybD33
import parts.R5HybD34
import parts.R5HybD35
import parts.R5HybD36
import parts.R5HybD37
import parts.R5HybD38
import parts.R5HybD39
import parts.R5HybD40
import parts.R5HybD41
import parts.R5HybD42
import parts.R5HybD43
import parts.R5HybD44
import parts.R5HybD45
import parts.R5HybD46
import parts.R5HybD47
import parts.R5HybD48
import parts.R5HybD49
import parts.R5HybD50
import parts.R5HybD51
import parts.R5HybD52
import parts.R5HybD53
import parts.R5HybD54
import parts.R5HybD55
import parts.R5HybD56
import parts.R5HybD57
import parts.R5HybD58
import parts.R5HybD59
import parts.R5HybD60
import parts.R5HybD61
import parts.R5HybD62
import parts.R5HybD63
import parts.R5HybD64
import parts.R5HybD65

/-!
# R5SmallJoin (task t99): `SmallStmt` (= `small_join_all`) from the root theorems of the hyb scan modules (no premise left)

Text of parts/t4small/SmallJoin.lean from its l.331 on (pieces, join0/join, joinA..joinD, `small_join` with 87 premises),
moved into `namespace R5SmallJoin`; the definitions of rcF, wRow, SC, the data block, W4b and SmallStmt are NOT copied: they come from
R5Rc, R5BandFrame, R5T4bFrame, R5Sharp4bEps.  The root theorem `small_join_all : SmallStmt` instantiates the 87 premises:
  hybA1_end .. hybA4_end (R5HybA1..4), hybB1_end .. hybB6_end (R5HybB1..6), hybC1_end .. hybC5_end (R5HybC1..5),
  hybD1_main .. hybD67_main (R5HybD01 .. R5HybD65; D65 holds D65..D67), win4b_p1 .. win4b_p4 (R5WinScanP1..4, premise `hrow` ignored),
  hrow4b (R5LowTail).
Premise types agree with the root theorems up to `∀ (_h0 : X), Y` vs `(h0 : X) : Y` (defeq, checked by this file compiling).
-/

namespace R5SmallJoin
/-! ## pieces and the join -/

/-- first piece (no start hypothesis) -/
def Piece0 (b vb : ℕ) : Prop :=
  (∀ t, 6 ≤ t → t ≤ b → 1 ≤ rcF 6 420 W4b 1 t) ∧
  ((vb : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 b)

/-- a piece `a .. b` with start value `va` and end value `vb` -/
def Piece (a b va vb : ℕ) : Prop :=
  ((va : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (a - 1)) →
  (∀ t, a ≤ t → t ≤ b → 1 ≤ rcF 6 420 W4b 1 t) ∧
  ((vb : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 b)

theorem join0 {b c vm vb a' : ℕ} (h : a' = b + 1) (p : Piece0 b vm) (q : Piece a' c vm vb) :
    Piece0 c vb := by
  subst h
  obtain ⟨p1, p2⟩ := p
  have q' := q (by rw [Nat.add_sub_cancel]; exact p2)
  refine ⟨fun t h6 htc => ?_, q'.2⟩
  by_cases hb : t ≤ b
  · exact p1 t h6 hb
  · exact q'.1 t (by omega) htc

theorem join {a b c va vm vb a' : ℕ} (h : a' = b + 1) (p : Piece a b va vm) (q : Piece a' c vm vb) :
    Piece a c va vb := by
  subst h
  intro h0
  obtain ⟨p1, p2⟩ := p h0
  have q' := q (by rw [Nat.add_sub_cancel]; exact p2)
  refine ⟨fun t hat htc => ?_, q'.2⟩
  by_cases hb : t ≤ b
  · exact p1 t hat hb
  · exact q'.1 t (by omega) htc

theorem piece_to_stmt {b vb : ℕ} (p : Piece0 b vb) : ∀ t, 6 ≤ t → t ≤ b → 1 ≤ rcF 6 420 W4b 1 t := p.1


/-! ## one intermediate theorem for each folder -/

theorem joinA
    (h_hybA1_end :
      (∀ t, 6 ≤ t → t ≤ 6731 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1119663631401108085634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 6731)
    (h_hybA2_end :
      ∀ (_h0 : (1119663631401108085634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (6732 - 1)),
      (∀ t, 6732 ≤ t → t ≤ 18360 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1118248114756946750879 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 18360)
    (h_hybA3_end :
      ∀ (_h0 : (1118248114756946750879 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (18361 - 1)),
      (∀ t, 18361 ≤ t → t ≤ 36185 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117389948200835734706 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 36185)
    (h_hybA4_end :
      ∀ (_h0 : (1117389948200835734706 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (36186 - 1)),
      (∀ t, 36186 ≤ t → t ≤ 50000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117899123550117525022 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 50000) :
    Piece0 50000 1117899123550117525022 := by
  have q0 : Piece0 6731 1119663631401108085634 := h_hybA1_end
  have q1 : Piece 6732 18360 1119663631401108085634 1118248114756946750879 := by
    intro h0
    have h1 := h_hybA2_end (by simpa using h0)
    simpa using h1
  have q2 : Piece 18361 36185 1118248114756946750879 1117389948200835734706 := by
    intro h0
    have h1 := h_hybA3_end (by simpa using h0)
    simpa using h1
  have q3 : Piece 36186 50000 1117389948200835734706 1117899123550117525022 := by
    intro h0
    have h1 := h_hybA4_end (by simpa using h0)
    simpa using h1
  have r0 : Piece0 6731 1119663631401108085634 := q0
  have r1 : Piece0 18360 1118248114756946750879 := join0 rfl r0 q1
  have r2 : Piece0 36185 1117389948200835734706 := join0 rfl r1 q2
  have r3 : Piece0 50000 1117899123550117525022 := join0 rfl r2 q3
  exact r3

theorem joinB
    (h_hybB1_end :
      ∀ (_h0 : ((1117899123550117525022 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (50001 - 1)),
      (∀ t, 50001 ≤ t → t ≤ 65705 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117816390261391483554 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (65706 - 1))
    (h_hybB2_end :
      ∀ (_h0 : ((1117816390261391483554 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (65706 - 1)),
      (∀ t, 65706 ≤ t → t ≤ 81518 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117512705689938966555 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (81519 - 1))
    (h_hybB3_end :
      ∀ (_h0 : ((1117512705689938966555 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (81519 - 1)),
      (∀ t, 81519 ≤ t → t ≤ 105455 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117492811769496998848 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (105456 - 1))
    (h_hybB4_end :
      ∀ (_h0 : ((1117492811769496998848 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (105456 - 1)),
      (∀ t, 105456 ≤ t → t ≤ 130313 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117682305972354797310 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (130314 - 1))
    (h_hybB5_end :
      ∀ (_h0 : ((1117682305972354797310 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (130314 - 1)),
      (∀ t, 130314 ≤ t → t ≤ 168299 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117672087325661500087 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (168300 - 1))
    (h_hybB6_end :
      ∀ (_h0 : ((1117672087325661500087 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (168300 - 1)),
      (∀ t, 168300 ≤ t → t ≤ 200000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728863103570603819 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (200001 - 1)) :
    Piece 50001 200000 1117899123550117525022 1117728863103570603819 := by
  have q0 : Piece 50001 65705 1117899123550117525022 1117816390261391483554 := by
    intro h0
    have h1 := h_hybB1_end (by simpa using h0)
    simpa using h1
  have q1 : Piece 65706 81518 1117816390261391483554 1117512705689938966555 := by
    intro h0
    have h1 := h_hybB2_end (by simpa using h0)
    simpa using h1
  have q2 : Piece 81519 105455 1117512705689938966555 1117492811769496998848 := by
    intro h0
    have h1 := h_hybB3_end (by simpa using h0)
    simpa using h1
  have q3 : Piece 105456 130313 1117492811769496998848 1117682305972354797310 := by
    intro h0
    have h1 := h_hybB4_end (by simpa using h0)
    simpa using h1
  have q4 : Piece 130314 168299 1117682305972354797310 1117672087325661500087 := by
    intro h0
    have h1 := h_hybB5_end (by simpa using h0)
    simpa using h1
  have q5 : Piece 168300 200000 1117672087325661500087 1117728863103570603819 := by
    intro h0
    have h1 := h_hybB6_end (by simpa using h0)
    simpa using h1
  have r0 : Piece 50001 65705 1117899123550117525022 1117816390261391483554 := q0
  have r1 : Piece 50001 81518 1117899123550117525022 1117512705689938966555 := join rfl r0 q1
  have r2 : Piece 50001 105455 1117899123550117525022 1117492811769496998848 := join rfl r1 q2
  have r3 : Piece 50001 130313 1117899123550117525022 1117682305972354797310 := join rfl r2 q3
  have r4 : Piece 50001 168299 1117899123550117525022 1117672087325661500087 := join rfl r3 q4
  have r5 : Piece 50001 200000 1117899123550117525022 1117728863103570603819 := join rfl r4 q5
  exact r5

theorem joinC
    (h_hybC1_end :
      ∀ (_h0 : (1117728863103570603819 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (200001 - 1)),
      (∀ t, 200001 ≤ t → t ≤ 327051 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117809293420250151865 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 327051)
    (h_hybC2_end :
      ∀ (_h0 : (1117809293420250151865 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (327052 - 1)),
      (∀ t, 327052 ≤ t → t ≤ 450119 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117791267915530874413 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 450119)
    (h_hybC3_end :
      ∀ (_h0 : (1117791267915530874413 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (450120 - 1)),
      (∀ t, 450120 ≤ t → t ≤ 490000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117727603674879378269 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 490000)
    (h_hybC4_end :
      ∀ (_h0 : (1117727603674879378269 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (490001 - 1)),
      (∀ t, 490001 ≤ t → t ≤ 580000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117675773817854310753 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 580000)
    (h_hybC5_end :
      ∀ (_h0 : (1117675773817854310753 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (580001 - 1)),
      (∀ t, 580001 ≤ t → t ≤ 700000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117700502097508491028 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 700000) :
    Piece 200001 700000 1117728863103570603819 1117700502097508491028 := by
  have q0 : Piece 200001 327051 1117728863103570603819 1117809293420250151865 := by
    intro h0
    have h1 := h_hybC1_end (by simpa using h0)
    simpa using h1
  have q1 : Piece 327052 450119 1117809293420250151865 1117791267915530874413 := by
    intro h0
    have h1 := h_hybC2_end (by simpa using h0)
    simpa using h1
  have q2 : Piece 450120 490000 1117791267915530874413 1117727603674879378269 := by
    intro h0
    have h1 := h_hybC3_end (by simpa using h0)
    simpa using h1
  have q3 : Piece 490001 580000 1117727603674879378269 1117675773817854310753 := by
    intro h0
    have h1 := h_hybC4_end (by simpa using h0)
    simpa using h1
  have q4 : Piece 580001 700000 1117675773817854310753 1117700502097508491028 := by
    intro h0
    have h1 := h_hybC5_end (by simpa using h0)
    simpa using h1
  have r0 : Piece 200001 327051 1117728863103570603819 1117809293420250151865 := q0
  have r1 : Piece 200001 450119 1117728863103570603819 1117791267915530874413 := join rfl r0 q1
  have r2 : Piece 200001 490000 1117728863103570603819 1117727603674879378269 := join rfl r1 q2
  have r3 : Piece 200001 580000 1117728863103570603819 1117675773817854310753 := join rfl r2 q3
  have r4 : Piece 200001 700000 1117728863103570603819 1117700502097508491028 := join rfl r3 q4
  exact r4

theorem joinD
    (h_hybD1_main :
      ∀ (_h0 : (1117700502097508491028 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (700001 - 1)),
      (∀ t, 700001 ≤ t → t ≤ 716786 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704841116171336277 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 716786))
    (h_hybD2_main :
      ∀ (_h0 : (1117704841116171336277 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (716787 - 1)),
      (∀ t, 716787 ≤ t → t ≤ 736373 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716319583718320731 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 736373))
    (h_hybD3_main :
      ∀ (_h0 : (1117716319583718320731 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (736374 - 1)),
      (∀ t, 736374 ≤ t → t ≤ 754853 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723135733059473954 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 754853))
    (h_hybD4_main :
      ∀ (_h0 : (1117723135733059473954 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (754854 - 1)),
      (∀ t, 754854 ≤ t → t ≤ 774653 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117697885212744499261 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 774653))
    (h_hybD5_main :
      ∀ (_h0 : (1117697885212744499261 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (774654 - 1)),
      (∀ t, 774654 ≤ t → t ≤ 794383 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719625289815963634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 794383))
    (h_hybD6_main :
      ∀ (_h0 : (1117719625289815963634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (794384 - 1)),
      (∀ t, 794384 ≤ t → t ≤ 814133 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714872222803594156 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 814133))
    (h_hybD7_main :
      ∀ (_h0 : (1117714872222803594156 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (814134 - 1)),
      (∀ t, 814134 ≤ t → t ≤ 833693 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 833693))
    (h_hybD8_main :
      ∀ (_h0 : (1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (833694 - 1)),
      (∀ t, 833694 ≤ t → t ≤ 851149 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 851149))
    (h_hybD9_main :
      ∀ (_h0 : (1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (851150 - 1)),
      (∀ t, 851150 ≤ t → t ≤ 871044 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 871044))
    (h_hybD10_main :
      ∀ (_h0 : (1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (871045 - 1)),
      (∀ t, 871045 ≤ t → t ≤ 890595 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 890595))
    (h_hybD11_main :
      ∀ (_h0 : (1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (890596 - 1)),
      (∀ t, 890596 ≤ t → t ≤ 909732 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 909732))
    (h_hybD12_main :
      ∀ (_h0 : (1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (909733 - 1)),
      (∀ t, 909733 ≤ t → t ≤ 928445 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 928445))
    (h_hybD13_main :
      ∀ (_h0 : (1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (928446 - 1)),
      (∀ t, 928446 ≤ t → t ≤ 947392 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 947392))
    (h_hybD14_main :
      ∀ (_h0 : (1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (947393 - 1)),
      (∀ t, 947393 ≤ t → t ≤ 965754 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 965754))
    (h_hybD15_main :
      ∀ (_h0 : (1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (965755 - 1)),
      (∀ t, 965755 ≤ t → t ≤ 984462 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 984462))
    (h_hybD16_main :
      ∀ (_h0 : (1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (984463 - 1)),
      (∀ t, 984463 ≤ t → t ≤ 1004461 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717071749436082958 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1004461))
    (h_hybD17_main :
      ∀ (_h0 : (1117717071749436082958 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1004462 - 1)),
      (∀ t, 1004462 ≤ t → t ≤ 1024127 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117701452726193787308 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1024127))
    (h_hybD18_main :
      ∀ (_h0 : (1117701452726193787308 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1024128 - 1)),
      (∀ t, 1024128 ≤ t → t ≤ 1043986 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117702459748053772651 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1043986))
    (h_hybD19_main :
      ∀ (_h0 : (1117702459748053772651 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1043987 - 1)),
      (∀ t, 1043987 ≤ t → t ≤ 1063516 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117705252442077445779 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1063516))
    (h_hybD20_main :
      ∀ (_h0 : (1117705252442077445779 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1063517 - 1)),
      (∀ t, 1063517 ≤ t → t ≤ 1082261 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117698101133180235939 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1082261))
    (h_hybD21_main :
      ∀ (_h0 : (1117698101133180235939 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1082262 - 1)),
      (∀ t, 1082262 ≤ t → t ≤ 1101799 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719988419852982152 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1101799))
    (h_hybD22_main :
      ∀ (_h0 : (1117719988419852982152 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1101800 - 1)),
      (∀ t, 1101800 ≤ t → t ≤ 1119845 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1119845))
    (h_hybD23_main :
      ∀ (_h0 : (1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1119846 - 1)),
      (∀ t, 1119846 ≤ t → t ≤ 1138973 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1138973))
    (h_hybD24_main :
      ∀ (_h0 : (1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1138974 - 1)),
      (∀ t, 1138974 ≤ t → t ≤ 1158114 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1158114))
    (h_hybD25_main :
      ∀ (_h0 : (1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1158115 - 1)),
      (∀ t, 1158115 ≤ t → t ≤ 1175635 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1175635))
    (h_hybD26_main :
      ∀ (_h0 : (1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1175636 - 1)),
      (∀ t, 1175636 ≤ t → t ≤ 1193394 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1193394))
    (h_hybD27_main :
      ∀ (_h0 : (1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1193395 - 1)),
      (∀ t, 1193395 ≤ t → t ≤ 1212305 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1212305))
    (h_hybD28_main :
      ∀ (_h0 : (1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1212306 - 1)),
      (∀ t, 1212306 ≤ t → t ≤ 1231325 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1231325))
    (h_hybD29_main :
      ∀ (_h0 : (1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1231326 - 1)),
      (∀ t, 1231326 ≤ t → t ≤ 1250667 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1250667))
    (h_hybD30_main :
      ∀ (_h0 : (1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1250668 - 1)),
      (∀ t, 1250668 ≤ t → t ≤ 1268221 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1268221))
    (h_hybD31_main :
      ∀ (_h0 : (1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1268222 - 1)),
      (∀ t, 1268222 ≤ t → t ≤ 1287425 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1287425))
    (h_hybD32_main :
      ∀ (_h0 : (1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1287426 - 1)),
      (∀ t, 1287426 ≤ t → t ≤ 1306253 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1306253))
    (h_hybD33_main :
      ∀ (_h0 : (1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1306254 - 1)),
      (∀ t, 1306254 ≤ t → t ≤ 1325921 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1325921))
    (h_hybD34_main :
      ∀ (_h0 : (1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1325922 - 1)),
      (∀ t, 1325922 ≤ t → t ≤ 1344804 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1344804))
    (h_hybD35_main :
      ∀ (_h0 : (1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1344805 - 1)),
      (∀ t, 1344805 ≤ t → t ≤ 1364657 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1364657))
    (h_hybD36_main :
      ∀ (_h0 : (1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1364658 - 1)),
      (∀ t, 1364658 ≤ t → t ≤ 1383784 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1383784))
    (h_hybD37_main :
      ∀ (_h0 : (1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1383785 - 1)),
      (∀ t, 1383785 ≤ t → t ≤ 1403772 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1403772))
    (h_hybD38_main :
      ∀ (_h0 : (1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1403773 - 1)),
      (∀ t, 1403773 ≤ t → t ≤ 1423377 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1423377))
    (h_hybD39_main :
      ∀ (_h0 : (1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1423378 - 1)),
      (∀ t, 1423378 ≤ t → t ≤ 1442261 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1442261))
    (h_hybD40_main :
      ∀ (_h0 : (1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1442262 - 1)),
      (∀ t, 1442262 ≤ t → t ≤ 1461341 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1461341))
    (h_hybD41_main :
      ∀ (_h0 : (1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1461342 - 1)),
      (∀ t, 1461342 ≤ t → t ≤ 1478957 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1478957))
    (h_hybD42_main :
      ∀ (_h0 : (1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1478958 - 1)),
      (∀ t, 1478958 ≤ t → t ≤ 1495603 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1495603))
    (h_hybD43_main :
      ∀ (_h0 : (1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1495604 - 1)),
      (∀ t, 1495604 ≤ t → t ≤ 1514534 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1514534))
    (h_hybD44_main :
      ∀ (_h0 : (1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1514535 - 1)),
      (∀ t, 1514535 ≤ t → t ≤ 1534147 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1534147))
    (h_hybD45_main :
      ∀ (_h0 : (1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1534148 - 1)),
      (∀ t, 1534148 ≤ t → t ≤ 1551317 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1551317))
    (h_hybD46_main :
      ∀ (_h0 : (1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1551318 - 1)),
      (∀ t, 1551318 ≤ t → t ≤ 1568979 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1568979))
    (h_hybD47_main :
      ∀ (_h0 : (1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1568980 - 1)),
      (∀ t, 1568980 ≤ t → t ≤ 1587584 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1587584))
    (h_hybD48_main :
      ∀ (_h0 : (1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1587585 - 1)),
      (∀ t, 1587585 ≤ t → t ≤ 1606293 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1606293))
    (h_hybD49_main :
      ∀ (_h0 : (1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1606294 - 1)),
      (∀ t, 1606294 ≤ t → t ≤ 1623485 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1623485))
    (h_hybD50_main :
      ∀ (_h0 : (1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1623486 - 1)),
      (∀ t, 1623486 ≤ t → t ≤ 1640621 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1640621))
    (h_hybD51_main :
      ∀ (_h0 : (1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1640622 - 1)),
      (∀ t, 1640622 ≤ t → t ≤ 1659905 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1659905))
    (h_hybD52_main :
      ∀ (_h0 : (1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1659906 - 1)),
      (∀ t, 1659906 ≤ t → t ≤ 1677651 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1677651))
    (h_hybD53_main :
      ∀ (_h0 : (1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1677652 - 1)),
      (∀ t, 1677652 ≤ t → t ≤ 1696174 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1696174))
    (h_hybD54_main :
      ∀ (_h0 : (1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1696175 - 1)),
      (∀ t, 1696175 ≤ t → t ≤ 1714324 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1714324))
    (h_hybD55_main :
      ∀ (_h0 : (1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1714325 - 1)),
      (∀ t, 1714325 ≤ t → t ≤ 1733717 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1733717))
    (h_hybD56_main :
      ∀ (_h0 : (1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1733718 - 1)),
      (∀ t, 1733718 ≤ t → t ≤ 1753299 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1753299))
    (h_hybD57_main :
      ∀ (_h0 : (1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1753300 - 1)),
      (∀ t, 1753300 ≤ t → t ≤ 1773005 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1773005))
    (h_hybD58_main :
      ∀ (_h0 : (1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1773006 - 1)),
      (∀ t, 1773006 ≤ t → t ≤ 1791941 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703878936323794761 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1791941))
    (h_hybD59_main :
      ∀ (_h0 : (1117703878936323794761 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1791942 - 1)),
      (∀ t, 1791942 ≤ t → t ≤ 1811921 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117710564364787607033 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1811921))
    (h_hybD60_main :
      ∀ (_h0 : (1117710564364787607033 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1811922 - 1)),
      (∀ t, 1811922 ≤ t → t ≤ 1829678 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1829678))
    (h_hybD61_main :
      ∀ (_h0 : (1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1829679 - 1)),
      (∀ t, 1829679 ≤ t → t ≤ 1848497 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1848497))
    (h_hybD62_main :
      ∀ (_h0 : (1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1848498 - 1)),
      (∀ t, 1848498 ≤ t → t ≤ 1867189 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1867189))
    (h_hybD63_main :
      ∀ (_h0 : (1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1867190 - 1)),
      (∀ t, 1867190 ≤ t → t ≤ 1886297 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1886297))
    (h_hybD64_main :
      ∀ (_h0 : (1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1886298 - 1)),
      (∀ t, 1886298 ≤ t → t ≤ 1904773 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1904773))
    (h_hybD65_main :
      ∀ (_h0 : (1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1904774 - 1)),
      (∀ t, 1904774 ≤ t → t ≤ 1924665 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1924665))
    (h_hybD66_main :
      ∀ (_h0 : (1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1924666 - 1)),
      (∀ t, 1924666 ≤ t → t ≤ 1942027 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1942027))
    (h_hybD67_main :
      ∀ (_h0 : (1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1942028 - 1)),
      (∀ t, 1942028 ≤ t → t ≤ 1950000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717903900537644748 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1950000)) :
    Piece 700001 1950000 1117700502097508491028 1117717903900537644748 := by
  have q0 : Piece 700001 716786 1117700502097508491028 1117704841116171336277 := by
    intro h0
    have h1 := h_hybD1_main (by simpa using h0)
    simpa using h1
  have q1 : Piece 716787 736373 1117704841116171336277 1117716319583718320731 := by
    intro h0
    have h1 := h_hybD2_main (by simpa using h0)
    simpa using h1
  have q2 : Piece 736374 754853 1117716319583718320731 1117723135733059473954 := by
    intro h0
    have h1 := h_hybD3_main (by simpa using h0)
    simpa using h1
  have q3 : Piece 754854 774653 1117723135733059473954 1117697885212744499261 := by
    intro h0
    have h1 := h_hybD4_main (by simpa using h0)
    simpa using h1
  have q4 : Piece 774654 794383 1117697885212744499261 1117719625289815963634 := by
    intro h0
    have h1 := h_hybD5_main (by simpa using h0)
    simpa using h1
  have q5 : Piece 794384 814133 1117719625289815963634 1117714872222803594156 := by
    intro h0
    have h1 := h_hybD6_main (by simpa using h0)
    simpa using h1
  have q6 : Piece 814134 833693 1117714872222803594156 1117699042368285814357 := by
    intro h0
    have h1 := h_hybD7_main (by simpa using h0)
    simpa using h1
  have q7 : Piece 833694 851149 1117699042368285814357 1117714036418894983666 := by
    intro h0
    have h1 := h_hybD8_main (by simpa using h0)
    simpa using h1
  have q8 : Piece 851150 871044 1117714036418894983666 1117712164816887378632 := by
    intro h0
    have h1 := h_hybD9_main (by simpa using h0)
    simpa using h1
  have q9 : Piece 871045 890595 1117712164816887378632 1117711369294217216208 := by
    intro h0
    have h1 := h_hybD10_main (by simpa using h0)
    simpa using h1
  have q10 : Piece 890596 909732 1117711369294217216208 1117708713979966403729 := by
    intro h0
    have h1 := h_hybD11_main (by simpa using h0)
    simpa using h1
  have q11 : Piece 909733 928445 1117708713979966403729 1117690156707949799831 := by
    intro h0
    have h1 := h_hybD12_main (by simpa using h0)
    simpa using h1
  have q12 : Piece 928446 947392 1117690156707949799831 1117694292431438897108 := by
    intro h0
    have h1 := h_hybD13_main (by simpa using h0)
    simpa using h1
  have q13 : Piece 947393 965754 1117694292431438897108 1117711945498858211581 := by
    intro h0
    have h1 := h_hybD14_main (by simpa using h0)
    simpa using h1
  have q14 : Piece 965755 984462 1117711945498858211581 1117717058706453964434 := by
    intro h0
    have h1 := h_hybD15_main (by simpa using h0)
    simpa using h1
  have q15 : Piece 984463 1004461 1117717058706453964434 1117717071749436082958 := by
    intro h0
    have h1 := h_hybD16_main (by simpa using h0)
    simpa using h1
  have q16 : Piece 1004462 1024127 1117717071749436082958 1117701452726193787308 := by
    intro h0
    have h1 := h_hybD17_main (by simpa using h0)
    simpa using h1
  have q17 : Piece 1024128 1043986 1117701452726193787308 1117702459748053772651 := by
    intro h0
    have h1 := h_hybD18_main (by simpa using h0)
    simpa using h1
  have q18 : Piece 1043987 1063516 1117702459748053772651 1117705252442077445779 := by
    intro h0
    have h1 := h_hybD19_main (by simpa using h0)
    simpa using h1
  have q19 : Piece 1063517 1082261 1117705252442077445779 1117698101133180235939 := by
    intro h0
    have h1 := h_hybD20_main (by simpa using h0)
    simpa using h1
  have q20 : Piece 1082262 1101799 1117698101133180235939 1117719988419852982152 := by
    intro h0
    have h1 := h_hybD21_main (by simpa using h0)
    simpa using h1
  have q21 : Piece 1101800 1119845 1117719988419852982152 1117719645891485751102 := by
    intro h0
    have h1 := h_hybD22_main (by simpa using h0)
    simpa using h1
  have q22 : Piece 1119846 1138973 1117719645891485751102 1117714938528817480202 := by
    intro h0
    have h1 := h_hybD23_main (by simpa using h0)
    simpa using h1
  have q23 : Piece 1138974 1158114 1117714938528817480202 1117718918121606181778 := by
    intro h0
    have h1 := h_hybD24_main (by simpa using h0)
    simpa using h1
  have q24 : Piece 1158115 1175635 1117718918121606181778 1117722261168650338239 := by
    intro h0
    have h1 := h_hybD25_main (by simpa using h0)
    simpa using h1
  have q25 : Piece 1175636 1193394 1117722261168650338239 1117728747066861481847 := by
    intro h0
    have h1 := h_hybD26_main (by simpa using h0)
    simpa using h1
  have q26 : Piece 1193395 1212305 1117728747066861481847 1117724289963404829477 := by
    intro h0
    have h1 := h_hybD27_main (by simpa using h0)
    simpa using h1
  have q27 : Piece 1212306 1231325 1117724289963404829477 1117727561217672959613 := by
    intro h0
    have h1 := h_hybD28_main (by simpa using h0)
    simpa using h1
  have q28 : Piece 1231326 1250667 1117727561217672959613 1117696620525661499643 := by
    intro h0
    have h1 := h_hybD29_main (by simpa using h0)
    simpa using h1
  have q29 : Piece 1250668 1268221 1117696620525661499643 1117703594940674296346 := by
    intro h0
    have h1 := h_hybD30_main (by simpa using h0)
    simpa using h1
  have q30 : Piece 1268222 1287425 1117703594940674296346 1117696359393523035568 := by
    intro h0
    have h1 := h_hybD31_main (by simpa using h0)
    simpa using h1
  have q31 : Piece 1287426 1306253 1117696359393523035568 1117699569652338814551 := by
    intro h0
    have h1 := h_hybD32_main (by simpa using h0)
    simpa using h1
  have q32 : Piece 1306254 1325921 1117699569652338814551 1117701364406191623196 := by
    intro h0
    have h1 := h_hybD33_main (by simpa using h0)
    simpa using h1
  have q33 : Piece 1325922 1344804 1117701364406191623196 1117722539664975267990 := by
    intro h0
    have h1 := h_hybD34_main (by simpa using h0)
    simpa using h1
  have q34 : Piece 1344805 1364657 1117722539664975267990 1117717951978442672532 := by
    intro h0
    have h1 := h_hybD35_main (by simpa using h0)
    simpa using h1
  have q35 : Piece 1364658 1383784 1117717951978442672532 1117717090418133429682 := by
    intro h0
    have h1 := h_hybD36_main (by simpa using h0)
    simpa using h1
  have q36 : Piece 1383785 1403772 1117717090418133429682 1117704497206679539216 := by
    intro h0
    have h1 := h_hybD37_main (by simpa using h0)
    simpa using h1
  have q37 : Piece 1403773 1423377 1117704497206679539216 1117719089312169665347 := by
    intro h0
    have h1 := h_hybD38_main (by simpa using h0)
    simpa using h1
  have q38 : Piece 1423378 1442261 1117719089312169665347 1117707914364333782434 := by
    intro h0
    have h1 := h_hybD39_main (by simpa using h0)
    simpa using h1
  have q39 : Piece 1442262 1461341 1117707914364333782434 1117717063819923574595 := by
    intro h0
    have h1 := h_hybD40_main (by simpa using h0)
    simpa using h1
  have q40 : Piece 1461342 1478957 1117717063819923574595 1117723649345277275117 := by
    intro h0
    have h1 := h_hybD41_main (by simpa using h0)
    simpa using h1
  have q41 : Piece 1478958 1495603 1117723649345277275117 1117738647588610009912 := by
    intro h0
    have h1 := h_hybD42_main (by simpa using h0)
    simpa using h1
  have q42 : Piece 1495604 1514534 1117738647588610009912 1117732098336415134049 := by
    intro h0
    have h1 := h_hybD43_main (by simpa using h0)
    simpa using h1
  have q43 : Piece 1514535 1534147 1117732098336415134049 1117735082020044165253 := by
    intro h0
    have h1 := h_hybD44_main (by simpa using h0)
    simpa using h1
  have q44 : Piece 1534148 1551317 1117735082020044165253 1117722623099262782917 := by
    intro h0
    have h1 := h_hybD45_main (by simpa using h0)
    simpa using h1
  have q45 : Piece 1551318 1568979 1117722623099262782917 1117716177012021047781 := by
    intro h0
    have h1 := h_hybD46_main (by simpa using h0)
    simpa using h1
  have q46 : Piece 1568980 1587584 1117716177012021047781 1117704236311367767454 := by
    intro h0
    have h1 := h_hybD47_main (by simpa using h0)
    simpa using h1
  have q47 : Piece 1587585 1606293 1117704236311367767454 1117713907597640063583 := by
    intro h0
    have h1 := h_hybD48_main (by simpa using h0)
    simpa using h1
  have q48 : Piece 1606294 1623485 1117713907597640063583 1117718060792330650799 := by
    intro h0
    have h1 := h_hybD49_main (by simpa using h0)
    simpa using h1
  have q49 : Piece 1623486 1640621 1117718060792330650799 1117728032492614358696 := by
    intro h0
    have h1 := h_hybD50_main (by simpa using h0)
    simpa using h1
  have q50 : Piece 1640622 1659905 1117728032492614358696 1117727796554680223622 := by
    intro h0
    have h1 := h_hybD51_main (by simpa using h0)
    simpa using h1
  have q51 : Piece 1659906 1677651 1117727796554680223622 1117719192540969064511 := by
    intro h0
    have h1 := h_hybD52_main (by simpa using h0)
    simpa using h1
  have q52 : Piece 1677652 1696174 1117719192540969064511 1117707685911251385002 := by
    intro h0
    have h1 := h_hybD53_main (by simpa using h0)
    simpa using h1
  have q53 : Piece 1696175 1714324 1117707685911251385002 1117705469341604751301 := by
    intro h0
    have h1 := h_hybD54_main (by simpa using h0)
    simpa using h1
  have q54 : Piece 1714325 1733717 1117705469341604751301 1117719753328975792892 := by
    intro h0
    have h1 := h_hybD55_main (by simpa using h0)
    simpa using h1
  have q55 : Piece 1733718 1753299 1117719753328975792892 1117716852327976484305 := by
    intro h0
    have h1 := h_hybD56_main (by simpa using h0)
    simpa using h1
  have q56 : Piece 1753300 1773005 1117716852327976484305 1117725602251877162386 := by
    intro h0
    have h1 := h_hybD57_main (by simpa using h0)
    simpa using h1
  have q57 : Piece 1773006 1791941 1117725602251877162386 1117703878936323794761 := by
    intro h0
    have h1 := h_hybD58_main (by simpa using h0)
    simpa using h1
  have q58 : Piece 1791942 1811921 1117703878936323794761 1117710564364787607033 := by
    intro h0
    have h1 := h_hybD59_main (by simpa using h0)
    simpa using h1
  have q59 : Piece 1811922 1829678 1117710564364787607033 1117707718349467644743 := by
    intro h0
    have h1 := h_hybD60_main (by simpa using h0)
    simpa using h1
  have q60 : Piece 1829679 1848497 1117707718349467644743 1117698987210404801548 := by
    intro h0
    have h1 := h_hybD61_main (by simpa using h0)
    simpa using h1
  have q61 : Piece 1848498 1867189 1117698987210404801548 1117720481623232214487 := by
    intro h0
    have h1 := h_hybD62_main (by simpa using h0)
    simpa using h1
  have q62 : Piece 1867190 1886297 1117720481623232214487 1117722735358856795131 := by
    intro h0
    have h1 := h_hybD63_main (by simpa using h0)
    simpa using h1
  have q63 : Piece 1886298 1904773 1117722735358856795131 1117722063405215905937 := by
    intro h0
    have h1 := h_hybD64_main (by simpa using h0)
    simpa using h1
  have q64 : Piece 1904774 1924665 1117722063405215905937 1117708993267299710204 := by
    intro h0
    have h1 := h_hybD65_main (by simpa using h0)
    simpa using h1
  have q65 : Piece 1924666 1942027 1117708993267299710204 1117713178779817647734 := by
    intro h0
    have h1 := h_hybD66_main (by simpa using h0)
    simpa using h1
  have q66 : Piece 1942028 1950000 1117713178779817647734 1117717903900537644748 := by
    intro h0
    have h1 := h_hybD67_main (by simpa using h0)
    simpa using h1
  have r0 : Piece 700001 716786 1117700502097508491028 1117704841116171336277 := q0
  have r1 : Piece 700001 736373 1117700502097508491028 1117716319583718320731 := join rfl r0 q1
  have r2 : Piece 700001 754853 1117700502097508491028 1117723135733059473954 := join rfl r1 q2
  have r3 : Piece 700001 774653 1117700502097508491028 1117697885212744499261 := join rfl r2 q3
  have r4 : Piece 700001 794383 1117700502097508491028 1117719625289815963634 := join rfl r3 q4
  have r5 : Piece 700001 814133 1117700502097508491028 1117714872222803594156 := join rfl r4 q5
  have r6 : Piece 700001 833693 1117700502097508491028 1117699042368285814357 := join rfl r5 q6
  have r7 : Piece 700001 851149 1117700502097508491028 1117714036418894983666 := join rfl r6 q7
  have r8 : Piece 700001 871044 1117700502097508491028 1117712164816887378632 := join rfl r7 q8
  have r9 : Piece 700001 890595 1117700502097508491028 1117711369294217216208 := join rfl r8 q9
  have r10 : Piece 700001 909732 1117700502097508491028 1117708713979966403729 := join rfl r9 q10
  have r11 : Piece 700001 928445 1117700502097508491028 1117690156707949799831 := join rfl r10 q11
  have r12 : Piece 700001 947392 1117700502097508491028 1117694292431438897108 := join rfl r11 q12
  have r13 : Piece 700001 965754 1117700502097508491028 1117711945498858211581 := join rfl r12 q13
  have r14 : Piece 700001 984462 1117700502097508491028 1117717058706453964434 := join rfl r13 q14
  have r15 : Piece 700001 1004461 1117700502097508491028 1117717071749436082958 := join rfl r14 q15
  have r16 : Piece 700001 1024127 1117700502097508491028 1117701452726193787308 := join rfl r15 q16
  have r17 : Piece 700001 1043986 1117700502097508491028 1117702459748053772651 := join rfl r16 q17
  have r18 : Piece 700001 1063516 1117700502097508491028 1117705252442077445779 := join rfl r17 q18
  have r19 : Piece 700001 1082261 1117700502097508491028 1117698101133180235939 := join rfl r18 q19
  have r20 : Piece 700001 1101799 1117700502097508491028 1117719988419852982152 := join rfl r19 q20
  have r21 : Piece 700001 1119845 1117700502097508491028 1117719645891485751102 := join rfl r20 q21
  have r22 : Piece 700001 1138973 1117700502097508491028 1117714938528817480202 := join rfl r21 q22
  have r23 : Piece 700001 1158114 1117700502097508491028 1117718918121606181778 := join rfl r22 q23
  have r24 : Piece 700001 1175635 1117700502097508491028 1117722261168650338239 := join rfl r23 q24
  have r25 : Piece 700001 1193394 1117700502097508491028 1117728747066861481847 := join rfl r24 q25
  have r26 : Piece 700001 1212305 1117700502097508491028 1117724289963404829477 := join rfl r25 q26
  have r27 : Piece 700001 1231325 1117700502097508491028 1117727561217672959613 := join rfl r26 q27
  have r28 : Piece 700001 1250667 1117700502097508491028 1117696620525661499643 := join rfl r27 q28
  have r29 : Piece 700001 1268221 1117700502097508491028 1117703594940674296346 := join rfl r28 q29
  have r30 : Piece 700001 1287425 1117700502097508491028 1117696359393523035568 := join rfl r29 q30
  have r31 : Piece 700001 1306253 1117700502097508491028 1117699569652338814551 := join rfl r30 q31
  have r32 : Piece 700001 1325921 1117700502097508491028 1117701364406191623196 := join rfl r31 q32
  have r33 : Piece 700001 1344804 1117700502097508491028 1117722539664975267990 := join rfl r32 q33
  have r34 : Piece 700001 1364657 1117700502097508491028 1117717951978442672532 := join rfl r33 q34
  have r35 : Piece 700001 1383784 1117700502097508491028 1117717090418133429682 := join rfl r34 q35
  have r36 : Piece 700001 1403772 1117700502097508491028 1117704497206679539216 := join rfl r35 q36
  have r37 : Piece 700001 1423377 1117700502097508491028 1117719089312169665347 := join rfl r36 q37
  have r38 : Piece 700001 1442261 1117700502097508491028 1117707914364333782434 := join rfl r37 q38
  have r39 : Piece 700001 1461341 1117700502097508491028 1117717063819923574595 := join rfl r38 q39
  have r40 : Piece 700001 1478957 1117700502097508491028 1117723649345277275117 := join rfl r39 q40
  have r41 : Piece 700001 1495603 1117700502097508491028 1117738647588610009912 := join rfl r40 q41
  have r42 : Piece 700001 1514534 1117700502097508491028 1117732098336415134049 := join rfl r41 q42
  have r43 : Piece 700001 1534147 1117700502097508491028 1117735082020044165253 := join rfl r42 q43
  have r44 : Piece 700001 1551317 1117700502097508491028 1117722623099262782917 := join rfl r43 q44
  have r45 : Piece 700001 1568979 1117700502097508491028 1117716177012021047781 := join rfl r44 q45
  have r46 : Piece 700001 1587584 1117700502097508491028 1117704236311367767454 := join rfl r45 q46
  have r47 : Piece 700001 1606293 1117700502097508491028 1117713907597640063583 := join rfl r46 q47
  have r48 : Piece 700001 1623485 1117700502097508491028 1117718060792330650799 := join rfl r47 q48
  have r49 : Piece 700001 1640621 1117700502097508491028 1117728032492614358696 := join rfl r48 q49
  have r50 : Piece 700001 1659905 1117700502097508491028 1117727796554680223622 := join rfl r49 q50
  have r51 : Piece 700001 1677651 1117700502097508491028 1117719192540969064511 := join rfl r50 q51
  have r52 : Piece 700001 1696174 1117700502097508491028 1117707685911251385002 := join rfl r51 q52
  have r53 : Piece 700001 1714324 1117700502097508491028 1117705469341604751301 := join rfl r52 q53
  have r54 : Piece 700001 1733717 1117700502097508491028 1117719753328975792892 := join rfl r53 q54
  have r55 : Piece 700001 1753299 1117700502097508491028 1117716852327976484305 := join rfl r54 q55
  have r56 : Piece 700001 1773005 1117700502097508491028 1117725602251877162386 := join rfl r55 q56
  have r57 : Piece 700001 1791941 1117700502097508491028 1117703878936323794761 := join rfl r56 q57
  have r58 : Piece 700001 1811921 1117700502097508491028 1117710564364787607033 := join rfl r57 q58
  have r59 : Piece 700001 1829678 1117700502097508491028 1117707718349467644743 := join rfl r58 q59
  have r60 : Piece 700001 1848497 1117700502097508491028 1117698987210404801548 := join rfl r59 q60
  have r61 : Piece 700001 1867189 1117700502097508491028 1117720481623232214487 := join rfl r60 q61
  have r62 : Piece 700001 1886297 1117700502097508491028 1117722735358856795131 := join rfl r61 q62
  have r63 : Piece 700001 1904773 1117700502097508491028 1117722063405215905937 := join rfl r62 q63
  have r64 : Piece 700001 1924665 1117700502097508491028 1117708993267299710204 := join rfl r63 q64
  have r65 : Piece 700001 1942027 1117700502097508491028 1117713178779817647734 := join rfl r64 q65
  have r66 : Piece 700001 1950000 1117700502097508491028 1117717903900537644748 := join rfl r65 q66
  exact r66

/-! ## the join -/

theorem small_join
    (h_hybA1_end :
      (∀ t, 6 ≤ t → t ≤ 6731 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1119663631401108085634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 6731)
    (h_hybA2_end :
      ∀ (_h0 : (1119663631401108085634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (6732 - 1)),
      (∀ t, 6732 ≤ t → t ≤ 18360 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1118248114756946750879 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 18360)
    (h_hybA3_end :
      ∀ (_h0 : (1118248114756946750879 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (18361 - 1)),
      (∀ t, 18361 ≤ t → t ≤ 36185 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117389948200835734706 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 36185)
    (h_hybA4_end :
      ∀ (_h0 : (1117389948200835734706 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (36186 - 1)),
      (∀ t, 36186 ≤ t → t ≤ 50000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117899123550117525022 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 50000)
    (h_hybB1_end :
      ∀ (_h0 : ((1117899123550117525022 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (50001 - 1)),
      (∀ t, 50001 ≤ t → t ≤ 65705 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117816390261391483554 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (65706 - 1))
    (h_hybB2_end :
      ∀ (_h0 : ((1117816390261391483554 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (65706 - 1)),
      (∀ t, 65706 ≤ t → t ≤ 81518 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117512705689938966555 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (81519 - 1))
    (h_hybB3_end :
      ∀ (_h0 : ((1117512705689938966555 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (81519 - 1)),
      (∀ t, 81519 ≤ t → t ≤ 105455 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117492811769496998848 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (105456 - 1))
    (h_hybB4_end :
      ∀ (_h0 : ((1117492811769496998848 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (105456 - 1)),
      (∀ t, 105456 ≤ t → t ≤ 130313 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117682305972354797310 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (130314 - 1))
    (h_hybB5_end :
      ∀ (_h0 : ((1117682305972354797310 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (130314 - 1)),
      (∀ t, 130314 ≤ t → t ≤ 168299 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117672087325661500087 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (168300 - 1))
    (h_hybB6_end :
      ∀ (_h0 : ((1117672087325661500087 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (168300 - 1)),
      (∀ t, 168300 ≤ t → t ≤ 200000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728863103570603819 : ℕ) : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (200001 - 1))
    (h_hybC1_end :
      ∀ (_h0 : (1117728863103570603819 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (200001 - 1)),
      (∀ t, 200001 ≤ t → t ≤ 327051 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117809293420250151865 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 327051)
    (h_hybC2_end :
      ∀ (_h0 : (1117809293420250151865 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (327052 - 1)),
      (∀ t, 327052 ≤ t → t ≤ 450119 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117791267915530874413 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 450119)
    (h_hybC3_end :
      ∀ (_h0 : (1117791267915530874413 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (450120 - 1)),
      (∀ t, 450120 ≤ t → t ≤ 490000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117727603674879378269 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 490000)
    (h_hybC4_end :
      ∀ (_h0 : (1117727603674879378269 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (490001 - 1)),
      (∀ t, 490001 ≤ t → t ≤ 580000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117675773817854310753 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 580000)
    (h_hybC5_end :
      ∀ (_h0 : (1117675773817854310753 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (580001 - 1)),
      (∀ t, 580001 ≤ t → t ≤ 700000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    (1117700502097508491028 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 700000)
    (h_hybD1_main :
      ∀ (_h0 : (1117700502097508491028 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (700001 - 1)),
      (∀ t, 700001 ≤ t → t ≤ 716786 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704841116171336277 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 716786))
    (h_hybD2_main :
      ∀ (_h0 : (1117704841116171336277 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (716787 - 1)),
      (∀ t, 716787 ≤ t → t ≤ 736373 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716319583718320731 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 736373))
    (h_hybD3_main :
      ∀ (_h0 : (1117716319583718320731 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (736374 - 1)),
      (∀ t, 736374 ≤ t → t ≤ 754853 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723135733059473954 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 754853))
    (h_hybD4_main :
      ∀ (_h0 : (1117723135733059473954 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (754854 - 1)),
      (∀ t, 754854 ≤ t → t ≤ 774653 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117697885212744499261 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 774653))
    (h_hybD5_main :
      ∀ (_h0 : (1117697885212744499261 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (774654 - 1)),
      (∀ t, 774654 ≤ t → t ≤ 794383 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719625289815963634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 794383))
    (h_hybD6_main :
      ∀ (_h0 : (1117719625289815963634 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (794384 - 1)),
      (∀ t, 794384 ≤ t → t ≤ 814133 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714872222803594156 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 814133))
    (h_hybD7_main :
      ∀ (_h0 : (1117714872222803594156 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (814134 - 1)),
      (∀ t, 814134 ≤ t → t ≤ 833693 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 833693))
    (h_hybD8_main :
      ∀ (_h0 : (1117699042368285814357 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (833694 - 1)),
      (∀ t, 833694 ≤ t → t ≤ 851149 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 851149))
    (h_hybD9_main :
      ∀ (_h0 : (1117714036418894983666 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (851150 - 1)),
      (∀ t, 851150 ≤ t → t ≤ 871044 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 871044))
    (h_hybD10_main :
      ∀ (_h0 : (1117712164816887378632 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (871045 - 1)),
      (∀ t, 871045 ≤ t → t ≤ 890595 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 890595))
    (h_hybD11_main :
      ∀ (_h0 : (1117711369294217216208 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (890596 - 1)),
      (∀ t, 890596 ≤ t → t ≤ 909732 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 909732))
    (h_hybD12_main :
      ∀ (_h0 : (1117708713979966403729 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (909733 - 1)),
      (∀ t, 909733 ≤ t → t ≤ 928445 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 928445))
    (h_hybD13_main :
      ∀ (_h0 : (1117690156707949799831 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (928446 - 1)),
      (∀ t, 928446 ≤ t → t ≤ 947392 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 947392))
    (h_hybD14_main :
      ∀ (_h0 : (1117694292431438897108 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (947393 - 1)),
      (∀ t, 947393 ≤ t → t ≤ 965754 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 965754))
    (h_hybD15_main :
      ∀ (_h0 : (1117711945498858211581 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (965755 - 1)),
      (∀ t, 965755 ≤ t → t ≤ 984462 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 984462))
    (h_hybD16_main :
      ∀ (_h0 : (1117717058706453964434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (984463 - 1)),
      (∀ t, 984463 ≤ t → t ≤ 1004461 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717071749436082958 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1004461))
    (h_hybD17_main :
      ∀ (_h0 : (1117717071749436082958 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1004462 - 1)),
      (∀ t, 1004462 ≤ t → t ≤ 1024127 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117701452726193787308 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1024127))
    (h_hybD18_main :
      ∀ (_h0 : (1117701452726193787308 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1024128 - 1)),
      (∀ t, 1024128 ≤ t → t ≤ 1043986 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117702459748053772651 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1043986))
    (h_hybD19_main :
      ∀ (_h0 : (1117702459748053772651 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1043987 - 1)),
      (∀ t, 1043987 ≤ t → t ≤ 1063516 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117705252442077445779 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1063516))
    (h_hybD20_main :
      ∀ (_h0 : (1117705252442077445779 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1063517 - 1)),
      (∀ t, 1063517 ≤ t → t ≤ 1082261 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117698101133180235939 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1082261))
    (h_hybD21_main :
      ∀ (_h0 : (1117698101133180235939 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1082262 - 1)),
      (∀ t, 1082262 ≤ t → t ≤ 1101799 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719988419852982152 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1101799))
    (h_hybD22_main :
      ∀ (_h0 : (1117719988419852982152 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1101800 - 1)),
      (∀ t, 1101800 ≤ t → t ≤ 1119845 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1119845))
    (h_hybD23_main :
      ∀ (_h0 : (1117719645891485751102 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1119846 - 1)),
      (∀ t, 1119846 ≤ t → t ≤ 1138973 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1138973))
    (h_hybD24_main :
      ∀ (_h0 : (1117714938528817480202 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1138974 - 1)),
      (∀ t, 1138974 ≤ t → t ≤ 1158114 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1158114))
    (h_hybD25_main :
      ∀ (_h0 : (1117718918121606181778 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1158115 - 1)),
      (∀ t, 1158115 ≤ t → t ≤ 1175635 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1175635))
    (h_hybD26_main :
      ∀ (_h0 : (1117722261168650338239 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1175636 - 1)),
      (∀ t, 1175636 ≤ t → t ≤ 1193394 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1193394))
    (h_hybD27_main :
      ∀ (_h0 : (1117728747066861481847 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1193395 - 1)),
      (∀ t, 1193395 ≤ t → t ≤ 1212305 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1212305))
    (h_hybD28_main :
      ∀ (_h0 : (1117724289963404829477 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1212306 - 1)),
      (∀ t, 1212306 ≤ t → t ≤ 1231325 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1231325))
    (h_hybD29_main :
      ∀ (_h0 : (1117727561217672959613 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1231326 - 1)),
      (∀ t, 1231326 ≤ t → t ≤ 1250667 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1250667))
    (h_hybD30_main :
      ∀ (_h0 : (1117696620525661499643 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1250668 - 1)),
      (∀ t, 1250668 ≤ t → t ≤ 1268221 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1268221))
    (h_hybD31_main :
      ∀ (_h0 : (1117703594940674296346 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1268222 - 1)),
      (∀ t, 1268222 ≤ t → t ≤ 1287425 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1287425))
    (h_hybD32_main :
      ∀ (_h0 : (1117696359393523035568 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1287426 - 1)),
      (∀ t, 1287426 ≤ t → t ≤ 1306253 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1306253))
    (h_hybD33_main :
      ∀ (_h0 : (1117699569652338814551 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1306254 - 1)),
      (∀ t, 1306254 ≤ t → t ≤ 1325921 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1325921))
    (h_hybD34_main :
      ∀ (_h0 : (1117701364406191623196 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1325922 - 1)),
      (∀ t, 1325922 ≤ t → t ≤ 1344804 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1344804))
    (h_hybD35_main :
      ∀ (_h0 : (1117722539664975267990 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1344805 - 1)),
      (∀ t, 1344805 ≤ t → t ≤ 1364657 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1364657))
    (h_hybD36_main :
      ∀ (_h0 : (1117717951978442672532 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1364658 - 1)),
      (∀ t, 1364658 ≤ t → t ≤ 1383784 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1383784))
    (h_hybD37_main :
      ∀ (_h0 : (1117717090418133429682 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1383785 - 1)),
      (∀ t, 1383785 ≤ t → t ≤ 1403772 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1403772))
    (h_hybD38_main :
      ∀ (_h0 : (1117704497206679539216 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1403773 - 1)),
      (∀ t, 1403773 ≤ t → t ≤ 1423377 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1423377))
    (h_hybD39_main :
      ∀ (_h0 : (1117719089312169665347 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1423378 - 1)),
      (∀ t, 1423378 ≤ t → t ≤ 1442261 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1442261))
    (h_hybD40_main :
      ∀ (_h0 : (1117707914364333782434 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1442262 - 1)),
      (∀ t, 1442262 ≤ t → t ≤ 1461341 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1461341))
    (h_hybD41_main :
      ∀ (_h0 : (1117717063819923574595 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1461342 - 1)),
      (∀ t, 1461342 ≤ t → t ≤ 1478957 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1478957))
    (h_hybD42_main :
      ∀ (_h0 : (1117723649345277275117 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1478958 - 1)),
      (∀ t, 1478958 ≤ t → t ≤ 1495603 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1495603))
    (h_hybD43_main :
      ∀ (_h0 : (1117738647588610009912 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1495604 - 1)),
      (∀ t, 1495604 ≤ t → t ≤ 1514534 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1514534))
    (h_hybD44_main :
      ∀ (_h0 : (1117732098336415134049 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1514535 - 1)),
      (∀ t, 1514535 ≤ t → t ≤ 1534147 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1534147))
    (h_hybD45_main :
      ∀ (_h0 : (1117735082020044165253 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1534148 - 1)),
      (∀ t, 1534148 ≤ t → t ≤ 1551317 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1551317))
    (h_hybD46_main :
      ∀ (_h0 : (1117722623099262782917 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1551318 - 1)),
      (∀ t, 1551318 ≤ t → t ≤ 1568979 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1568979))
    (h_hybD47_main :
      ∀ (_h0 : (1117716177012021047781 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1568980 - 1)),
      (∀ t, 1568980 ≤ t → t ≤ 1587584 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1587584))
    (h_hybD48_main :
      ∀ (_h0 : (1117704236311367767454 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1587585 - 1)),
      (∀ t, 1587585 ≤ t → t ≤ 1606293 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1606293))
    (h_hybD49_main :
      ∀ (_h0 : (1117713907597640063583 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1606294 - 1)),
      (∀ t, 1606294 ≤ t → t ≤ 1623485 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1623485))
    (h_hybD50_main :
      ∀ (_h0 : (1117718060792330650799 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1623486 - 1)),
      (∀ t, 1623486 ≤ t → t ≤ 1640621 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1640621))
    (h_hybD51_main :
      ∀ (_h0 : (1117728032492614358696 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1640622 - 1)),
      (∀ t, 1640622 ≤ t → t ≤ 1659905 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1659905))
    (h_hybD52_main :
      ∀ (_h0 : (1117727796554680223622 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1659906 - 1)),
      (∀ t, 1659906 ≤ t → t ≤ 1677651 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1677651))
    (h_hybD53_main :
      ∀ (_h0 : (1117719192540969064511 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1677652 - 1)),
      (∀ t, 1677652 ≤ t → t ≤ 1696174 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1696174))
    (h_hybD54_main :
      ∀ (_h0 : (1117707685911251385002 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1696175 - 1)),
      (∀ t, 1696175 ≤ t → t ≤ 1714324 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1714324))
    (h_hybD55_main :
      ∀ (_h0 : (1117705469341604751301 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1714325 - 1)),
      (∀ t, 1714325 ≤ t → t ≤ 1733717 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1733717))
    (h_hybD56_main :
      ∀ (_h0 : (1117719753328975792892 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1733718 - 1)),
      (∀ t, 1733718 ≤ t → t ≤ 1753299 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1753299))
    (h_hybD57_main :
      ∀ (_h0 : (1117716852327976484305 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1753300 - 1)),
      (∀ t, 1753300 ≤ t → t ≤ 1773005 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1773005))
    (h_hybD58_main :
      ∀ (_h0 : (1117725602251877162386 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1773006 - 1)),
      (∀ t, 1773006 ≤ t → t ≤ 1791941 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117703878936323794761 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1791941))
    (h_hybD59_main :
      ∀ (_h0 : (1117703878936323794761 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1791942 - 1)),
      (∀ t, 1791942 ≤ t → t ≤ 1811921 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117710564364787607033 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1811921))
    (h_hybD60_main :
      ∀ (_h0 : (1117710564364787607033 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1811922 - 1)),
      (∀ t, 1811922 ≤ t → t ≤ 1829678 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1829678))
    (h_hybD61_main :
      ∀ (_h0 : (1117707718349467644743 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1829679 - 1)),
      (∀ t, 1829679 ≤ t → t ≤ 1848497 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1848497))
    (h_hybD62_main :
      ∀ (_h0 : (1117698987210404801548 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1848498 - 1)),
      (∀ t, 1848498 ≤ t → t ≤ 1867189 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1867189))
    (h_hybD63_main :
      ∀ (_h0 : (1117720481623232214487 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1867190 - 1)),
      (∀ t, 1867190 ≤ t → t ≤ 1886297 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1886297))
    (h_hybD64_main :
      ∀ (_h0 : (1117722735358856795131 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1886298 - 1)),
      (∀ t, 1886298 ≤ t → t ≤ 1904773 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1904773))
    (h_hybD65_main :
      ∀ (_h0 : (1117722063405215905937 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1904774 - 1)),
      (∀ t, 1904774 ≤ t → t ≤ 1924665 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1924665))
    (h_hybD66_main :
      ∀ (_h0 : (1117708993267299710204 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1924666 - 1)),
      (∀ t, 1924666 ≤ t → t ≤ 1942027 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1942027))
    (h_hybD67_main :
      ∀ (_h0 : (1117713178779817647734 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 (1942028 - 1)),
      (∀ t, 1942028 ≤ t → t ≤ 1950000 → 1 ≤ rcF 6 420 W4b 1 t) ∧
    ((1117717903900537644748 : ℚ) ≤ (SC : ℚ) * 1000000 * rcF 6 420 (wRow W4b) 1 1950000))
    (h_win4b_p1 :
      ∀ (_hrow : ∀ t : ℕ, 1950000 ≤ t → (9927319 / 10000000 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t),
      ∀ t : ℕ, 1950000 ≤ t → t < 4160934 → 1 ≤ rcF 6 420 W4b 1 t)
    (h_win4b_p2 :
      ∀ (_hrow : ∀ t : ℕ, 1950000 ≤ t → (9927319 / 10000000 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t),
      ∀ t : ℕ, 4160934 ≤ t → t < 12000000 → 1 ≤ rcF 6 420 W4b 1 t)
    (h_win4b_p3 :
      ∀ (_hrow : ∀ t : ℕ, 1950000 ≤ t → (9927319 / 10000000 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t),
      ∀ t : ℕ, 12000000 ≤ t → t < 21841374 → 1 ≤ rcF 6 420 W4b 1 t)
    (h_win4b_p4 :
      ∀ (_hrow : ∀ t : ℕ, 1950000 ≤ t → (9927319 / 10000000 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t),
      ∀ t : ℕ, 21841374 ≤ t → t < 40300001 → 1 ≤ rcF 6 420 W4b 1 t)
    (h_hrow4b :
      ∀ t : ℕ, 1950000 ≤ t → (9927319 / 10 ^ 7 : ℚ) - (3194 / 10 : ℚ) / t - (600000 : ℚ) / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t) :
    ∀ t : ℕ, 6 ≤ t → t ≤ 40300000 → 1 ≤ rcF 6 420 W4b 1 t := by
  have jA := joinA h_hybA1_end h_hybA2_end h_hybA3_end h_hybA4_end
  have jB := joinB h_hybB1_end h_hybB2_end h_hybB3_end h_hybB4_end h_hybB5_end h_hybB6_end
  have jC := joinC h_hybC1_end h_hybC2_end h_hybC3_end h_hybC4_end h_hybC5_end
  have jD := joinD h_hybD1_main h_hybD2_main h_hybD3_main h_hybD4_main h_hybD5_main h_hybD6_main h_hybD7_main h_hybD8_main h_hybD9_main h_hybD10_main h_hybD11_main h_hybD12_main h_hybD13_main h_hybD14_main h_hybD15_main h_hybD16_main h_hybD17_main h_hybD18_main h_hybD19_main h_hybD20_main h_hybD21_main h_hybD22_main h_hybD23_main h_hybD24_main h_hybD25_main h_hybD26_main h_hybD27_main h_hybD28_main h_hybD29_main h_hybD30_main h_hybD31_main h_hybD32_main h_hybD33_main h_hybD34_main h_hybD35_main h_hybD36_main h_hybD37_main h_hybD38_main h_hybD39_main h_hybD40_main h_hybD41_main h_hybD42_main h_hybD43_main h_hybD44_main h_hybD45_main h_hybD46_main h_hybD47_main h_hybD48_main h_hybD49_main h_hybD50_main h_hybD51_main h_hybD52_main h_hybD53_main h_hybD54_main h_hybD55_main h_hybD56_main h_hybD57_main h_hybD58_main h_hybD59_main h_hybD60_main h_hybD61_main h_hybD62_main h_hybD63_main h_hybD64_main h_hybD65_main h_hybD66_main h_hybD67_main
  have hrow : ∀ t : ℕ, 1950000 ≤ t →
      (9927319 / 10000000 : ℚ) - 3194 / 10 / t - 600000 / (t : ℚ) ^ 2 ≤ rcF 6 420 (wRow W4b) 1 t := by
    intro t ht
    have h := h_hrow4b t ht
    have e : (9927319 / 10 ^ 7 : ℚ) = 9927319 / 10000000 := by norm_num
    rw [e] at h
    exact h
  have wp1 := h_win4b_p1 hrow
  have wp2 := h_win4b_p2 hrow
  have wp3 := h_win4b_p3 hrow
  have wp4 := h_win4b_p4 hrow
  have jAB := join0 rfl jA jB
  have jABC := join0 rfl jAB jC
  have jABCD := join0 rfl jABC jD
  intro t h6 ht
  have hc := jABCD.1
  by_cases h1 : t ≤ 1950000
  · exact hc t h6 h1
  · by_cases h2 : t < 4160934
    · exact wp1 t (by omega) h2
    · by_cases h3 : t < 12000000
      · exact wp2 t (by omega) h3
      · by_cases h4 : t < 21841374
        · exact wp3 t (by omega) h4
        · exact wp4 t (by omega) (by omega)

end R5SmallJoin

/-- `SmallStmt` (R5Sharp4bEps): `1 ≤ rcF 6 420 W4b 1 t` for 6 ≤ t ≤ 40300000, from the 82 hyb root theorems, the 4 window scans and `hrow4b`. -/
theorem small_join_all : SmallStmt :=
  R5SmallJoin.small_join
    hybA1_end hybA2_end hybA3_end hybA4_end hybB1_end hybB2_end
    hybB3_end hybB4_end hybB5_end hybB6_end hybC1_end hybC2_end
    hybC3_end hybC4_end hybC5_end hybD1_main hybD2_main hybD3_main
    hybD4_main hybD5_main hybD6_main hybD7_main hybD8_main hybD9_main
    hybD10_main hybD11_main hybD12_main hybD13_main hybD14_main hybD15_main
    hybD16_main hybD17_main hybD18_main hybD19_main hybD20_main hybD21_main
    hybD22_main hybD23_main hybD24_main hybD25_main hybD26_main hybD27_main
    hybD28_main hybD29_main hybD30_main hybD31_main hybD32_main hybD33_main
    hybD34_main hybD35_main hybD36_main hybD37_main hybD38_main hybD39_main
    hybD40_main hybD41_main hybD42_main hybD43_main hybD44_main hybD45_main
    hybD46_main hybD47_main hybD48_main hybD49_main hybD50_main hybD51_main
    hybD52_main hybD53_main hybD54_main hybD55_main hybD56_main hybD57_main
    hybD58_main hybD59_main hybD60_main hybD61_main hybD62_main hybD63_main
    hybD64_main hybD65_main hybD66_main hybD67_main (fun _ => win4b_p1) (fun _ => win4b_p2)
    (fun _ => win4b_p3) (fun _ => win4b_p4) hrow4b
