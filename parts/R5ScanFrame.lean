import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import parts.R5Rc

/-!
# R5ScanFrame (task t86), module `parts.r5sf.R5ScanFrame`   imports only `parts.r5.R5Rc` (+ Mathlib)

ONE scan frame for tables 1/3 (K = 100000), 2 (K = 10000), 4b (K = 1000000); scale S with S * K = 10^17 (table 3: S = 10^12, table 2:
S = 10^13, table 4b: S = 10^11).  EVERY name is in namespace `R5SF` (R5T1Frame has root `Fn Phi posT scan BIG IDX Wq`): a module may import both
(tested: R5SFBothTest.lean).  Parameters: `K S : ℕ` (explicit, first), weight `W : ℕ → ℕ → ℕ`, list of ends `E`, `lo`.  6 and 420 stay fixed.
Contents: Fn Fn_ext Phi Fn_succ lsumT posT negT stepV ceil_ge floor_le term_bound lsum_bound stepV_sound scan scan_sound (hK : 0 < K),
Cov cov_start cov_step loC cov_one, and the shared divisor scan of t72: filtT lsumT_filtT stepH stepH_eq mapStep allLe allLe_spec scanAll
CovAll mapStep_ok forall2_lo covAll_mem forall2_imp_mem covAll_step covAll_start.  Texts from covt3r/Cov3A.lean and divscan/DivScanPilot.lean.
INSTRUCTION FOR THE PACKAGE TASKS (tables 2, 3, 4b, Row4b rows): import `parts.r5sf.R5ScanFrame` and keep ONLY the table data (table, BIG, IDX,
Wq, ends, W) and the few facts (Wq_lo = hlo, Wq_step = hE, ends_nodup, rcF_eq_Fn); put the data names in a namespace or give them the table in the
name (BIG3, Wq3 ...).  Old statements stay as `abbrev` of the general ones, e.g. `abbrev Cov (d M V : ℕ) : Prop := R5SF.Cov 100000 1000000000000 Wq lo1 d M V`
and in blocks `R5SF.scan 1000000000000 Wq ends lo1 d n N V` (see R5SFLeafTest.lean, which is parts/covt3p/Scan3D5.lean in this form).
`cov_step` takes `hK : 0 < K` (by norm_num).
Check of this module: leanlib_check cannot resolve `import parts.r5.R5Rc`; checked with `lean --root=/work/build/tree -o` (as t77): exit 0, no sorry,
1.1 s, 2.0 GB.  The same text with R5Rc pasted in front passes leanlib_check (exit=0).
LEAF GUARD (table 3, d = 5, scan t <= 9999, 7 `decide +kernel` blocks), back to back, same box: OLD Scan3D5 44.1 s / 44.1 s wall, 4.08-4.10 GB;
NEW general frame (K, S literal arguments of R5SF.scan, no specialization) 38.8-40.3 s wall, 4.07 GB.  NOT slower (-10 %), same RSS.
DECISION: tables 3, 4b, 2 use the general frame with K and S as literal arguments (no fixed-number copy needed).
NAT FORM of iRun/eNum (point 6): a draft (nRun with pairs (X,Y) for s = X - Y, max/min by cross-addition, eTermN, eNumN, spec lemma `nRun_spec` PROVED
and `iRun_le`) was written but the last two equalities (`eTermN_eq`, `eNumN_eq`) hit `maximum recursion depth` and the timing of eNum d <= B (Int vs Nat) was NOT
measured: not in the frame.  Open for a later task.
-/

namespace R5SF

variable (K S : ℕ)

def Fn (W : ℕ → ℕ → ℕ) (d t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (t / 6), (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (K * ((j + 1 : ℕ) : ℚ))

theorem Fn_nonneg (W : ℕ → ℕ → ℕ) (d t : ℕ) : 0 ≤ Fn K W d t := by
  unfold Fn
  apply Finset.sum_nonneg
  intro j _
  positivity

theorem Fn_ext (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0) (d t N : ℕ)
    (hN : t / 6 ≤ N) :
    Fn K W d t = ∑ j ∈ Finset.range N,
      (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (K * ((j + 1 : ℕ) : ℚ)) := by
  unfold Fn
  apply Finset.sum_subset (Finset.range_subset_range.2 hN)
  intro j _ hj
  rw [Finset.mem_range] at hj
  have h6 : t / (j + 1) < 6 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  rw [hlo _ (Nat.gcd_dvd_right _ _) _ h6]; simp

/-- the jump of `F` at `N`, one divisor `m` of `N` (`s = N / m` is the step end). -/
def Phi (W : ℕ → ℕ → ℕ) (d N m : ℕ) : ℚ :=
  ((W (Nat.gcd (m * d) 420) (N / m) : ℚ) - (W (Nat.gcd (m * d) 420) (N / m - 1) : ℚ)) / (K * (m : ℚ))

theorem Fn_succ (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (d t : ℕ) :
    Fn K W d (t + 1) = Fn K W d t +
      (E.map (fun h => if h ∣ (t + 1) then Phi K W d (t + 1) ((t + 1) / h) else 0)).sum := by
  rw [Fn_ext K W hlo d (t + 1) (t + 1) (Nat.div_le_self _ _), Fn_ext K W hlo d t (t + 1) (by omega)]
  have step1 : ∀ j ∈ Finset.range (t + 1),
      (W (Nat.gcd ((j + 1) * d) 420) ((t + 1) / (j + 1)) : ℚ) / (K * ((j + 1 : ℕ) : ℚ)) =
      (W (Nat.gcd ((j + 1) * d) 420) (t / (j + 1)) : ℚ) / (K * ((j + 1 : ℕ) : ℚ)) +
        (if (j + 1) ∣ (t + 1) then Phi K W d (t + 1) (j + 1) else 0) := by
    intro j _
    have hs : (t + 1) / (j + 1) = t / (j + 1) + if (j + 1) ∣ t + 1 then 1 else 0 := Nat.succ_div
    by_cases hdv : (j + 1) ∣ t + 1
    · rw [if_pos hdv] at hs ⊢
      rw [hs]
      unfold Phi
      rw [hs, Nat.add_sub_cancel]
      ring
    · rw [if_neg hdv] at hs ⊢
      rw [hs]; simp
  rw [Finset.sum_congr rfl step1, Finset.sum_add_distrib]
  congr 1
  have hN0 : t + 1 ≠ 0 := by omega
  have e1 : ∑ j ∈ Finset.range (t + 1), (if (j + 1) ∣ (t + 1) then Phi K W d (t + 1) (j + 1) else 0)
      = ∑ m ∈ (t + 1).divisors, Phi K W d (t + 1) m := by
    rw [← Nat.filter_dvd_eq_divisors hN0, Finset.sum_filter,
      Finset.sum_range_succ' (fun a => if a ∣ t + 1 then Phi K W d (t + 1) a else 0) (t + 1)]
    simp
  rw [e1, ← Nat.sum_div_divisors (t + 1) (Phi K W d (t + 1))]
  have e3 : ∑ h ∈ (t + 1).divisors, Phi K W d (t + 1) ((t + 1) / h) =
      ∑ h ∈ E.toFinset.filter (fun h => h ∣ t + 1), Phi K W d (t + 1) ((t + 1) / h) := by
    symm
    apply Finset.sum_subset
    · intro h hh
      rw [Finset.mem_filter, List.mem_toFinset] at hh
      rw [Nat.mem_divisors]
      exact ⟨hh.2, hN0⟩
    · intro h hh hnot
      rw [Nat.mem_divisors] at hh
      have hdv := hh.1
      have hhpos : 0 < h := Nat.pos_of_dvd_of_pos hdv (by omega)
      have hdd : (t + 1) / ((t + 1) / h) = h := Nat.div_div_self hdv hN0
      unfold Phi
      rw [hdd]
      have hg : Nat.gcd ((t + 1) / h * d) 420 ∣ 420 := Nat.gcd_dvd_right _ _
      have hnE : h ∉ E := fun hm => hnot (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, hdv⟩)
      by_cases h6 : h < 6
      · rw [hlo _ hg _ h6, hlo _ hg _ (by omega)]; simp
      · rw [hE _ hg h (by omega) hnE]; simp
  rw [e3, Finset.sum_filter, List.sum_toFinset _ hnd]

/-- `lsumT f l = ∑ f over l`, written with the recursor (fast in the kernel). -/
noncomputable def lsumT (f : ℕ → ℕ) (l : List ℕ) : ℕ := List.rec 0 (fun h _ ih => ih + f h) l

def posT (W : ℕ → ℕ → ℕ) (d N h : ℕ) : ℕ :=
  if N % h = 0 then W (Nat.gcd ((N / h) * d) 420) h * S / (N / h) else 0

def negT (W : ℕ → ℕ → ℕ) (d N h : ℕ) : ℕ :=
  if N % h = 0 then
    (W (Nat.gcd ((N / h) * d) 420) (h - 1) * S + (N / h - 1)) / (N / h)
  else 0

noncomputable def stepV (W : ℕ → ℕ → ℕ) (E : List ℕ) (d N V : ℕ) : ℕ :=
  V + lsumT (posT S W d N) E - lsumT (negT S W d N) E

theorem ceil_ge (x m : ℕ) (hm : 0 < m) : (x : ℚ) / m ≤ (((x + (m - 1)) / m : ℕ) : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hm)]
  have h1 := Nat.div_add_mod (x + (m - 1)) m
  have h2 := Nat.mod_lt (x + (m - 1)) hm
  generalize (x + (m - 1)) / m = c at *
  generalize (x + (m - 1)) % m = r at *
  have : x ≤ c * m := by
    have : m * c = c * m := mul_comm _ _
    omega
  exact_mod_cast this

theorem floor_le (a m : ℕ) (hm : 0 < m) : ((a / m : ℕ) : ℚ) ≤ (a : ℚ) / m := by
  rw [le_div_iff₀ (by exact_mod_cast hm)]
  exact_mod_cast Nat.div_mul_le_self a m

theorem term_bound (hK : 0 < K) (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hN : 0 < N) :
    (posT S W d N h : ℚ) - (negT S W d N h : ℚ) ≤
      (S : ℚ) * K * (if h ∣ N then Phi K W d N (N / h) else 0) := by
  by_cases hdv : h ∣ N
  · have hmod : N % h = 0 := Nat.mod_eq_zero_of_dvd hdv
    have hh0 : 0 < h := Nat.pos_of_dvd_of_pos hdv hN
    have hm : 0 < N / h := Nat.div_pos (Nat.le_of_dvd hN hdv) hh0
    have hdd : N / (N / h) = h := Nat.div_div_self hdv (by omega)
    rw [if_pos hdv]
    unfold Phi posT negT
    rw [if_pos hmod, if_pos hmod, hdd]
    have hKq : (0 : ℚ) < K := by exact_mod_cast hK
    set g := Nat.gcd ((N / h) * d) 420
    set m := N / h
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have p1 : ((W g h * S / m : ℕ) : ℚ) ≤ (W g h : ℚ) * S / m := by
      have := floor_le (W g h * S) m hm
      push_cast at this
      exact this
    have p2 := ceil_ge (W g (h - 1) * S) m hm
    push_cast at p2
    have e : (S : ℚ) * K * (((W g h : ℚ) - (W g (h - 1) : ℚ)) / (K * (m : ℚ))) =
        (W g h : ℚ) * S / m - (W g (h - 1) : ℚ) * S / m := by
      field_simp
    rw [e]
    linarith
  · have hmod : ¬ N % h = 0 := fun h' => hdv (Nat.dvd_of_mod_eq_zero h')
    rw [if_neg hdv]
    unfold posT negT
    rw [if_neg hmod, if_neg hmod]
    simp

theorem lsum_bound (hK : 0 < K) (W : ℕ → ℕ → ℕ) (d N : ℕ) (hN : 0 < N) (E : List ℕ) :
    (lsumT (posT S W d N) E : ℚ) - (lsumT (negT S W d N) E : ℚ) ≤
      (S : ℚ) * K * (E.map (fun h => if h ∣ N then Phi K W d N (N / h) else 0)).sum := by
  induction E with
  | nil => simp [lsumT]
  | cons h E ih =>
    have e1 : lsumT (posT S W d N) (h :: E) = lsumT (posT S W d N) E + posT S W d N h := rfl
    have e2 : lsumT (negT S W d N) (h :: E) = lsumT (negT S W d N) E + negT S W d N h := rfl
    rw [e1, e2, List.map_cons, List.sum_cons]
    have := term_bound K S hK W d N h hN
    push_cast
    linarith

theorem stepV_sound (hK : 0 < K) (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (d M V : ℕ)
    (hV : (V : ℚ) ≤ (S : ℚ) * K * Fn K W d M) :
    (stepV S W E d (M + 1) V : ℚ) ≤ (S : ℚ) * K * Fn K W d (M + 1) := by
  have key : (S : ℚ) * K * Fn K W d (M + 1) = (S : ℚ) * K * Fn K W d M +
      (S : ℚ) * K * (E.map (fun h => if h ∣ (M + 1) then
        Phi K W d (M + 1) ((M + 1) / h) else 0)).sum := by
    rw [Fn_succ K W E hnd hlo hE d M]; ring
  have hsum := lsum_bound K S hK W d (M + 1) (by omega) E
  have hnn := Fn_nonneg K W d (M + 1)
  unfold stepV
  by_cases hle : lsumT (negT S W d (M + 1)) E ≤ V + lsumT (posT S W d (M + 1)) E
  · rw [Nat.cast_sub hle, Nat.cast_add]
    linarith
  · have : V + lsumT (posT S W d (M + 1)) E - lsumT (negT S W d (M + 1)) E = 0 := by omega
    have h0 : (0 : ℚ) ≤ (S : ℚ) * K * Fn K W d (M + 1) := mul_nonneg (by positivity) hnn
    rw [this]; simp; linarith

noncomputable def scan (S : ℕ) (W : ℕ → ℕ → ℕ) (E : List ℕ) (lo : ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, V => some V
  | k + 1, N, V =>
    let V' := stepV S W E d N V
    if lo N ≤ V' then scan S W E lo d k (N + 1) V' else none

theorem scan_sound (hK : 0 < K) (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (lo : ℕ → ℕ) (d : ℕ) :
    ∀ k M V V', scan S W E lo d k (M + 1) V = some V' → (V : ℚ) ≤ (S : ℚ) * K * Fn K W d M →
      (V' : ℚ) ≤ (S : ℚ) * K * Fn K W d (M + k) ∧
      ∀ N, M < N → N ≤ M + k → (lo N : ℚ) ≤ (S : ℚ) * K * Fn K W d N := by
  intro k
  induction k with
  | zero =>
    intro M V V' h hV
    simp only [scan] at h
    cases h
    exact ⟨by simpa using hV, fun N h1 h2 => by omega⟩
  | succ k ih =>
    intro M V V' h hV
    simp only [scan] at h
    split at h
    · rename_i hle
      have hs := stepV_sound K S hK W E hnd hlo hE d M V hV
      obtain ⟨h1, h2⟩ := ih (M + 1) _ V' h hs
      refine ⟨by rw [show M + (k + 1) = M + 1 + k by omega]; exact h1, ?_⟩
      intro N hN1 hN2
      by_cases hN : N = M + 1
      · subst hN
        exact le_trans (by exact_mod_cast hle) hs
      · exact h2 N (by omega) (by omega)
    · cases h


/-! ## Chain of scan blocks -/

/-- `V` is a sound lower bound (unit `1/(S*K)`) for `F_d(M)`, and `lo N ≤ S*K*F_d(N)` for `6 ≤ N ≤ M`. -/
def Cov (W : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (d M V : ℕ) : Prop :=
  (V : ℚ) ≤ (S : ℚ) * K * Fn K W d M ∧
    ∀ N, 6 ≤ N → N ≤ M → (lo N : ℚ) ≤ (S : ℚ) * K * Fn K W d N

theorem cov_start (W : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (d : ℕ) : Cov K S W lo d 5 0 := by
  refine ⟨?_, fun N h1 h2 => by omega⟩
  have := Fn_nonneg K W d 5
  push_cast
  have h0 : (0 : ℚ) ≤ (S : ℚ) * K := by positivity
  nlinarith

theorem cov_step (hK : 0 < K) (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (lo : ℕ → ℕ)
    (d M V n V' : ℕ) (h : Cov K S W lo d M V) (hs : scan S W E lo d n (M + 1) V = some V') :
    Cov K S W lo d (M + n) V' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, c⟩ := scan_sound K S hK W E hnd hlo hE lo d n M V V' hs h1
  refine ⟨v, fun N hN1 hN2 => ?_⟩
  by_cases hN : N ≤ M
  · exact h2 N hN1 hN
  · exact c N (by omega) hN2

/-- the constant `lo`: every `N` must reach `c` (tables: `c = S * K`, i.e. `F ≥ 1`) -/
def loC (c : ℕ) (_N : ℕ) : ℕ := c

/-- from `Cov` to the claim `1 ≤ F` when `c = S * K` -/
theorem cov_one (W : ℕ → ℕ → ℕ) (hK : 0 < K) (hS : 0 < S) (d M V : ℕ) (h : Cov K S W (loC (S * K)) d M V)
    (t : ℕ) (h1 : 6 ≤ t) (h2 : t ≤ M) : 1 ≤ Fn K W d t := by
  have := h.2 t h1 h2
  unfold loC at this
  push_cast at this
  have hp : (0 : ℚ) < (S : ℚ) * K := by positivity
  by_contra hc
  have hc := not_le.mp hc
  nlinarith
/-! ## The shared scan -/

/-- the hits: the `h ∈ E` with `h ∣ N` -/
noncomputable def filtT (N : ℕ) (l : List ℕ) : List ℕ :=
  List.rec [] (fun h _ ih => if N % h = 0 then h :: ih else ih) l

theorem lsumT_filtT (f : ℕ → ℕ) (N : ℕ) (hf : ∀ h, ¬ N % h = 0 → f h = 0) (E : List ℕ) :
    lsumT f (filtT N E) = lsumT f E := by
  induction E with
  | nil => rfl
  | cons h E ih =>
    have e1 : filtT N (h :: E) = if N % h = 0 then h :: filtT N E else filtT N E := rfl
    have e2 : lsumT f (h :: E) = lsumT f E + f h := rfl
    rw [e1, e2, ← ih]
    by_cases hm : N % h = 0
    · rw [if_pos hm]; rfl
    · rw [if_neg hm, hf h hm]; rfl

noncomputable def stepH (W : ℕ → ℕ → ℕ) (H : List ℕ) (d N V : ℕ) : ℕ :=
  V + lsumT (posT S W d N) H - lsumT (negT S W d N) H

theorem stepH_eq (W : ℕ → ℕ → ℕ) (E : List ℕ) (d N V : ℕ) :
    stepH S W (filtT N E) d N V = stepV S W E d N V := by
  unfold stepH stepV
  rw [lsumT_filtT _ N (fun h hm => by unfold posT; rw [if_neg hm]) E,
    lsumT_filtT _ N (fun h hm => by unfold negT; rw [if_neg hm]) E]

/-- one step for the whole list of divisors (the hits `H` are an argument: computed once) -/
noncomputable def mapStep (S : ℕ) (W : ℕ → ℕ → ℕ) (H : List ℕ) (N : ℕ) : List ℕ → List ℕ → List ℕ
  | d :: ds, V :: Vs => stepH S W H d N V :: mapStep S W H N ds Vs
  | _, _ => []

def allLe (x : ℕ) : List ℕ → Bool
  | [] => true
  | V :: Vs => Nat.ble x V && allLe x Vs

theorem allLe_spec (x : ℕ) : ∀ Vs : List ℕ, allLe x Vs = true → ∀ V ∈ Vs, x ≤ V := by
  intro Vs
  induction Vs with
  | nil => intro _ V hV; simp at hV
  | cons W Vs ih =>
    intro h V hV
    simp only [allLe, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.1 hV with rfl | hV
    · exact h.1
    · exact ih h.2 V hV

noncomputable def scanAll (S : ℕ) (W : ℕ → ℕ → ℕ) (E : List ℕ) (lo : ℕ → ℕ) (ds : List ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, Vs => some Vs
  | k + 1, N, Vs =>
    let Vs' := mapStep S W (filtT N E) N ds Vs
    if allLe (lo N) Vs' = true then scanAll S W E lo ds k (N + 1) Vs' else none

def CovAll (W : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) (ds : List ℕ) (M : ℕ) (Vs : List ℕ) : Prop :=
  List.Forall₂ (fun d V => Cov K S W lo d M V) ds Vs

theorem mapStep_ok (hK : 0 < K) (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (M : ℕ) : ∀ ds Vs : List ℕ,
    List.Forall₂ (fun (d V : ℕ) => (V : ℚ) ≤ (S : ℚ) * K * Fn K W d M) ds Vs →
    List.Forall₂ (fun (d V : ℕ) => (V : ℚ) ≤ (S : ℚ) * K * Fn K W d (M + 1)) ds
      (mapStep S W (filtT (M + 1) E) (M + 1) ds Vs) := by
  intro ds Vs h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    refine List.Forall₂.cons ?_ ih
    rw [stepH_eq]
    exact stepV_sound K S hK W E hnd hlo hE _ M _ hab

theorem forall2_lo (x : ℕ) : ∀ (ds Vs : List ℕ) (R : ℕ → ℕ → Prop), List.Forall₂ R ds Vs →
    (∀ V ∈ Vs, x ≤ V) → List.Forall₂ (fun d V => R d V ∧ x ≤ V) ds Vs := by
  intro ds Vs R h
  induction h with
  | nil => intro _; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro hx
    exact List.Forall₂.cons ⟨hab, hx _ (List.mem_cons_self ..)⟩
      (ih (fun V hV => hx V (List.mem_cons_of_mem _ hV)))

theorem covAll_mem {W : ℕ → ℕ → ℕ} {lo : ℕ → ℕ} {ds Vs : List ℕ} {M : ℕ} (h : CovAll K S W lo ds M Vs)
    (d : ℕ) (hd : d ∈ ds) : ∃ V, Cov K S W lo d M V := by
  unfold CovAll at h
  induction h with
  | nil => simp at hd
  | cons hab _ ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨_, hab⟩
    · exact ih hd

theorem forall2_imp_mem {R S : ℕ → ℕ → Prop} : ∀ ds Vs : List ℕ, List.Forall₂ R ds Vs →
    (∀ d ∈ ds, ∀ V, R d V → S d V) → List.Forall₂ S ds Vs := by
  intro ds Vs h
  induction h with
  | nil => intro _; exact List.Forall₂.nil
  | cons hab _ ih =>
    intro hx
    exact List.Forall₂.cons (hx _ (List.mem_cons_self ..) _ hab)
      (ih (fun d hd V hV => hx d (List.mem_cons_of_mem _ hd) V hV))

theorem covAll_step (hK : 0 < K) (W : ℕ → ℕ → ℕ) (E : List ℕ) (hnd : E.Nodup)
    (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ E → W g s = W g (s - 1)) (lo : ℕ → ℕ)
    (ds : List ℕ) (M n : ℕ) : ∀ Vs Vs' : List ℕ, CovAll K S W lo ds M Vs →
    scanAll S W E lo ds n (M + 1) Vs = some Vs' → CovAll K S W lo ds (M + n) Vs' := by
  induction n generalizing M with
  | zero =>
    intro Vs Vs' h hs
    simp only [scanAll, Option.some.injEq] at hs
    subst hs
    exact h
  | succ n ih =>
    intro Vs Vs' h hs
    simp only [scanAll] at hs
    split at hs
    · rename_i hle
      have hub := mapStep_ok K S hK W E hnd hlo hE M ds Vs (List.Forall₂.imp (fun _ _ hh => hh.1) h)
      have hlo' := forall2_lo _ _ _ _ hub (allLe_spec _ _ hle)
      have hold : ∀ d ∈ ds, ∀ N, 6 ≤ N → N ≤ M → (lo N : ℚ) ≤ (S : ℚ) * K * Fn K W d N := by
        intro d hd
        obtain ⟨V, hV⟩ := covAll_mem K S h d hd
        exact hV.2
      have h1 : CovAll K S W lo ds (M + 1) (mapStep S W (filtT (M + 1) E) (M + 1) ds Vs) := by
        refine forall2_imp_mem _ _ hlo' ?_
        intro d hd V hh
        refine ⟨hh.1, fun N hN1 hN2 => ?_⟩
        by_cases hN : N ≤ M
        · exact hold d hd N hN1 hN
        · have : N = M + 1 := by omega
          subst this
          exact le_trans (by exact_mod_cast hh.2) hh.1
      have := ih (M + 1) _ Vs' h1 hs
      rw [show M + 1 + n = M + (n + 1) by omega] at this
      exact this
    · cases hs

theorem covAll_start (W : ℕ → ℕ → ℕ) (lo : ℕ → ℕ) : ∀ ds : List ℕ, CovAll K S W lo ds 5 (ds.map (fun _ => 0)) := by
  intro ds
  induction ds with
  | nil => exact List.Forall₂.nil
  | cons d ds ih => exact List.Forall₂.cons (cov_start K S W lo d) ih

end R5SF
