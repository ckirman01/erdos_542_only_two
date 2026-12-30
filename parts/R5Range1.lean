import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Ring.GeomSum
import parts.R5ClaimDefs

/- R5Range1 (pilot t77, package P1), module parts.r5.R5Range1.  Text of the old file parts/RangeExt.lean; the `ValidSet` block is replaced by `import parts.R5ClaimDefs` (root `ValidSet`); helpers live in `namespace R5Range1`, the exports below stand at root with the old statement text. -/
namespace R5Range1

/-
`range_ext`: for `6018 ≤ n ≤ 7529` every valid set has sum at most 1 (statement at the end).
A FINITE RANGE ALONE CANNOT FINISH `claim`: all large `n` still need another argument.

Certificates (generator: an LP in /work/build with scipy HiGHS, not committed; every certificate
was checked exactly in integers before writing).  Weights on `j ∈ (n0/2, n0]`, with `U = 6 V`:
`y j = V * (b j + d j) / j + 1`, where `b j = 12` if `j` is even and `3 j > 2 n0`, else `6`, and
`d j ∈ {0,1,2,3}` is stored in 2 bits of `T`.  `j ∈ (n0, n1]` get `U / j + 1`.  The range `[n0, n1]`
is good when `a * ∑_{a ∣ j} y j ≥ U` for `2 ≤ a ≤ n0/2` and the total is below `U`.
One certificate covers about 1 % of `n` (LP optimum about 0.984, rounding about 0.004).

COSTS (measured, 2 vCPU worker): 30 bytes per unit of `n` (about n0/4 hex digits per
certificate); 0.027 s of check per unit of `n` near `n = 7000`; 40 s for the whole file (N1 = 7529, peak memory 3.6 GB).
Seconds per unit of `n` stay roughly constant (cost per certificate grows like `n0`, so does its
width).  By time the 6 minute limit would be near N1 = 15000 and by size 900 KB near 35000, but
MEMORY binds first: the check of 31 certificates (N1 = 8502) was killed (exit 137, 4 GB machine),
26 certificates (N1 = 8038) passed.  One file therefore stops near N1 = 8000.

Faster variant, NOT done: most time is kernel overhead per element in `re_sumR`, `re_packR` and
`re_allA`.  Soundness only needs each digit `y j ≥ U / j`, so the packed weights could be built from
a few big-number operations (chords of `V / j` on blocks, `+ (E &&& mask)` for the digits, which
needs no proof about the masks), and `C` in `re_allA` could drop from `n0/4` with the dir part
tuned.  The fold checks (`re_allA`, about 3 ms per root at `n0 = 30000`) would then dominate.
-/


def re_force {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (Nat.succ m))

theorem re_force_eq {α : Type} (n : ℕ) (k : ℕ → α) : re_force n k = k n := by
  cases n <;> rfl


noncomputable def re_sumR (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun lo len => bif Nat.beq len 0 then 0 else f lo)
    (fun _ ih lo len =>
      bif Nat.ble len 1 then (bif Nat.beq len 0 then 0 else f lo) else
        re_force (Nat.div len 2) fun m => re_force (Nat.add lo m) fun lo' =>
          re_force (Nat.sub len m) fun m' => re_force (ih lo m) fun x =>
            re_force (ih lo' m') fun y => Nat.add x y)

noncomputable def re_allR (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun lo len => bif Nat.beq len 0 then true else p lo)
    (fun _ ih lo len =>
      bif Nat.ble len 1 then (bif Nat.beq len 0 then true else p lo) else
        re_force (Nat.div len 2) fun m => re_force (Nat.add lo m) fun lo' =>
          re_force (Nat.sub len m) fun m' => ih lo m && ih lo' m')

theorem re_sumR_base (f : ℕ → ℕ) (lo len : ℕ) (h : len ≤ 1) :
    (bif Nat.beq len 0 then 0 else f lo) = ∑ i ∈ Finset.range len, f (lo + i) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl
  · rfl
  · simp

theorem re_sumR_eq (f : ℕ → ℕ) (d lo len : ℕ) (h : len ≤ 2 ^ d) :
    re_sumR f d lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  induction d generalizing lo len with
  | zero => exact re_sumR_base f lo len (by simpa using h)
  | succ d ih =>
    have e : re_sumR f (d + 1) lo len
        = bif Nat.ble len 1 then (bif Nat.beq len 0 then 0 else f lo) else
            re_force (len / 2) fun m => re_force (lo + m) fun lo' =>
              re_force (len - m) fun m' => re_force (re_sumR f d lo m) fun x =>
                re_force (re_sumR f d lo' m') fun y => x + y := rfl
    rw [e]
    cases hb : Nat.ble len 1
    · rw [Bool.cond_false]
      simp only [re_force_eq]
      rw [pow_succ] at h
      rw [ih lo (len / 2) (by omega), ih (lo + len / 2) (len - len / 2) (by omega)]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega]
      rw [Finset.sum_range_add]
      simp only [add_assoc]
    · rw [Bool.cond_true]
      exact re_sumR_base f lo len (Nat.le_of_ble_eq_true hb)

theorem re_allR_spec (p : ℕ → Bool) (d lo len : ℕ) (h : len ≤ 2 ^ d) (hp : re_allR p d lo len = true)
    (i : ℕ) (hi : i < len) : p (lo + i) = true := by
  have base : ∀ lo len i : ℕ, len ≤ 1 → (bif Nat.beq len 0 then true else p lo) = true →
      i < len → p (lo + i) = true := by
    intro lo len i hl hp hi
    obtain rfl : len = 1 := by omega
    obtain rfl : i = 0 := by omega
    exact hp
  induction d generalizing lo len i with
  | zero => exact base lo len i (by simpa using h) hp hi
  | succ d ih =>
    have e : re_allR p (d + 1) lo len
        = bif Nat.ble len 1 then (bif Nat.beq len 0 then true else p lo) else
            (re_force (len / 2) fun m => re_force (lo + m) fun lo' =>
              re_force (len - m) fun m' => re_allR p d lo m && re_allR p d lo' m') := rfl
    rw [e] at hp
    simp only [re_force_eq] at hp
    cases hb : Nat.ble len 1
    · rw [hb, Bool.cond_false, Bool.and_eq_true] at hp
      rw [pow_succ] at h
      by_cases hi2 : i < len / 2
      · exact ih lo (len / 2) (by omega) hp.1 i hi2
      · have := ih (lo + len / 2) (len - len / 2) (by omega) hp.2 (i - len / 2) (by omega)
        rwa [show lo + len / 2 + (i - len / 2) = lo + i by omega] at this
    · rw [hb, Bool.cond_true] at hp
      exact base lo len i (Nat.le_of_ble_eq_true hb) hp hi

/- `U / j` rounded up to the next integer: a weight of at least `U / j` -/
def re_unit (U j : ℕ) : ℕ := Nat.succ (Nat.div U j)

/- numerator factor of the weight of `j ∈ (h, n0]` before the stored digit: `12` if `j` is even and
   `g < j` (in the generator `g = 2 n0 / 3`), else `6` -/
def re_base (g j : ℕ) : ℕ := bif Nat.beq (Nat.mod j 2) 0 && Nat.blt g j then 12 else 6

/- the weight `V * (re_base g j + d) / j + 1`; `d` is the low 2 bits of `t` -/
def re_w (V g j t : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul V (Nat.add (re_base g j) (Nat.land t 3))) j)

/- the weight of `j ∈ (h, n0]`: the stored digit is the 2-bit digit number `j - h - 1` of `T` -/
def re_cell (V g T h j : ℕ) : ℕ := re_w V g j (Nat.shiftRight T (Nat.mul 2 (Nat.sub j (Nat.succ h))))

/- `acc` plus the weights of `j, j + a, ..., j + (len-1) a`; `t` is `T` shifted to the digit of `j`
   and `s = 2 a`, so each step only shifts and masks (tail recursive) -/
noncomputable def re_cov (V g a s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih j t acc =>
      re_force (Nat.add acc (re_w V g j t)) fun acc' =>
        re_force (Nat.add j a) fun j' => re_force (Nat.shiftRight t s) fun t' => ih j' t' acc')

theorem re_cov_eq (V g T h a len j acc : ℕ) (hj : h < j) :
    re_cov V g a (2 * a) len j (Nat.shiftRight T (2 * (j - (h + 1)))) acc
      = acc + ∑ i ∈ Finset.range len, re_cell V g T h (j + i * a) := by
  induction len generalizing j acc with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; rfl
  | succ len ih =>
    have e : ∀ t, re_cov V g a (2 * a) (len + 1) j t acc
        = re_force (acc + re_w V g j t) fun acc' => re_force (j + a) fun j' =>
            re_force (Nat.shiftRight t (2 * a)) fun t' => re_cov V g a (2 * a) len j' t' acc' :=
      fun _ => rfl
    have e2 : Nat.shiftRight (Nat.shiftRight T (2 * (j - (h + 1)))) (2 * a)
        = Nat.shiftRight T (2 * (j + a - (h + 1))) := by
      change (T >>> (2 * (j - (h + 1)))) >>> (2 * a) = T >>> (2 * (j + a - (h + 1)))
      rw [← Nat.shiftRight_add]
      congr 1
      omega
    rw [e]
    simp only [re_force_eq]
    rw [e2, ih (j + a) _ (by omega), Finset.sum_range_succ']
    have e3 : acc + re_w V g j (Nat.shiftRight T (2 * (j - (h + 1))))
        = acc + re_cell V g T h (j + 0 * a) := by
      rw [zero_mul, add_zero]
      rfl
    have e4 : ∑ i ∈ Finset.range len, re_cell V g T h (j + a + i * a)
        = ∑ i ∈ Finset.range len, re_cell V g T h (j + (i + 1) * a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ring
    rw [e3, e4, add_assoc, add_comm (re_cell V g T h (j + 0 * a))]

/- `∑ f (lo + i) * 2 ^ (24 i)`, `i < len`, by halving (so the big additions are few) -/
noncomputable def re_packR (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun lo len => bif Nat.beq len 0 then 0 else f lo)
    (fun _ ih lo len =>
      bif Nat.ble len 1 then (bif Nat.beq len 0 then 0 else f lo) else
        re_force (Nat.div len 2) fun m => re_force (Nat.add lo m) fun lo' =>
          re_force (Nat.sub len m) fun m' => re_force (ih lo m) fun x =>
            re_force (ih lo' m') fun y => Nat.add x (Nat.shiftLeft y (Nat.mul 24 m)))

theorem re_packR_base (f : ℕ → ℕ) (lo len : ℕ) (h : len ≤ 1) :
    (bif Nat.beq len 0 then 0 else f lo) = ∑ i ∈ Finset.range len, f (lo + i) * 2 ^ (24 * i) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl
  · rfl
  · simp

theorem re_packR_eq (f : ℕ → ℕ) (d lo len : ℕ) (h : len ≤ 2 ^ d) :
    re_packR f d lo len = ∑ i ∈ Finset.range len, f (lo + i) * 2 ^ (24 * i) := by
  induction d generalizing lo len with
  | zero => exact re_packR_base f lo len (by simpa using h)
  | succ d ih =>
    have e : re_packR f (d + 1) lo len
        = bif Nat.ble len 1 then (bif Nat.beq len 0 then 0 else f lo) else
            re_force (len / 2) fun m => re_force (lo + m) fun lo' =>
              re_force (len - m) fun m' => re_force (re_packR f d lo m) fun x =>
                re_force (re_packR f d lo' m') fun y => x + y <<< (24 * m) := rfl
    rw [e]
    cases hb : Nat.ble len 1
    · rw [Bool.cond_false]
      simp only [re_force_eq]
      rw [pow_succ] at h
      rw [ih lo (len / 2) (by omega), ih (lo + len / 2) (len - len / 2) (by omega),
        Nat.shiftLeft_eq, Finset.sum_mul]
      conv_rhs => rw [show len = len / 2 + (len - len / 2) by omega]
      rw [Finset.sum_range_add]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [mul_assoc, ← pow_add, add_assoc lo, show 24 * i + 24 * (len / 2) = 24 * (len / 2 + i) by ring]
    · rw [Bool.cond_true]
      exact re_packR_base f lo len (Nat.le_of_ble_eq_true hb)

/- one fold at bit `k`: keeps `x` mod `2 ^ s - 1` when `s ∣ k` -/
def re_fold (x k : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight x k) (Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1))

theorem re_fold_mod (s k x : ℕ) (h : s ∣ k) : Nat.ModEq (2 ^ s - 1) (re_fold x k) x := by
  have h1 : Nat.ModEq (2 ^ s - 1) (2 ^ k) 1 := by
    obtain ⟨c, rfl⟩ := h
    have h2 : Nat.ModEq (2 ^ s - 1) (2 ^ s) 1 :=
      ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
    rw [pow_mul]
    simpa using h2.pow c
  change Nat.ModEq (2 ^ s - 1) (x >>> k + (x &&& (1 <<< k - 1))) x
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  have h3 := (h1.mul_left (x / 2 ^ k)).add_right (x % 2 ^ k)
  rw [mul_one, mul_comm, Nat.div_add_mod] at h3
  exact h3.symm

/- the sum of the digits `f i` with `a ∣ i + N` -/
theorem re_digit (f : ℕ → ℕ) (a N L : ℕ) (ha : 0 < a)
    (hb : ∑ i ∈ Finset.range L, f i + 1 < 2 ^ 24) :
    ((∑ i ∈ Finset.range L, f i * 2 ^ (24 * i)) * 2 ^ (24 * N)) % (2 ^ (24 * a) - 1) % 2 ^ 24
      = ∑ i ∈ Finset.range L with a ∣ i + N, f i := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = 2 ^ 24 := ⟨_, rfl⟩
  have hB2 : 2 ≤ B := by rw [hB]; exact Nat.le_self_pow (by decide) 2
  simp only [pow_mul, ← hB]
  rw [← hB] at hb
  have h1 : Nat.ModEq (B ^ a - 1) (B ^ a) 1 :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).2 dvd_rfl).symm
  have h2 : ∀ e, Nat.ModEq (B ^ a - 1) (B ^ e) (B ^ (e % a)) := by
    intro e
    conv_lhs => rw [← Nat.mod_add_div e a, pow_add, pow_mul]
    simpa using (h1.pow (e / a)).mul_left (B ^ (e % a))
  have h3 : Nat.ModEq (B ^ a - 1) ((∑ i ∈ Finset.range L, f i * B ^ i) * B ^ N)
      (∑ i ∈ Finset.range L, f i * B ^ ((i + N) % a)) := by
    rw [Finset.sum_mul]
    have key : ∀ i ∈ Finset.range L, (f i * B ^ i * B ^ N) % (B ^ a - 1)
        = (f i * B ^ ((i + N) % a)) % (B ^ a - 1) := by
      intro i _
      rw [mul_assoc, ← pow_add]
      exact (h2 _).mul_left _
    unfold Nat.ModEq
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl key, ← Finset.sum_nat_mod]
  have h4 : ∑ i ∈ Finset.range L, f i * B ^ ((i + N) % a) < B ^ a - 1 := by
    have hp : 0 < B ^ (a - 1) := Nat.pow_pos (by omega)
    have h5 : ∑ i ∈ Finset.range L, f i * B ^ ((i + N) % a)
        ≤ (∑ i ∈ Finset.range L, f i) * B ^ (a - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_)
      have := Nat.mod_lt (i + N) ha
      omega
    have h6 : (∑ i ∈ Finset.range L, f i + 2) * B ^ (a - 1) ≤ B * B ^ (a - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← pow_succ', show a - 1 + 1 = a by omega, add_mul] at h6
    omega
  rw [h3, Nat.mod_eq_of_lt h4, ← Finset.sum_filter_add_sum_filter_not (Finset.range L)
    (fun i => a ∣ i + N) (fun i => f i * B ^ ((i + N) % a))]
  have h7 : ∑ i ∈ Finset.range L with a ∣ i + N, f i * B ^ ((i + N) % a)
      = ∑ i ∈ Finset.range L with a ∣ i + N, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_zero_of_dvd (Finset.mem_filter.1 hi).2, pow_zero, mul_one]
  have h8 : B ∣ ∑ i ∈ Finset.range L with ¬ a ∣ i + N, f i * B ^ ((i + N) % a) := by
    refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_left (dvd_pow_self _ fun h0 => ?_) _
    exact (Finset.mem_filter.1 hi).2 (Nat.dvd_of_mod_eq_zero h0)
  rw [h7, Nat.add_mod, Nat.mod_eq_zero_of_dvd h8, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt]
  have := Finset.sum_le_sum_of_subset (f := f)
    (Finset.filter_subset (fun i => a ∣ i + N) (Finset.range L))
  omega

/- the test for `a`, given the sum `d` of the weights of its multiples; `a = 1` is the total -/
def re_test (U Z a d : ℕ) : Bool :=
  bif Nat.beq a 1 then Nat.blt (Nat.add d Z) U else Nat.ble U (Nat.mul a d)

/- `v % m`, for `v < 3 m` with two compares and two subtractions: the kernel con-ron divides one bit
   at a time, so a division of these big numbers takes it minutes.  After the folds of this file `v < 3 m`
   holds, so the last case, the slow division, is here only to make the theorem true for all `v`. -/
def re_red (v m : ℕ) : ℕ :=
  re_force m fun m => re_force v fun v => re_force (bif Nat.ble m v then Nat.sub v m else v) fun w =>
    re_force (bif Nat.ble m w then Nat.sub w m else w) fun x => bif Nat.ble m x then Nat.mod v m else x

theorem re_red_sub (v m : ℕ) : (bif Nat.ble m v then Nat.sub v m else v) % m = v % m := by
  cases h : Nat.ble m v
  · rfl
  · rw [Bool.cond_true]
    exact (Nat.mod_eq_sub_mod (Nat.le_of_ble_eq_true h)).symm

theorem re_red_eq (v m : ℕ) : re_red v m = v % m := by
  unfold re_red
  rw [re_force_eq, re_force_eq, re_force_eq, re_force_eq]
  have h1 := re_red_sub v m
  generalize (bif Nat.ble m v then Nat.sub v m else v) = w at h1 ⊢
  have h2 := re_red_sub w m
  generalize (bif Nat.ble m w then Nat.sub w m else w) = x at h2 ⊢
  cases h : Nat.ble m x
  · have h3 : x < m := Nat.lt_of_not_le fun h4 => by
      rw [Nat.ble_eq_true_of_le h4] at h; exact Bool.noConfusion h
    rw [Bool.cond_false, ← h1, ← h2, Nat.mod_eq_of_lt h3]
  · rfl

/- `v` is `X` mod `B ^ a - 1`: test `a`, then `a / 2`, `a / 4`, ... with one fold each -/
noncomputable def re_go (U Z : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih a v =>
      re_force (re_red v (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 a)) 1)) fun w =>
        re_test U Z a (Nat.land w 16777215) &&
          (bif Nat.beq (Nat.mod a 2) 0 then
            re_force (Nat.div a 2) fun b => ih b (re_fold w (Nat.mul 24 b))
          else true))

theorem re_go_spec (U Z X n a v i : ℕ) (hgo : re_go U Z n a v = true)
    (hv : Nat.ModEq (2 ^ (24 * a) - 1) v X) (hi : 2 ^ i ∣ a) :
    re_test U Z (a / 2 ^ i) (X % (2 ^ (24 * (a / 2 ^ i)) - 1) % 2 ^ 24) = true := by
  induction n generalizing a v i with
  | zero => exact Bool.noConfusion (hgo : false = true)
  | succ n ih =>
    have e : re_go U Z (n + 1) a v
        = re_force (re_red v (1 <<< (24 * a) - 1)) fun w =>
            re_test U Z a (w &&& (2 ^ 24 - 1)) &&
              (bif Nat.beq (a % 2) 0 then
                re_force (a / 2) fun b => re_go U Z n b (re_fold w (24 * b))
              else true) := rfl
    rw [e, re_force_eq, re_red_eq, Nat.shiftLeft_eq, one_mul, Bool.and_eq_true] at hgo
    obtain ⟨h1, h2⟩ := hgo
    cases i with
    | zero =>
      rw [Nat.and_two_pow_sub_one_eq_mod, hv] at h1
      simpa using h1
    | succ i =>
      rw [pow_succ'] at hi
      have h2a : 2 ∣ a := dvd_trans (dvd_mul_right 2 _) hi
      have hb : Nat.beq (a % 2) 0 = true := by rw [Nat.mod_eq_zero_of_dvd h2a]; rfl
      rw [hb, Bool.cond_true, re_force_eq] at h2
      have hd : 2 ^ (24 * (a / 2)) - 1 ∣ 2 ^ (24 * a) - 1 :=
        Nat.pow_sub_one_dvd_pow_sub_one 2 (mul_dvd_mul_left 24 (Nat.div_dvd_of_dvd h2a))
      have hw : Nat.ModEq (2 ^ (24 * (a / 2)) - 1) (re_fold (v % (2 ^ (24 * a) - 1)) (24 * (a / 2))) X :=
        (re_fold_mod _ _ _ dvd_rfl).trans (((Nat.mod_modEq _ _).trans hv).of_dvd hd)
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (a / 2) _ i h2 hw ((Nat.dvd_div_iff_mul_dvd h2a).2 hi)

/- every `a ≤ h` is `r / 2 ^ i` for some `r ∈ (h / 2, h]` -/
theorem re_root (h a : ℕ) (ha : 0 < a) (hah : a ≤ h) : ∃ i, h / 2 < a * 2 ^ i ∧ a * 2 ^ i ≤ h := by
  induction hk : h - a using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    by_cases h1 : h / 2 < a
    · exact ⟨0, by simpa using h1, by simpa using hah⟩
    · obtain ⟨i, hi⟩ := ih (h - 2 * a) (by omega) (2 * a) (by omega) (by omega) rfl
      exact ⟨i + 1, by rwa [pow_succ', ← mul_assoc, mul_comm a 2]⟩

/- all chains starting at the roots `r ∈ (C / 2, C]` -/
noncomputable def re_allA (U Z W h C : ℕ) : Bool :=
  re_allR (fun r => re_force (Nat.mul 24 r) fun k =>
    re_force (Nat.shiftLeft W (Nat.mul 24 (Nat.mod (Nat.succ h) r))) fun x =>
    re_force (re_fold x (Nat.mul 4 k)) fun x2 =>
    re_force (re_fold x2 (Nat.mul 2 k)) fun x3 =>
    re_go U Z 20 r (re_fold x3 k))
    20 (Nat.succ (Nat.div C 2)) (Nat.sub C (Nat.div C 2))

/- the direct test for one `a`: add the weights of its multiples in `(h, n0]` -/
noncomputable def re_dir (V g T h n0 a : ℕ) : Bool :=
  re_force (Nat.mul (Nat.succ (Nat.div h a)) a) fun j =>
    re_force (Nat.shiftRight T (Nat.mul 2 (Nat.sub j (Nat.succ h)))) fun t => Nat.ble (Nat.mul 6 V) (Nat.mul a
      (re_cov V g a (Nat.mul 2 a) (Nat.sub (Nat.div n0 a) (Nat.div h a)) j t 0))

theorem re_dir_spec (V g T h n0 a : ℕ) (ha : 0 < a) (hd : re_dir V g T h n0 a = true) :
    6 * V ≤ a * ∑ j ∈ Finset.Ioc h n0 with a ∣ j, re_cell V g T h j := by
  unfold re_dir at hd
  simp only [re_force_eq] at hd
  replace hd := Nat.le_of_ble_eq_true hd
  have hj : h < (h / a + 1) * a := (Nat.div_lt_iff_lt_mul ha).1 (by omega)
  change 6 * V ≤ a * re_cov V g a (2 * a) (n0 / a - h / a) ((h / a + 1) * a)
    (Nat.shiftRight T (2 * ((h / a + 1) * a - (h + 1)))) 0 at hd
  rw [re_cov_eq _ _ _ _ _ _ _ _ hj, zero_add] at hd
  refine le_trans hd (Nat.mul_le_mul_left _ ?_)
  rw [← Finset.sum_image (f := re_cell V g T h) (g := fun i => (h / a + 1) * a + i * a)
    (fun x _ z _ e => Nat.eq_of_mul_eq_mul_right ha (Nat.add_left_cancel e))]
  refine Finset.sum_le_sum_of_subset fun j hj' => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj'
  rw [Finset.mem_range] at hi
  have e : (h / a + 1) * a + i * a = (h / a + 1 + i) * a := by ring
  refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, ?_⟩, e ▸ dvd_mul_left _ _⟩
  rw [e]
  exact (Nat.le_div_iff_mul_le ha).1 (by omega)

theorem re_allA_spec (U Z h C L : ℕ) (f : ℕ → ℕ) (hC : C ≤ 1000000)
    (hb : ∑ i ∈ Finset.range L, f (h + 1 + i) + 1 < 2 ^ 24)
    (hall : re_allA U Z (∑ i ∈ Finset.range L, f (h + 1 + i) * 2 ^ (24 * i)) h C = true)
    (a : ℕ) (ha : 0 < a) (hah : a ≤ C) :
    re_test U Z a (∑ i ∈ Finset.range L with a ∣ h + 1 + i, f (h + 1 + i)) = true := by
  obtain ⟨i, hi1, hi2⟩ := re_root C a ha hah
  have h1 := re_allR_spec _ 20 (C / 2 + 1) (C - C / 2) (show C - C / 2 ≤ 2 ^ 20 by omega) hall
    (a * 2 ^ i - (C / 2 + 1)) (by omega)
  rw [show C / 2 + 1 + (a * 2 ^ i - (C / 2 + 1)) = a * 2 ^ i by omega] at h1
  simp only [re_force_eq] at h1
  generalize hr : a * 2 ^ i = r at h1
  obtain ⟨X, hX⟩ : ∃ X, X = (∑ i ∈ Finset.range L, f (h + 1 + i) * 2 ^ (24 * i))
    <<< (24 * ((h + 1) % r)) := ⟨_, rfl⟩
  change re_go U Z 20 r (re_fold (re_fold (re_fold ((∑ i ∈ Finset.range L,
    f (h + 1 + i) * 2 ^ (24 * i)) <<< (24 * ((h + 1) % r))) (4 * (24 * r))) (2 * (24 * r)))
    (24 * r)) = true at h1
  rw [← hX] at h1
  have hv : Nat.ModEq (2 ^ (24 * r) - 1)
      (re_fold (re_fold (re_fold X (4 * (24 * r))) (2 * (24 * r))) (24 * r)) X :=
    (re_fold_mod _ _ _ dvd_rfl).trans ((re_fold_mod _ _ _ (dvd_mul_left _ _)).trans
      (re_fold_mod _ _ _ (dvd_mul_left _ _)))
  have h2 := re_go_spec U Z X 20 r _ i h1 hv (hr ▸ dvd_mul_left _ _)
  have h3 : r / 2 ^ i = a := by rw [← hr, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
  have h5 : a ∣ r := hr ▸ dvd_mul_right _ _
  have h6 : (∑ i ∈ Finset.range L, f (h + 1 + i) * 2 ^ (24 * i)) <<< (24 * ((h + 1) % r))
      % (2 ^ (24 * a) - 1) % 2 ^ 24
      = ∑ i ∈ Finset.range L with a ∣ h + 1 + i, f (h + 1 + i) := by
    rw [Nat.shiftLeft_eq, re_digit (fun i => f (h + 1 + i)) a ((h + 1) % r) L ha hb]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod_of_dvd _ h5,
      ← Nat.add_mod, Nat.add_comm i]
  rw [← hX] at h6
  rwa [h3, h6] at h2

/- `h` is `n0 / 2`; `V` is the weight unit (`U = 6 V`), `g` the threshold of `re_base`, `T` the
   2-bit digits.  The range `n1` is good when the total of all weights is below `U`. -/
noncomputable def re_certOK (V g T n0 n1 h : ℕ) : Bool :=
  Nat.ble n0 n1 && Nat.ble n1 1000000 && Nat.beq h (Nat.div n0 2) && Nat.ble 1 h &&
  Nat.ble 1 (Nat.div n0 4) && Nat.ble (Nat.div n0 4) h &&
  Nat.blt (Nat.succ (re_sumR (re_cell V g T h) 20 (Nat.succ h) (Nat.sub n0 h))) 16777216 &&
  re_force (re_sumR (re_unit (Nat.mul 6 V)) 20 (Nat.succ n0) (Nat.sub n1 n0)) fun Z =>
    re_force (re_packR (re_cell V g T h) 20 (Nat.succ h) (Nat.sub n0 h)) fun W =>
      re_allA (Nat.mul 6 V) Z W h (Nat.div n0 4) &&
      re_allR (re_dir V g T h n0) 20 (Nat.succ (Nat.div n0 4)) (Nat.sub h (Nat.div n0 4))

/- any two different members have least common multiple greater than `m` -/
def re_Compat (m : ℕ) (B : Finset ℕ) : Prop := ∀ a ∈ B, ∀ b ∈ B, a ≠ b → m < Nat.lcm a b

/- if `n0 ≤ m ≤ n1`, a set in `[2, m]` with pairwise lcm above `m` has sum below 1 -/
def re_Good (n0 n1 : ℕ) : Prop := ∀ m, n0 ≤ m → m ≤ n1 → ∀ A : Finset ℕ,
  (∀ a ∈ A, 2 ≤ a ∧ a ≤ m) → re_Compat m A → ∑ a ∈ A, (1 : ℚ) / a < 1

theorem re_cert_spec (V g T n0 n1 h : ℕ) (hok : re_certOK V g T n0 n1 h = true) : re_Good n0 n1 := by
  intro m hm0 hm1 A hA hc
  unfold re_certOK at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h01, hbig⟩, hh⟩, h1h⟩, hC1⟩, hCh⟩, hbnd⟩, hall⟩ := hok
  obtain ⟨U, hU6⟩ : ∃ U, U = 6 * V := ⟨_, rfl⟩
  replace hC1 : 1 ≤ n0 / 4 := Nat.le_of_ble_eq_true hC1
  replace hCh : n0 / 4 ≤ h := Nat.le_of_ble_eq_true hCh
  replace h01 : n0 ≤ n1 := Nat.le_of_ble_eq_true h01
  replace hbig : n1 ≤ 1000000 := Nat.le_of_ble_eq_true hbig
  replace hh : h = n0 / 2 := Nat.eq_of_beq_eq_true hh
  replace h1h : 1 ≤ h := Nat.le_of_ble_eq_true h1h
  replace hbnd : re_sumR (re_cell V g T h) 20 (h + 1) (n0 - h) + 1 < 16777216 :=
    Nat.le_of_ble_eq_true hbnd
  rw [re_force_eq, re_force_eq] at hall
  have h20 : (1000000 : ℕ) ≤ 2 ^ 20 := by norm_num
  set y : ℕ → ℕ := fun j => if j ≤ n0 then re_cell V g T h j else re_unit U j with hy
  set S : ℕ → Finset ℕ := fun a =>
    if a ≤ n0 then (Finset.Ioc h n0).filter (a ∣ ·) else {a} with hS
  have hSmem : ∀ a ∈ A, ∀ j ∈ S a, a ∣ j ∧ h < j ∧ j ≤ n1 ∧ (j ≤ n0 ∨ j = a) := by
    intro a ha j hj
    have ha2 := (hA a ha).1
    have ham := (hA a ha).2
    simp only [hS] at hj
    split at hj
    · rw [Finset.mem_filter, Finset.mem_Ioc] at hj
      exact ⟨hj.2, hj.1.1, le_trans hj.1.2 h01, Or.inl hj.1.2⟩
    · rw [Finset.mem_singleton] at hj
      subst hj
      exact ⟨dvd_rfl, by omega, by omega, Or.inr rfl⟩
  have hdisj : (A : Set ℕ).PairwiseDisjoint S := by
    intro a ha b hb hab
    refine Finset.disjoint_left.2 fun j hja hjb => ?_
    obtain ⟨d1, p1, -, c1⟩ := hSmem a ha j hja
    obtain ⟨d2, -, -, c2⟩ := hSmem b hb j hjb
    have hlcm := hc a ha b hb hab
    have hle : Nat.lcm a b ≤ j := Nat.le_of_dvd (by omega) (Nat.lcm_dvd d1 d2)
    have haj := Nat.le_of_dvd (by omega) d1
    have hbj := Nat.le_of_dvd (by omega) d2
    have := (hA a ha).2
    have := (hA b hb).2
    omega
  have hIoc : ∀ (f : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p],
      ∑ j ∈ Finset.Ioc h n0 with p j, f j
        = ∑ i ∈ Finset.range (n0 - h) with p (h + 1 + i), f (h + 1 + i) := by
    intro f p _
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.Ico_add_one_add_one_eq_Ioc,
      Finset.sum_Ico_eq_sum_range, show n0 + 1 - (h + 1) = n0 - h by omega]
  have hW : ∑ i ∈ Finset.range (n0 - h), re_cell V g T h (h + 1 + i) + 1 < 2 ^ 24 := by
    rw [re_sumR_eq _ _ _ _ (by omega)] at hbnd
    simpa using hbnd
  have hpack : re_packR (re_cell V g T h) 20 (h + 1) (n0 - h)
      = ∑ i ∈ Finset.range (n0 - h), re_cell V g T h (h + 1 + i) * 2 ^ (24 * i) :=
    re_packR_eq _ _ _ _ (by omega)
  rw [Bool.and_eq_true] at hall
  obtain ⟨hallA, hallD⟩ := hall
  change re_allA (6 * V) (re_sumR (re_unit (6 * V)) 20 (n0 + 1) (n1 - n0))
    (re_packR (re_cell V g T h) 20 (h + 1) (n0 - h)) h (n0 / 4) = true at hallA
  rw [← hU6] at hallA
  change re_allR (re_dir V g T h n0) 20 (n0 / 4 + 1) (h - n0 / 4) = true at hallD
  rw [hpack] at hallA
  have htest := re_allA_spec U _ h (n0 / 4) (n0 - h) (re_cell V g T h) (by omega) hW hallA
  have hcover : ∀ a ∈ A, U ≤ a * ∑ j ∈ S a, y j := by
    intro a ha
    have ha2 := (hA a ha).1
    simp only [hS]
    split
    · rename_i han
      have e : ∑ j ∈ Finset.Ioc h n0 with a ∣ j, y j
          = ∑ j ∈ Finset.Ioc h n0 with a ∣ j, re_cell V g T h j :=
        Finset.sum_congr rfl fun j hj => by
          simp only [hy, ite_eq_left (Finset.mem_Ioc.1 (Finset.mem_filter.1 hj).1).2]
      rw [e]
      rcases le_or_gt a h with hah | hah
      · rcases le_or_gt a (n0 / 4) with haC | haC
        · have h1 := htest a (by omega) haC
          rw [← hIoc (re_cell V g T h) (a ∣ ·)] at h1
          unfold re_test at h1
          rw [show Nat.beq a 1 = false from Bool.eq_false_iff.2 fun h2 => by
            have := Nat.eq_of_beq_eq_true h2; omega, Bool.cond_false] at h1
          exact Nat.le_of_ble_eq_true h1
        · have h1 := re_allR_spec _ 20 (n0 / 4 + 1) (h - n0 / 4)
            (show h - n0 / 4 ≤ 2 ^ 20 by omega) hallD (a - (n0 / 4 + 1)) (by omega)
          rw [show n0 / 4 + 1 + (a - (n0 / 4 + 1)) = a by omega] at h1
          rw [hU6]
          exact re_dir_spec V g T h n0 a (by omega) h1
      · have h1 : U ≤ a * re_cell V g T h a := by
          have hb : 6 ≤ re_base g a := by
            unfold re_base
            cases (Nat.beq (Nat.mod a 2) 0 && Nat.blt g a) <;> decide
          have h2 : U ≤ V * (re_base g a
              + Nat.land (Nat.shiftRight T (Nat.mul 2 (Nat.sub a (Nat.succ h)))) 3) := by
            rw [hU6, mul_comm 6]
            exact Nat.mul_le_mul_left _ (le_trans hb (Nat.le_add_right _ _))
          exact le_trans h2 (Nat.lt_mul_div_succ _ (show 0 < a by omega)).le
        refine le_trans h1 (Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_))
        exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hah, han⟩, dvd_rfl⟩
    · rename_i han
      rw [Finset.sum_singleton]
      simp only [hy, ite_eq_right han]
      show U ≤ a * (U / a + 1)
      exact (Nat.lt_mul_div_succ U (show 0 < a by omega)).le
  /- the total weight: `a = 1` of the chains -/
  have htot : ∑ i ∈ Finset.range (n0 - h), re_cell V g T h (h + 1 + i)
      + re_sumR (re_unit U) 20 (n0 + 1) (n1 - n0) < U := by
    have h1 := htest 1 one_pos hC1
    unfold re_test at h1
    rw [show Nat.beq 1 1 = true from rfl, Bool.cond_true,
      Finset.filter_true_of_mem (fun i _ => one_dvd _)] at h1
    exact Nat.le_of_ble_eq_true h1
  have htotal : ∑ j ∈ Finset.Ioc h n1, y j < U := by
    have key : ∀ (f : ℕ → ℕ) (lo hi : ℕ), hi - lo ≤ 2 ^ 20 →
        ∑ j ∈ Finset.Ioc lo hi, f j = re_sumR f 20 (lo + 1) (hi - lo) := by
      intro f lo hi hl
      rw [re_sumR_eq _ _ _ _ hl, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
      congr 2
      omega
    have hhn : h ≤ n0 := by omega
    rw [← Finset.sum_Ioc_consecutive y hhn h01]
    have e1 : ∑ j ∈ Finset.Ioc h n0, y j
        = ∑ i ∈ Finset.range (n0 - h), re_cell V g T h (h + 1 + i) := by
      have h2 := hIoc (re_cell V g T h) (fun _ => True)
      simp only [Finset.filter_true] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioc] at hj
      simp only [hy, ite_eq_left hj.2]
    have e2 : ∑ j ∈ Finset.Ioc n0 n1, y j = re_sumR (re_unit U) 20 (n0 + 1) (n1 - n0) := by
      rw [← key _ _ _ (by omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ioc] at hj
      simp only [hy, ite_eq_right (not_le.2 hj.1)]
    rw [e1, e2]
    exact htot
  have hsum : ∑ a ∈ A, ∑ j ∈ S a, y j < U := by
    rw [← Finset.sum_biUnion hdisj]
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset fun j hj => ?_) htotal
    rw [Finset.mem_biUnion] at hj
    obtain ⟨a, ha, hj⟩ := hj
    obtain ⟨-, p1, p2, -⟩ := hSmem a ha j hj
    exact Finset.mem_Ioc.2 ⟨p1, p2⟩
  have hQ : (U : ℚ) * ∑ a ∈ A, (1 : ℚ) / a ≤ ((∑ a ∈ A, ∑ j ∈ S a, y j : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha2 := (hA a ha).1
    have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [mul_one_div, div_le_iff₀ ha0, mul_comm ((_ : ℕ) : ℚ)]
    exact_mod_cast hcover a ha
  have h1 : ((∑ a ∈ A, ∑ j ∈ S a, y j : ℕ) : ℚ) < (U : ℚ) := by exact_mod_cast hsum
  have hU : (0 : ℚ) < (U : ℚ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hsum)
  by_contra hcon
  have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hU.le
  rw [mul_one] at h2
  linarith


theorem re_Good.trans {a b c : ℕ} (h1 : re_Good a b) (h2 : re_Good (b + 1) c) : re_Good a c := by
  intro m ha hc
  rcases Nat.lt_or_ge b m with h | h
  · exact h2 m h hc
  · exact h1 m ha h
theorem re_c6018 : re_Good 6018 6088 := re_cert_spec 902700 4012 0x304011330c4008d30030c0029341005480127108083f0000040d0145000471120486000411131931000110c20027891330014d008c03b1f00c08700c0982d050004001520400c100185301730d1031c00020d00e3c4801d0c14101c1103011020ce2c130c4001d03c0040d1030c0053010090d8304ab01cb6402330601003c080c100d4f9cc101101800b1440c08014c3003003c088800c300300d08300707018c00cc0008c30d003046c090c18030890c23120b3000ce7401100107c1f0cd00c7c3c27001031c0d08238100e0c30c20810c3ccf0c3005c0200c0cc048000e00031bc2cc0000000ecc0fc1000f0800000ecc0090000c00ce0c02c84c30cc020ec3c00c010cd0300e0983ca0e0c0e31c00cff0203c0d3cc0dce8e728c4100c63c8fc2c1dcc08ccdc4c009cc81d0c00c18c00cd0000c0c0080c0ce8008c0300c0040c0108c1004c04ccc0c49cc1ccc0c08c034cc0000c8100c0d00c0188cc0c0c0004c1481c000080c2ccc0008800cc0d30c0cc0ccc40c0910c08c0c410cd0400c0180cc5ccc0943cc0408c00cc4c0cc0080c8d2cc4400c00c8cc444c040cc08c084c0cc0c00c0881ccc4ce8c08cd4c04480480cc4c00c00800c80c40c00c0cc108c0800cc0cc040cc4cc40cc8c00c004c04004088c08c0c00c00cc0400c04c0cc04c00c48cc0400c48c60400c00c004ccc80c0cc004a3f72930eb0f31c7e72c63dc25eb1db06f2c37e12520eb2433ef2534e3067ad32d30431c71c70ff4c31c27ed2720e30c33a325f0e10c32d20d34e30cb3832931e30c6d812f30e33c398325a4a31832e316206324b1e20b28c30c63e12930c32c31eb2d30d3002120912123d02320132021203344211802201120017023a0250023002120bb2052102200021001c04520282050202020200000a020c0002000302000e020014c0000000060002420002081101020401004a02000040400102000090821400000600060010400002c01242000200020202060002420000c0000201020002010204180100021200010202040002110000001000020100 6018 6088 3009 (by decide +kernel)
theorem re_c6089 : re_Good 6089 6156 := re_cert_spec 913350 4059 0x60100f00b54440805c2200c0008074c0921411074c11630200002c72038440800510050c60004810038633404dd0011c53040000010674034c00020440c04ff0460c1002c40740cc00030d004183737f4c0001cc40914040c10f04031c83459340510014010c0103740050c070060c08420304404c33026400d08013403020430c146f0070f13000700d00004020024f4100088152f30440440442bc83030f80478c20000b91038c405300e3800004c010b3c1fd80b23b0340cc33700c30320d3043300c8bcc40310d3043c003733c204030b0b2303001c2c353013000b030c114303303b0c20033b0001083140020023070cc80b0c030004001001030120103730032c033c0013762630012200c03030030300310333c00033780f0c023408cb0cb330000b0300343c023e48313703203030006373d133343300103307030332200033430030c033033232305300f1320303014030430302703034033082703033400330270330003020430230700307404330070f302030346300002303332b4032330313933014030030371033430030020320a330318b0030220433210330032333433030030033333313030330270313432330020230033111030033730230020023030031030032033010032330033030830033910330230132030030013030030233031030030023010030332320230023623030020220034e94838c90f6449cb68cb3cd8c34c33cbcc70c3c818fb0c75e9ae36c30d788a4cb8c908f3c74c24c94d70c74814eb0878c27c38c34cbb6a6818cb0c79c34c38cb0cfcc94e10cb0cf0c74c36eb1c70c7cc38cf0df4814830c208d8eb4c28c70c58c98a34cb2cc90449004800450888004800c408cc0ce00848148808400c90044000c82048085300cc00452ac204c019c8300008000840007044100908040809001c08080008380800040d00002848081640090c0810000908000820490804180800180800400800080000000924400008080818204008000000080804000000040808004108480000080800080000000804400008084800000008100008 6089 6156 3044 (by decide +kernel)
theorem re_c6157 : re_Good 6157 6228 := re_cert_spec 923550 4104 0xc148d4001590840cc0338c0f61203101c8c0100f00740074605c3303c660c43440000c11c24cc112804a401c03011440b23510069e630009a4000227405900033c4067200041041c044c000304714008e2474c000040e740ec60030cc0000322b174c130ccc0804030400b20304c0044e160100cd0000f11407430538810c30c04401220504ef1000f40e331b3403800034c500dc070402130724033834280000c72c00c03403210c04408403c83000b308f0c00430b02000c00200c21400001803c30c0c2c07f3980430c035080c0430c30c32c00830c33731c904200823334308314f0f3b0d00307820323f02004304100b0000693c2043340c403c38448303f03e2c5f0bf073003b03c0320403000e3b3c030cab7c04328c2030063308403c280f0b30383133430830db033c0e300c030c803300030004303302330030070300707000031300333403300333050300312300334000309033033331002300c33f0033000230433332f0300317204273203340003004033003302443320130011f012030060310223031630010630033234031230310013034030050910323030030033320033022033020330073330230030333033030030033030312030330a10213032310430330210110620031330033031013130013030030033020013330033030013032010121131030030010333030030023021030010033030210031fb8b38cb2b7bc36c38f30cb8cb4c3ac20d7341c6b8ca1c78c74817cb0c59fbcb34cb0d66ebb838c70bb9414850cb0cf8c94c30c30ea4c348d8d70c54c17838c70cdb594838c308b4cb4d38c50858d94e18c324b8c34c2ac528508b4830c309b8836818e10cd0c4c002c818400c4808c81ac8084b08800048008808480cc408cc084208c90088004808d8004200483040006904280042100203080008300008000800283804100b48040808080463004000200409080400042408020b00040848140001080000100000040809084008084000000808000149081000181000182001000008000808000800080000080000100808000800000b00080000040009080 6157 6228 3078 (by decide +kernel)
theorem re_c6229 : re_Good 6229 6299 := re_cert_spec 934350 4152 0xc11c40428630040c20372c417000c4200b238148c0436110444de030cc4842600007cc40c30f00054800420c07010850404420501c31c3400210c074801c2343d700b7b310012d40024a91020133507500401c03b02000410440c14c00030401800cc0450c100300bc002c70030590430213602c01020444234000618f00335c0206b440900cf4720c01807433534840030c20408023300e72036f50302d12402020531c304b0b40c07930630000828000000db1c08c0390e314008c00403c83000fc08f0cc0034200220cf0030d034300108000f2c00e00733b8043cc3371303070003303f0c082140333841004c03033242300f08032308003023300c380300320045cf13000b004033310300303c1cd32f703f002f080c73003b041833070302303034132cf833002b3e8d3c032f200330340f0fb036303243003057033c0030060b0023632003030330322233c032370320037003231370323703004022004302333000320240304433b0333034430000ff00030083300303010030310f2043730033414030060330033030032211330423811330270b10012031030050310033134032b30330533034030050330013020230013320133033032020630030330330030030030010030030030012033330920331033020030130033031330031320233032023220010230020833030033230022230030031130131230332030232313030030cae834c3085c837818eb08b4fb8b30c95a774b4cb4db1478c34c3aca2f594b8ef8c60c54c3cc3bd34c7471f830cb0879f58c34c30cd8ab4c2acb0cf84a4c30cb0f58cb5834f30c72c3d810c90c58d5d814cb0879835e34cb0c70c54838c214a843443bc71c50434c084809c4004000a80c8020c806c81840088808c8184808490848004800e804400b4a10c808c0084a008800500800084000082448000808100004180804080100380808040c00187028000a08080804081802080001280000080904003000045500000500200000040200044000081800040008008005200800000849040000000808082080080004004800000000080008180000080800000800000 6229 6299 3114 (by decide +kernel)
theorem re_c6300 : re_Good 6300 6372 := re_cert_spec 945000 4200 0x4e85063070800c80034800d7446010ce24705c20020630444ca0367c46310406100b33834c24031020080d30300c0f40602140cc60100f00264044b04c330001408334006018310648c0530243c02c27402f40b07334450d30004f24438033a07eb000bc427c00c0400934025c00400032c00491540c0001001f00dc700008a0444333843cf2238744d3407040340cf05c020201607004e0300d014078f013c860c30c3043c302000f33471e70331c01400040534cf0700d50f34b30b3a90340080041ccb343cc03821b04000823403c834002f0bf0c20cf4bf0720cb0c000030014300080330007303433b002002353b000000403c330f0033033e0c0000400702234208330c33360300383831231c413214031bc3123013007032100b4c40342707332b330c23007c7300030318330003102c303c3300283000337030300333000030300300c0330233000030c3033c0230264f003330203300c4303333230033320300036303070372301713002033304303333000320f0030441262323434730030230203020230068330233027232090330013036030030330023030031030330223833030330f30032033030050330033330032330330133030030230b10030020030033230132033830030220030b20020030013032330030030020223031330b30213032020030020012022311031330010032030130012030030811010013330011030031033130db4d35c70c58c39f12c70864fbce74c18874475878cb0fb2f74a30c50a73c96c58d71854cb4c36cb2872cfcf30ca0cb0c78830eb0c54c96c38d10a73db6c30c308704b4c3aca08b0c54c38c319f8cb6c38eb0c624b9c38c7087063dc10c30cf88b4e36c51cd4eb483880208c004003c828400040004808c800400878008000880a880c44008816881b84284c08c00044008004400bc8080008000802080006340018080804002040080a08100446000800000008240800080800002000140848040000000842000008200008080800000548004800000948000008000008000000040401000800080001040800000841081000000808000041081000004804044000000009140 6300 6372 3150 (by decide +kernel)
theorem re_c6373 : re_Good 6373 6442 := re_cert_spec 955950 4248 0x570c50028070c0490013040000301b051c10404cc6043440c00485030c40534c80400d44414000000000054cd034bc56231405100f43008840005410c54d00300c0fd16031410800100c006e0044c01cf700cd70476000a078320840d3608043001c0340df00a253c0090c73020018420001404400030c002d10004002040f4c80430043400c00598c1070400e40cc0302051042c332927c0203c40090000040db00f07c11030c30540010700f00405c01034090400c38431b00428fc3073dc02200f0420000628cc073c310c033e0804000438c00430fb380cc33402300c00803433c83300300bf00c0cf401062002003000380802000a0230023c073327302c023700030100c03c364c306403126e7200cf462230440b083333060f043c243003030313300703033d30570cf03c322340c0337703001033087f080c730c03000033000330b3320003203430002353b4300333304030003302703303330300331603300330324f0003202003030070702303803302030003200303332232000330102032430419120032c00030270331123114330032f30433030030050330023021031032322433034130230330013020031330330033130030024330032023030030b30333330022a13110132030030030210321030130013221112033030030330030330330031033030330020070032233022230330213032030813020232010920230310013030033130033030030030c34837f30cb9c3c8dbcb0a78d94d38eb49d8c17f52c90878dbc978cb28684b5c30c90c7acb8938cb087a494cf9d32cb8db4825cb4970cb4630cb0c90cbcc38cb1c58c96c34df0870c5cc34cb08e8c74cdac90cf8c34c30cb0cb84b6c18e90c7ac7ec34c30cf8a1d818c9088a084a004008c8284d084800c8084003a80448004804c004c8054800d828c428c80148204008920bc80988304c082800490018040402080c4c0804080a000005140c00180840083444044f0804004808001a000008380008080800107001080408040008180840080008180009000008000108040000000108180000000040000400000001080808000009084808000848084000180008100048040008004 6373 6442 3186 (by decide +kernel)
theorem re_c6443 : re_Good 6443 6515 := re_cert_spec 966450 4295 0xc30051c01124031c40b70100d12c00537434030010d1006012800cb510300d3453770c00130140c10020012210921034d30c1c038230f01000f1880003040df7119c003d0803c0c012001085442113801cd3071050301c701c04c30011a001605708c04290100500181600003034d4005d30071cd002c80cd8e403031c80c2f510008cd40f0000c3102088fc10118801cf2100c01c10034498c30028002100271cc0000310224ce4410088019c140300104c082c0b0480cc4014702c2c83c010280084000410033c10040c90a3dcd00cd0000860000f0c10c31020e0c0100cc81810c060002100f1cc30303c940cc830c000c08c00ecc0840c22303301c044702c00800080cc19302000f00c60c80c7c20b0c8cc240c00f1000ccc38c0a01ccc20f0000d2f8cc1100c00ccc01c0c10f2ecf02cb00040c03c2c3ccc819c31c0f0cc3c0400c0d04c04f0cc00cc04c1cc00cc4040cc0c0cc000c4d00c42c0cc000c0cc0c01ccc0008c0008c0980c48c8c0300c4100cb008c0010c00088080cc4004c04808cc00cc180c4004c000cd8800c0184cc10cc8cc0c04c88410c83800c1848cc0ccc090cc0040c8844c0408c01c0cc508c0848c8040cc00dc0540c0140cc00cc0400ccc40cc00ce4cc0c0c800c0cc80cc040040cc08c88800c8ccc0c00c00c00c0cc184c8c40500c00cc0c00880cc0cc040cc00c2ccccc008004c0c0cce0800c00c04cc0c4c828804880c8cc00800808c0cc24c00c0cc049f0cb2cf5c12b25c30d21ef2d30c7e432eb1f20ef2cf1c32930c32c37e25a30c70c31e3cf398314716105f0e30439eb6e30932c35a105b1e324e7c34d30d36421d5ae25e32422732f20e38431c32639832c21570e2ce70c32eb8d30d71423520530c30465630d3063a4354823e06200232023802160231021280b20a300d13823202320210027001108232023a0210009200320e3106320232c410020002c101020d0200020202020a060001c2001102020222c200010902040402000109100213c20000120a00028000000202020202000500000602120102020202100000000600000002000000100210000002110200010201020412410102000202000200014002020002120015040100 6443 6515 3221 (by decide +kernel)
theorem re_c6516 : re_Good 6516 6588 := re_cert_spec 977400 4344 0xc055d0223010c84808008c543d1530050800903001460040904c81310c040050a4020e60040c00418040004300020c40420414041c00004d0501b400c004f0000840d30c80401f44c048004301300c4c10040c52b234e6500030804850004050840c1037cc0c9150220084f0100c00450000021c03020940423400601001c7c080138244c00c3202cf204372c0352c70030f824201335049e0010c83c113f041cd70076c30030c41430a3340cc20704832031c7003050043037343002182cfa0800c30808c10501c00030020650000b30e1003f0c001c030000cf04020c0508f304b38b0b0222082003033940030c300f033004317000000d001042000c0230032304000000200733003a020cc30040f33234430f00302033018438060f21b33f3347100c33300b0e0030431f3f003801031e7930080b038f31c70b302e30070300ec7c10230081100303330333242f304033300340303794a333073004330330330033033033040300003310338830720003439130052300003004630200330223434031440320033040430022302033020030600303813214030011b3036fb30030072320632133030124330032420030130330223334332033333233034130072320523013233014320033012130330370030030030110330122133130120030112023031020630130030033b33030030030030110621022010030012130111033030020330030310330011013012230030033030233010330330030032cbcc37cb0eb8b96f28c30ba8cbdc34cb3d78cf6978c75458c94c38e90cfa674834cb1868cb4a39cb09f0e98c12fb0c78eb8c14c30c784b4c74c70cf1cb8e38ca0d58c35c78c70fd0cb4c38cb4879478c14cb0cdcc3c810db0c50474930c90c70924f1bc308b46b4c3ac10870c0430249038008740880004000fc00c00ac4048408410848084a00c438cc007c00c80ac0085008c80842008218f404c000280c082808000b09080c44080408000808344008040c00082000000f08000800040403000008200c04004000082840000b0800000120071800050804080c804000040009000848000800200841000101000008080a08048044084100080b0808000800044010480400184104480004c008080 6516 6588 3258 (by decide +kernel)
theorem re_c6589 : re_Good 6589 6660 := re_cert_spec 988350 4392 0xa37c04060440c02cd002cc52440214304c70007d005333014978c402100471302005cc5013080134c038404c0f312e04024000200e60140cc00f8012000a00100440420431419c00034d0603b040c004e0430050c70470503f54031000430400804c90023c403310c5508303030c14405050040dc0430c04105022000c60100fc0670024505c230088508c3441600810044c03202273c00c30031b203072d0603c52000313400230404b10000c5773000043c520c07cf40000a3030922500cc0700ce200dc811208c040c833428c4083c720b20800900c0cb03c0003f8b0470c00b00f208398c05004604140f003f1c30046034c730000321080a4600284c032c000012300630302c0c13002c4300300f30030330340734ec7c23333348304703004034000f0c0033080300cc34040f0ffb38231f30c03204030c00300b3331003c08033e633c00320b6030440330323037030030230003338330330302033330a3300030310303303047030040330063037033000720003344031080301033f030f000035004f002230040303473020032302340403200030c033021830032312413010030030230033336031072310037430230051330733111030036330032030030030112323034332030333133020330030220110011233010030033032130030230020030833311220033833030030010033036032330330110030032030020320030030330233032010030033031313032031030230031234030033130012313810c34834cbec7d774f18c93872c94c11cb0ab8a5dd28c70b78d28c78c13b78cb6874ca185dcb4c31c90c994bcc34c31c78c34824cb0ad4c1fc30f30c78c1c833c91c7cc54cf3cb0cf8c14838cb1978c36cf8c73854eb4835c50c744d8828c91cb8cb4c18e32872c3842ac90d5bcbcc09c00888284802c800c4084308c6038408680844094804882880096820c4048808ca284c028000480876008808c408400028080a080818280804044808082808000b09000c4000000b000000340c00100800086818000e00081800080803040008040818204000081840042800000149000400000040180000000800000009280840000008080840000008080008081808000108084840040808004008040448104908000 6589 6660 3294 (by decide +kernel)
theorem re_c6661 : re_Good 6661 6737 := re_cert_spec 999150 4440 0xc83430330005600260e434304d040403400fc08020440801f30070d521040d4044c00006dc0633410845c3000bc40311530400830e03b01708000004c87319f00435400310ef0240d00448075800bb00034008324c3440c00024e02013040000c0543c000c44430702f64e1100040c230004cc0273c4123003480cf030248e043d000000d30460c0563600300cc40630dc0430042705c0b01c840433000704932824c00222043422c04401b30337db0353c42430df341c101d38b30415c43f3d3c0400630c22cf0024831c304b050cc00730801033c33030b1042c272e07805430380000800a33800f33c000334b0b68090b0c703833033324c00c0003800b3f380850302339032000002d030d0000033c380c015f333d371c8833003f42303c4e33001038340330207122330083384f0f00cf34300708282f0023030c30040f3b2031230338703f00070c003040333100300783220fb300220001334303003330360300703302033043310003b203330003007030303303603c70033110300023037032003f2000314603021030300374303000334200300303000320047300203304330340300703140330b20300303300330300340102338f331603103323002f030132070310533120030023320033034030130333023334122033333010030330030032231032213010030033014030010330010030033030010032313310030030032033032310230010130033330010230030830020330331030330033232023030030010210c94a37d30cdb457c31f90cd0cb4c14ca2c53f34e38db0c79cb4c11c90eb0fb59b8c309b4c98c38cb08688a7a50ca6c70cb4c18c70ca24ac831cb0a78e74c18c90e78e1c819f10c54c9c839c10c7c414e30c20c7ac78c30cb0c60455c10cb1c68814c34c90c784a8c30cb28b0478c14e82448088000400a4b00502bc80080084800c808c00442048020c0187c00882042008b04c00aa800d80b880088204a020004080a280000050808400820084a040844280400086c0018280010020900084400050a0800002408001800400820000006010410000800080400010008080009c0082800080004180041080000000000180800080000184001280040000800080800000400080005080800000008000400000800180 6661 6737 3330 (by decide +kernel)
theorem re_c6738 : re_Good 6738 6814 := re_cert_spec 1010700 4492 0x3040d16000015592513000032001cd03c080c0c00432440c4c010170008c300e18230003208245b111001113007c801331410d0fd0c2308301f40040cc4e1143d008c150c8580113115040ee45c000804030d94080100010010439c0c030012601020004004c31030cc3810df08001345800c1030030b501100b401001c03d308033c10208021130404cf1018402d5811c0c013c4102490000f60080300c4c01000f0180803701ce010dc132bc0409c200a001003c870d208440e08f00308c0ca400c0e2c200f00100100e0f2c060eccc10030cfc003010e2cc300f1000830000c3f02833001c6008c0cf0cc0137050328cd01d3c2c80c00c000010cc0030cc0000bc4002c0001800c0f0e0080c100800c00c00f8c0c0a15c0c38cccc14786080d80c28310ce0d30c09c0cc2ccc0000cc003d09c0803cece000c0c00ce000cc0c0cf82cf32c3c8040cc103c0231cc80bd03c0d0100c0cccc80c0cc3c0c800cc0c00c1d85cc00cc0d30cc02cc0000c0c04cd10ccc08cc01c0c00c1c040c9c008c0400c030cc8c1cc4000c048cc0c40c18c080840c0c18c0dc0cc00fc8d00cd1c0c0a00c0800d00c0cc10cc0ccac008ccc004c0d1cc0080cc90cc0d00c6080c7084808c0c00c4c400cc0420c0040c8e04c0d00c41c08404cc0c04cc140cc1c844c00c00cc0c00c80c00c00c04c0480cc08c80c888c0440c00c00c04c48480c0ccc0400c00cc0ccc40080c800c80c00c0c810c0cc48c80800c00800c80c00c0c42cc00408800cec800c0c880c10c04400c8cc4163ee30ef9d71aa2f72c30c2f432924cbac316b05f093e432d32d30e326a15f2d34c38c31d32530672c3342df31df2c33e3a6b0e31431c33ff3e324e1c3ed30eb2c3367cd20c31439d36520f32c2153abf0e32c31a32d70e32431e30528a39c33e2ed34e32421622530d32c13d12d314320311023002220a110021022902150022022003524233002200300210023200204212c1120022021202310c108233822002900102024240120c1201020002021b00010211010000020110c20082010101020602020a02020082000311020000c200000e1002010004010202000240010600020200028000810000000100000000021e420400120000024000420002000202000000024200000010020204004000000000000202c100 6738 6814 3369 (by decide +kernel)
theorem re_c6815 : re_Good 6815 6889 := re_cert_spec 1022250 4543 0x470c10c1b02130000003600c7020058114400f1106c16010325d050300c0130058223405301000433054050c001a08c403d071d10080b34030570010013d200bc800030450d0d10c031c4045c0100dc0e17b0900f8121c4d981121203092c04ca000340320d4058000102b04d39809030810310e7002180c3100300c3cd00f0000b341434c18208200d0a1003d110c0c230330060410318811130c4c1317a8000c5070ccc013e01018d400174414130c3093081343181c03c0100000ec730fd0025c30c00c2c09f480010c04030c604f3c40ca401c03442c3320101130d0f2c8f0030c100300d0b80010130c200f0c10c20c00c0c4e0013c3c2038000c0cc0d00420008cc0ec0cecb11804103010704f308c0800c01c08303c2830d84cf53c80c00d0340fc108ce344e150cc00ec90c0c800c4c020dc3000d0dc0c083ccc100c8000fc00cde840f03cec0008c0d00cc001d0cc4c4f0cc01c0cc100c8c03c00c1c000cc03908000cc05c0cc9d4c40c0c40c08000cc1d04ccc00c0910808cacc00c80c88c0184cc048c09c0c0081c808c9c000801c1c0c0ccc01ec4000cc880d0cc0f1800c8478c0018c01c0cc005c0440c1080c488cc0c00cc0c5c8004e0c07c00c08c10480508c0040ec10cc0c00c0c80cc04480400c00c44c80cc0d08c0cc0cc60cccc00c00c08c0c400c0ccac80440cc84800c088c4c00c40800c00c04cc4480404cc04484c0440c00c00c00c0c840c0ccc0420c008d04d4c01408c00c40c0088ccc4400c688c0c00c10c00cc0400c8dc0cc08c00c008e5c38f30632c21e12f30d3acb1a34730ef0d71e22561e3243b632530e30d32dd2df0c7e831e32d70e30ca1d9252043bc31c36f20e32e25de073ceb543b631630d32c31e137e2631c91536d30eb0532d62f20e30c21e35d30e39832635f34eb0431e32e70631ca1c12520e30d33c3ed3ce320212021002510a11021202b60310022000300a32023002180210802202124252023f042102b00212013202108210002c14020a400a010a10800682000010010102820210090100000201021100000010021001460002c60010050002001600000a000600c20000110000024100000602020000880002000000020006010202020100004202024002200201010008000010110001410001010002010032100610024002000012014506000 6815 6889 3407 (by decide +kernel)
theorem re_c6890 : re_Good 6890 6963 := re_cert_spec 1033500 4593 0x30c000801d12000d114600b2804211130a14040751020d1440130080003060c3010e98c540003000d9b2000005a111300c0220c7c9130010c1000c33cc004d810136440039081930cd0f301045f0000211830039c1003149510d51c231c009d3020ccc7d190010004111c4ce8102204341f70412003140301500b8000d02c08035c2fc304110000b012f8040b00200c05d0bb0c001344800cd020820050c30014a01010039c09c22414308013930050f310a8402c147100d0c3fc10489000cfbc11d30cd8c0108042203cf3cc28c300ec6700d0c34c10cf0c2448c0c0e2004cb710f09f0010f2cc148be0182f00d00000e002cc60ce3810c027cc004800300800fc0c10002000d070c0013c08d00000c020b000c2c0f0ccf40c082cb0480c003c0cf808b0ec3c00cce000083a08f0dc3cd03880911c00d0cc008cac00c070cc0cacf030fce2e1c03cdf3c04e01c0c0ccccc3d3c70f0cc000d0dc04018cc048cc0d00c00c1fcccccc30cc10c0c0040c8800c00c1cc10cd0170c410cc0ec088104c8300cc0c0c0100c1901ccc00c0c10ccc08c0000c0c00cc008c8104c01c0c0081c0c8088000c0000d8908c8c14c0000cc84cc0800cc1c098088c0408c0d40c800cc0440c11c0c480cc0c00cc0c4c800cc0c0cc0080c8204c0d00c0040cc40cc0800c0cc0cc004c0c60c0088c480c40c00c0cc088c0c8c400c00c08c04c00c48808804408404800c04cc4c00c80800c008c8cc4c484084c0c48840c80400c00c00c8c880c08c00c04c80cc0cc4800408c00c0042080c8c840cc2c4c0c04c00433db0ff0cfec2d512f20d328ffe70f3ceb1e21e36f20dfa43173dd306f1cfdab2a30d32c2fe309306b1d21e32d305bcc11e73d60e31631c52d30e32ca1471f30432433e22731eb143a632620632c61e335f4430431434d30e32c32da2d30632c2941a5a0a32532630a38db2c314106a8e32c1120012023102320810423200100010007207220810009a0212001000100a320022019201120c2001128212023e022000e10012020102014000420ac042021000020812021280000201050102400101481000420201000f0001014000000100001282000208000200000100020002010040ca10020102000000001000020000020201000000001a00020202020002401202000240020400020e02000012010202000d02020200020111001032 6890 6963 3445 (by decide +kernel)
theorem re_c6964 : re_Good 6964 7041 := re_cert_spec 1044600 4642 0xf0000950c3000103f440004c92008c4741582c340100c144000204502128f020080842410441d440820cc0040000404ce5330053434550004c543054c0030474504c230348117040102c1040000cc3307360824900204f4244080243010011ec80400470c01f1043cd00804314700c40033a80220303c4400401f044001600400820f078c1778030410c35721f0c004480224e20fc0cc04b0034e04400132c0343300040fc20034ec2033730910020400c11a00030338f4040500053c130444c11333c90400c32a1c903800bd0402000404e00100c03f380f2030cf0f30c3052cc32710c334000700c3010b038d0808860703f20433ce383c72030b30030f0800340c30103000133f00200f2b2c080008000c2e4b00300b0c0030080c000600020013081330c0306c03344230083301cf30020332433c0b4f305f33020b4f823c7403020310340308747300330c70302c33023f200832387830003b408030040303703303030c3033002353302003030323303003306170202330033003030000313403004072403303e03e04333063330143203033033303403074272203302403010760003342203147033152303403003031023221003005033042332003203073251383003d0343100f3130230110320413031030050330033030032c31310033137330031330033030730010b30032030031330230230033430030212032010130330331030321033010230111031032332210310120030333230033020030810011030310033031033331010030032130420030332020a300220310300103300300308b8c3d810cade5bfb4e38c74cfbc9d814fb0b90eb8ed4cb3df9d7cf3acb087452cc30cb1c78c9c811e35874c19c38c90ef8fb4d58c704a85a4ca8c904eacb5818c34859c34c38db2878c38c14cb8df88bec19cb0cb4c98810c10c70857e18cb0c74db4c20c30cfa434c11cb0a74b36821c309f4288b29c0005808ec00c02848004808440888388f08c80848084800c1025020400a40084208c008c8188808840a44304500c408080c0800bc08080b0004000408080904000030080808480804280900390400080800080304004028000840080000090800010000500008000a080048040008000804080808080000000440040009000300040a0418004008080000090400100008000008000100000000484400044008090004000000060000000 6964 7041 3482 (by decide +kernel)
theorem re_c7042 : re_Good 7042 7117 := re_cert_spec 1056300 4694 0x182b811031c00133710420810123110470062906c11419c200e00508d0c201310413314d0162d1c304070913000c114180c3908a01130511080331000cf6400c0001043418c401cd00540101f140dd30010f111140338d0c3000c1100180f0000430ccc948c2011400c3310c00004d0028304131400b110330b600043148000d00c0310000380180cc430903800c8050441101301000480b081f0031013d1dce5c030180c00634c30c3001230047413ec103000800f0d30630c001348100a50308220109900bca03010f3e1109f0c14c04c10c3009cc3106c800cd4400cd012f0300350100fcc10d3041cc30cc100202c83cc1cc000dc0300d0222c00c0300cc0c020f0080000dc000c08e0fc5c00ccc0394d00c0000c4000c000fc8000c00cfc303000f00033e91c0ce01cd080ccc9b1cc104c0f00c100088001e0404ccc0ec00c2d2f3080002ce000f0d53cc08ce00c0d0d08f0d0ec2c00b0912c30c1cc008c00ccc14c0c0c9cc408ccc20ccc04cd080cc0d4180c80c0dc0c80c0c4000d01c0c10c0ccc88c0d00cc108c8c0cc8d0cc11c0c000cc0c00c04c0c080cc0180c018080040c4dd0c8000cc0c080c08c1900cc00cc1880c04f2c0004c0d8ccc040cc10cc0440c0080d808c80808c08c0cc00cc8423c0080c4884c0400c04ccc4808cc404c0c40cc008c0c00c01c0cc48cc0c00c00c4cc004c4c0c400c04c00cc0c08c08c18c80c80c0044cc00c08c00cc0c004484c0880c00c20c0ccc0c04c80c4040c400c20c80c88cc0c0c44c400c0ccc4800480c0082c404c0c4004088c0404cccc80800c00c00cc040080cd724a14325e0ef5c32e3ed30d30c3393ee34d30cf565ed3ce30d33eb1f30cf2f27935fb3e32cf1e70a20c72531e32b1cef2cb1e3cd204b6d31d10d33ef2c36e32d10e30c3361a530632422ef2938d32c316f2d31e32c31e32d20e32c3bd30b20732c2ba397304b2c61e30f70630821c11d2063ac31c823202d002900619022209a20132cd720016011c8070081200120138023082228a1202108012001406320110007e0e52022040020812000102400601000c00c202120e2c020201c20001020202020000000091000114020008020112820002420200018200120c0001020200000202020100001001420400420002000200000100021602000000020a020000000100c00601400400100210000000020002000102120000020002000012100001000006 7042 7117 3521 (by decide +kernel)
theorem re_c7118 : re_Good 7118 7196 := re_cert_spec 1067700 4745 0x200900000620f14310c0700d1c165c00804010c0480c1318401230c073003011e000d701611070000354200c0000ad00100304408310d000f80d024002d30400c014780c0d04321130100158131020d77011c0401003884c4300e401281003240dd42010f011201308d00300641030140e000003245c84000011bc0cc390d1c00cd0c30104130c0001101007c001c30450d0c11c0f1c0007f01400c8e11008088b14044c4c9003042c05748c00121043e04c0c83209a0c00435c2cc33010f30c50538004c008a00e00d0c30c000360d0c8c8103208a00f149c020c00c30805061010f30800430090032cd4000c941388f0a3fc200e68101f801423001cc700c071000c008000c030ccc030c070cc30c020100c040090384cf00070cd0ce03c0c34e8f4083c0c00004060c0d80c2b0cc0d90fdc3cf0002c0030fd3c0c2130c090f80b31c000fc2cc0cd2c3cc1c1c010cccec0d00c0c4d3cc0080cf03cf0d02cc00cc0080d0c04c0c0040c00cc000c0200cc000400ccc148cc0098ccc08cc0c0c00ccd0c0cc0cc0c0d0cc0810c83c0c800cd0f00c00c0c8c8cc0d00cc0c4c0cccc800cc10c0c010cc8503c00c0cc008801c0c0004c880c80118c80c0c008ce0c08c0d40cc004c0c00cc4eacc10cc3c70c0040c4184c8800c0080c400cc0800c8180cc90cccc0cc4140cc84cc0cc0c0040cc004cc800c0cc0c8004c4c00c00c08ccc840804c00c888004a0c8cc00c08c004c0c0cc00800c4cc80400c8cc04c0cc00ca0c00c40cc0c00c00c0cc08c40c0c4c0cc08ecc00c00c00c40c8080040cc00c0c8c8c008c0c00c0c8c844448cc00cc0c40a32c32e32d30a34cf2c91fecc73cf1d32ef0ef6c3363cd31e32c21e32f32d324617edd20e31d32af0d30cbe437c32eb0e32cb36305f0432831d32f3c6354b1730f20472421532530e32c22e3ed61d36c33c10570830411632910e32431670d20832c21432d30e31c3bd31e3063cc3961a730a32c31e323a0120421000120018121240310262021c0a1200f1022102120a6000110a2b00110212021c823002d10110462102924212001a06020212000a0c0a020080020602014100c200100a00000203104a2e000102c04810020202028010420a01010212080004104012020000420204000100000400c2020210001282020200020002060011020110000002001800080200010010410000000001000000000200020010021002000000c10600020110020000420 7118 7196 3559 (by decide +kernel)
theorem re_c7197 : re_Good 7197 7276 := re_cert_spec 1079550 4798 0x24001820160217f30d04e0406c073400124052c108024e0400870471c03020020b05f000005440701a0644c61004c80403430400b04032c01c444a0008e50013802033471824c01080c57404d3c540d31034480420050853840248c44434c34604c708015d0448030400fb6150c13703380423c10344cc0424044a00c8343cc01f240c0003060010cdf704230404430230c4347044141cc33104c40438470800f20000d00674310446c7280330040c301c0ec0032a040133203410800527d3173cc80800f30700f20803830004d00938c1040c011b388305028b3833cf3432c70008c0001390040080040bc31f048c0030f40f32400638c00830c23003c004000f33000300043d0000210003a9093c4137300030084b0c00320b200f2b2843302c300c00030730083038020023103c32440b08b33f043f0280733003802030024307df30344b0c0320000303003b4b030c0330303308807f01330030380829204c300823223b3333031ec320000330232020c3300333007342c030f012130023040300303200331273302033323f3301032000330033c0023016030333300643044032003390002000030300303043000038122360003043033000321003010030103303403c03331003311003003033272241003027033103f03203023033002303303302133043313703002032002313033117032383233003103033153302303223023142113013013012001032203202023303102033003201003293032001121001303033031003313183403333003031103003002002303103013003333002033301101033002003123003103033001002013313006fc34c70c62ab4c14f208f6cb4a2bf50cb0c74835e70ebacbcfe0cd2d54cb6c1bd30ea8d24c38c70cfcd9bd30c3ce58cb4c38c24853c3dc37ca0c98cb6830420ab1c9ec1ac30c708b49b8cb3c58cb4824e90e58c34c34cb0cf4cb6d18e308d0e35c30cb0860c94e33c308756b4c30ca0862c9cc28cb0878c4c800c8198804400248084008b608820848304808d80081088000400040184a0888088808402a88004830dc00482448086a08c00800080818080a09004802290a0008440c020440240808000008000407080029080008000800083c0004080010004808080200010830000028400008004904080800004008140408000104000800000400080a0808000004000400480000880008000018000408000800490400080408080810000808040800400018080008080 7197 7276 3598 (by decide +kernel)
theorem re_c7277 : re_Good 7277 7357 := re_cert_spec 1091550 4851 0x120040c0357403401ce48c224c1030650c00cc200040501442021ab30000c0284c440000c0c00cc100064c8002c42054c0341c004716d10008d40400612340c4104cc05413030014fc1401c0107010041cd70001802433400e25c31070c47800308610601c74800000041f10c0065c00cc04001414c408005c04c0000400f35310841333700403c04044cc040c434100c03400c019340a020f070430c0f70e000404a3030cc43730003410a13104cc40000f0402f4000cf20434e30302c4200040080b303410c00731840103d3340081000833170c800730f00b3c3c080b8c0500ee0730c004a0000b00dc0c228b3c07003801c30038d0302fb3080c0c0804403f000c0430330f030c03200008380c2332470a0503343c0030001c000028080020020c030f020d10400f0030ec0b300023034c8030340e410f37330300387e1302306833442b033038033b08087b300328403c080303c2301043306118003303cc320703004234203308c010013303503003010040303033330332030303813004023033303743300330030341803030030c0320244300203200332063300033036230011310403000330203304703023030350320443300034020304313031330344310027030331302300703108122104f0110710033035031020330533210032030312433010030132330013030032220a30033030031432330733114030030330012130233030113032230122430033210030032113230011310230330120011130033030335030030530033010012b30130031220022010330130010132030010b30030331033820030033030014330031231030133023030b30032834eb5d31e30bb8d5cc70eb38584af818c709b2eb5f38da4c594b48dbcb0878cb4839c97eea494b38c95c5acb4c1bc14cf8da4811cb0ce0db8e10cbac50e34828cb0cd8c18f19cb0878c9c838cb0e58ebfc18c94c70cb8910cb2c68cb4838e23d688a5830c60cd0876f38cb0cb0ea7c30c90cb8cb4c3ac3087bc84c0060084a08c808c8084a00880c60088828c00888204800d8088a0844004804f80888068018c83940005a048008c808c80ac80040082e0408044c001008000008080a1808084808404829080010080008180800090800200000040b184048380808000800082800080b0408000408000000400807140008080000000008080000088408108008000000050808080800490800060004040008004908040800080800540000880800008800384800010900800008080 7277 7357 3638 (by decide +kernel)
theorem re_c7358 : re_Good 7358 7440 := re_cert_spec 1103700 4905 0x701320048b00238c2908031d005f4001f9b0300f40413200c8102010019020810004c14431133140830070101d080f0c00130140a9102040730043000019318006d4091304c0500108334800031030010c1d630040d201d0cd1c2013f400070061804000028c00cf10000d0c2c170c4213118004cd100140a09334002010780f3c153001209050d0471000c97013000c1003894843145005c02c0f003d9700d0f15315030cd0310c5c90c0142f0c00c320dcc440001ebc0dd30c00c0009043c0e89b0010001c00c7c01033c499c3c43c3f04e0134c10ccc8e0010c0c3900148890d1000020840ccca3001803f0647fac20ec3008d33c344300127000ecd070208f0ce08a0de0100800a280c28cc030403000c400fcd00004c1a0344d0000400c00e0041ccc0040cd30ec0040c0e0800010801001c0203c0cbcc014cc012cc4314c2cc0c80c1e33c0c01c18943cd00c3cc0a0cc40bcc0d0f510ecc0ccf0dccc0834c0c0cdc100c0208c440cc06d0c158c80000c0000d91c0c0000c0c0cc0402c000cc0c80cc1c0c0340c0904c0c0ccc0c8c0300c00c08c1c0c0140c01cc80000d0800c1c044880088c10c00c1cc000c88c0c1400cc9c8c088cc0081c804ca000cc00c0c0100cc080c0100cc008cc900c1080c8c0cc0c00c4145c480cc4408c0080cc008c4c03c08808400c80400f00c4ccc4cc890cc0040cc0ccc0400c05c4cc80cc0c40c0cc0c400c408c0ce0c08cccc08480c0080cc00c8cc0ccd0c00c00c0cc00c80c04cc48804c08604c8400440c0cc04c00c00480c40cc0c0ccc0d04c1cc004c4c004e8c4cc004c8c00cc0800c04800c00c80400cecc04c0cc00820c00c48cc0c0040cc31e5953093dcb1cf29f8c36631e32e30e7a83fe3dbb1c3e5e96219a2730c2d432d305ba833662d34a32c22e32d30e32c3e532535e30431e30e20430c31e32d21d72c32c35520e30c21c36d30e30c2363153cef2c22c12f20d32c3f630f30eb0431d12d38e32471f11d20c7a4f1c32730d32c31c20db8c32832c301000320212011202300012c25300160212821000320230123b01b60a32013801120ad20210803200104292023e003201b001600e010102410202020003008200120a0302000013000a000203828002020202428200000a0200060000010a020000410006000140018610120c0000000252000a00020200021001020202001002020400020200000000020241000240010600000012060040420201000201020040000002010012000101000101000200002202021002400 7358 7440 3679 (by decide +kernel)
theorem re_c7441 : re_Good 7441 7529 := re_cert_spec 1116150 4960 0x11104c0800f00010a6080521024cd00334ec4012300004880120c8085200411cc64417d1002d740457d8004cc015040a0000d40030c00034540444cd1308415024100214430234e03041c7200093044dc50c344e0401950cc0c03404400204680420844c40101548c610000c34f3040000704430c02830180010f40033c4243c400915c3004cc0f0043b8620d23004400420070f104002280044040e3510730002d004f8030400cf6030452530300303c0020580340c170b00c30400c11c34e80133430410cf3715d000379f04c0e40500cf1400e30a39c1440ccf0831e6083cf03600cc0f33c43830fb0920001c3e000733c7020ba83030800c3b8b033c080624f0090b330823c007087003300d00b00c020820080f03340300b80cd300087030032b0c20001830002b30000030200f3300003833001803132f383233000b301413306f3004030c00bb030f43223844230002300c1f0b78340b03c0b03c52013103180323304c33230233b03f061a237230372300007f303300403023330c8030364303a32000030040324303200330303301002300130300334703200030200313333303030c01300003320021020300032203434000303002000321340f00207000223303305703b07230300300207004330303300702311333114300983300338200300203320130300310113f3223010230020370033230030030313023034030073330233034330030312313010030011030031030023330210032023032810032130231030030320332030131410123032210830020130332030030010233020030210230030030323031010333231030030033030012822330030210023030330310132030010030138c90c7acab8f8cd096bc34818ebcc98774c28fa3877c94b34cb2c788a4c38c54beac1d870df0a68caecf4ca0cf1e14c3a4348b1894d30f72898eb4838eb09d8c78838ce1c76cbcc14db4ce8c34830c90c79c34830eb0c50eb4c98c20c54cbc835c30cf845c828c60cf2e98c32c30870d7ca30eb1c784b8839d31c700848004800c008430848008008480840084000590b40004710480858004a004006c840c8144009880088008000c807580cc004481c4a004800380808080019083c00084908000408000802080058200c00002c48042800080608000008000802084000290804084000083808000500001800080008102045044400100900001a00000808104004080808000104102000180008000000040804000100080800080008080009042808000908000100040804000040000480000408 7441 7529 3720 (by decide +kernel)

theorem re_all : re_Good 6018 7529 :=
  re_c6018
    |>.trans re_c6089
    |>.trans re_c6157
    |>.trans re_c6229
    |>.trans re_c6300
    |>.trans re_c6373
    |>.trans re_c6443
    |>.trans re_c6516
    |>.trans re_c6589
    |>.trans re_c6661
    |>.trans re_c6738
    |>.trans re_c6815
    |>.trans re_c6890
    |>.trans re_c6964
    |>.trans re_c7042
    |>.trans re_c7118
    |>.trans re_c7197
    |>.trans re_c7277
    |>.trans re_c7358
    |>.trans re_c7441

end R5Range1
open R5Range1

/-- The open range of `claim` cut from below: sum at most 1 for `6018 ≤ n ≤ 7529`. -/
theorem range_ext : ∀ (n : ℕ) (A : Finset ℕ), 6018 ≤ n → n ≤ 7529 → ValidSet n A →
    ∑ a ∈ A, (1 : ℚ) / a ≤ 1 := by
  intro n A h0 h1 hV
  obtain ⟨hA, hL⟩ := hV
  by_cases hone : 1 ∈ A
  · have hA1 : A = {1} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hone, fun x hx => ?_⟩
      by_contra hne
      have h := hL 1 hone x hx (Ne.symm hne)
      rw [Nat.lcm_one_left] at h
      exact absurd (hA x hx).2 (not_le.2 h)
    rw [hA1]
    simp
  · refine le_of_lt (re_all n h0 h1 A (fun a ha => ⟨?_, (hA a ha).2⟩) hL)
    have := (hA a ha).1
    have : a ≠ 1 := fun e => hone (e ▸ ha)
    omega
