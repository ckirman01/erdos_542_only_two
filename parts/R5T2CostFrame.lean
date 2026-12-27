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
import parts.R5ScanFrame
import parts.R5T2Frame

/-!
# R5T2CostFrame (task t83, package P2 part 1), module `parts.r5p2a.R5T2CostFrame`   imports R5Rc, R5ScanFrame, R5T2Frame (+ Mathlib)

FRAME of the cost scan F_1(6n) <= 0.99995 for n = 90001..180000, table 2 (rt2Table, rt2Band of R5T2Frame).  Text: parts/t2cost/Frame.lean (the frame that
Start B3 B6 t2costb/M9 M12 M15 costt2c/C18 C21 C24 each copied); the data, W2, rcF, `Fn`, `Fn_nonneg`, `Fn_ext`, `Phi` are NOT copied: R5T2Frame (data, `R5T2.*`)
and R5ScanFrame (`R5SF.Fn 10000` = `R5T2.Fn2`, `R5SF.Phi 10000`, `R5SF.Fn_succ`).  ALL names are in namespace `R5T2Cost` (the leaf modules `open R5T2Cost`).
Units: 1e17.  `Fn2 rt2Wx 1 t = F_1(t)`.  Bound B = 99995000000000000.  Scan by windows between events (scanL), 100 windows per block (windows of 192, 96 or less).
The START value is V0 = startV 540000 = 99908322211108175 (direct sum of 90000 terms in 9 chunks of 10000, rounded up): `1e17*F(540000) <= V0`.
MODEL of an end-value statement: `(100000000000000000 : ℚ) * Fn2 rt2Wx 1 596352 ≤ (99916257174461484 : ℕ)` and every block i is a theorem
`Seg T_i V_i T_(i+1) V_(i+1)` (`blk_step lens_i ...`) where `Seg T0 V0 T1 V1 := (1e17*F(T0) <= V0) -> (forall t, T0<t<=T1 -> 1e17*F(t) <= B) /\ 1e17*F(T1) <= V1`.
A leaf ends with `seg_file : Seg Ta Va Tb Vb` (chaining `Seg_trans`), R5T2Cost0 also proves `start_bound` and `first_file`.
Final use: `cost_of_bound T0 T1 h n : T0 < 6n -> 6n <= T1 -> rcF 6 420 W2 1 (6 * n) <= 99995 / 100000`.
`Fn_succ` is re-derived from `R5SF.Fn_succ` with the step ends `ends6000 = 6 .. 6000` (R5SF form: list of ends); everything below it is the text of the old frame.
SPLIT TABLE (26 blocks, t = 540001..1080000, n = 90001..180000):
  R5T2Cost0: block 0-2 (540000, 596352] + start  | Cost1 (B3): 3-5 (596352, 652896] | Cost2 (B6): 6-8 (652896, 710496] | Cost3 (M9): 9-11 (710496, 768096]
  Cost4 (M12): 12-14 (768096, 825696] | Cost5 (M15): 15-17 (825696, 883296] | Cost6 (C18): 18-20 (883296, 940896] | Cost7 (C21): 21-23 (940896, 1021344]
  Cost8 (C24): 24-25 (1021344, 1080000].
-/

namespace R5T2Cost

open R5T2

theorem rt2_row_small : ∀ g ∈ rt2Divs, ∀ e ∈ rt2RowOf g, e.2.1 < 60 := by decide +kernel

theorem bv_mono (l : List (Nat × Nat)) (acc s s' : ℕ) (h : ∀ e ∈ l, e.1 ≤ s') (hs : s' ≤ s) :
    rt2BandVal l s acc = rt2BandVal l s' acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 := h (b, v) (List.mem_cons_self ..)
    simp only at h1
    unfold rt2BandVal
    rw [if_pos h1, if_pos (by omega)]
    exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))

theorem band_end : rt2BandVal rt2Band 6000 0 = 0 := by decide +kernel
theorem band_le : ∀ e ∈ rt2Band, e.1 ≤ 6000 := by decide +kernel

theorem band_big (s : ℕ) (hs : 6000 ≤ s) : rt2BandVal rt2Band s 0 = 0 := by
  rw [bv_mono rt2Band 0 s 6000 band_le hs]; exact band_end

theorem Wx_eq_W : ∀ g, g ∣ 420 → ∀ s, rt2Wx g s = rt2W g s :=
  fun g hg s => rt2Wx_eq g (mem_divs g hg) s

theorem Wx_lo : ∀ g, g ∣ 420 → ∀ s, s < 6 → rt2Wx g s = 0 :=
  fun g hg s hs => rt2Wx_lo g (mem_divs g hg) s hs

theorem Wx_hi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → rt2Wx g s = 0 := by
  intro g hg s hs
  unfold rt2Wx
  rw [if_neg (by omega)]
  by_cases h1 : g = 1
  · rw [if_pos h1]; exact band_big s hs
  · rw [if_neg h1]

/-- `rcF` for `W2` is `Fn2 rt2Wx` (all `d`: `rt2Wx` has the band of `d = 1`). -/
theorem rcF_eq_Fn (d t : ℕ) : rcF 6 420 W2 d t = Fn2 rt2Wx d t := by
  unfold rcF Fn2 R5SF.Fn
  have hI : Finset.Icc 1 (t / 6) = Finset.Ico 1 (t / 6 + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  unfold W2
  rw [show d * (1 + j) = (j + 1) * d by ring, add_comm 1 j,
    Wx_eq_W _ (Nat.gcd_dvd_right _ _)]
  push_cast
  rw [div_div]

theorem Fn_nonneg (W : ℕ → ℕ → ℕ) (d t : ℕ) : 0 ≤ Fn2 W d t := R5SF.Fn_nonneg 10000 W d t

/-- the step ends `6 .. 6000` as a list -/
def ends6000 : List ℕ := (List.range 5995).map (6 + ·)

theorem ends6000_nodup : ends6000.Nodup :=
  List.Nodup.map (fun a b h => by simpa using h) (List.nodup_range)

theorem lsum_range (g : ℕ → ℚ) : ∀ n : ℕ, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem Fn_succ (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t : ℕ) :
    Fn2 W d (t + 1) = Fn2 W d t + ∑ i ∈ Finset.range 5995,
      (if (6 + i) ∣ (t + 1) then R5SF.Phi 10000 W d (t + 1) ((t + 1) / (6 + i)) else 0) := by
  have hE : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ ends6000 → W g s = W g (s - 1) := by
    intro g hg s h6 hn
    have h6001 : 6001 ≤ s := by
      by_contra hc
      exact hn (List.mem_map.2 ⟨s - 6, List.mem_range.2 (by omega), by omega⟩)
    rw [hhi g hg s (by omega), hhi g hg (s - 1) (by omega)]
  have := R5SF.Fn_succ 10000 W ends6000 ends6000_nodup hlo hE d t
  show R5SF.Fn 10000 W d (t + 1) = R5SF.Fn 10000 W d t + _
  rw [this, add_right_inj]
  unfold ends6000
  rw [List.map_map, lsum_range]
  exact Finset.sum_congr rfl (fun i _ => rfl)


/-- `sumR f k = f 0 + ... + f (k-1)`; written with `Nat.rec` (the kernel runs it about 4 times faster than
the structural-recursion compilation). -/
noncomputable def sumR (f : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 0 (fun k ih => ih + f k) k

theorem sumR_cast (f : ℕ → ℕ) (k : ℕ) : ((sumR f k : ℕ) : ℚ) = ∑ i ∈ Finset.range k, (f i : ℚ) := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    have : sumR f (k + 1) = sumR f k + f k := rfl
    rw [this, Nat.cast_add, ih, Finset.sum_range_succ]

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


def Psi (W : ℕ → ℕ → ℕ) (d h m : ℕ) : ℚ :=
  ((W (Nat.gcd (m * d) 420) h : ℚ) - (W (Nat.gcd (m * d) 420) (h - 1) : ℚ)) / (10000 * (m : ℚ))

theorem Phi_eq_Psi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hdv : h ∣ N) (hN : 0 < N) :
    R5SF.Phi 10000 W d N (N / h) = Psi W d h (N / h) := by
  have hdd : N / (N / h) = h := Nat.div_div_self hdv (by omega)
  unfold R5SF.Phi Psi
  rw [hdd]
  norm_num

theorem ite_Phi (W : ℕ → ℕ → ℕ) (d N h : ℕ) (hN : 0 < N) :
    (if h ∣ N then R5SF.Phi 10000 W d N (N / h) else 0) = (if h ∣ N then Psi W d h (N / h) else 0) := by
  by_cases hdv : h ∣ N
  · rw [if_pos hdv, if_pos hdv, Phi_eq_Psi W d N h hdv hN]
  · rw [if_neg hdv, if_neg hdv]

/-! ## Window lemma: `F(t0 + L) = F(t0) + ` all jumps at multiples of the step ends in `(t0, t0+L]` -/

theorem Fn_succ' (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t : ℕ) :
    Fn2 W d (t + 1) = Fn2 W d t + ∑ h ∈ Finset.Icc 6 6000,
      (if h ∣ t + 1 then Psi W d h ((t + 1) / h) else 0) := by
  rw [Fn_succ W hlo hhi d t, add_right_inj]
  have hI : Finset.Icc 6 6000 = Finset.Ico 6 6001 := by ext; simp; omega
  rw [hI, Finset.sum_Ico_eq_sum_range (fun h => if h ∣ t + 1 then Psi W d h ((t + 1) / h) else 0) 6 6001]
  have e : (6001 : ℕ) - 6 = 5995 := rfl
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  rw [ite_Phi W d (t + 1) (6 + i) (by omega)]

/-- all the jumps in `(t0, t1]`. -/
def EV (W : ℕ → ℕ → ℕ) (d t0 t1 : ℕ) : ℚ :=
  ∑ h ∈ Finset.Icc 6 6000, ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), Psi W d h k

theorem EV_succ (W : ℕ → ℕ → ℕ) (d t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    EV W d t0 (t1 + 1) = EV W d t0 t1 + ∑ h ∈ Finset.Icc 6 6000,
      (if h ∣ t1 + 1 then Psi W d h ((t1 + 1) / h) else 0) := by
  unfold EV
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have hh6 : 6 ≤ h := (Finset.mem_Icc.1 hh).1
  have hab : t0 / h ≤ t1 / h := Nat.div_le_div_right h01
  have hs : (t1 + 1) / h = t1 / h + if h ∣ t1 + 1 then 1 else 0 := Nat.succ_div
  by_cases hdv : h ∣ t1 + 1
  · have hs1 : (t1 + 1) / h = t1 / h + 1 := by rw [hs, if_pos hdv]
    rw [if_pos hdv, hs1, Finset.sum_Ioc_succ_top hab]
  · rw [if_neg hdv] at hs ⊢
    rw [hs]; simp

theorem EV_zero (W : ℕ → ℕ → ℕ) (d t0 : ℕ) : EV W d t0 t0 = 0 := by
  unfold EV; simp

theorem Fn_window (W : ℕ → ℕ → ℕ) (hlo : ∀ g, g ∣ 420 → ∀ s, s < 6 → W g s = 0)
    (hhi : ∀ g, g ∣ 420 → ∀ s, 6000 ≤ s → W g s = 0) (d t0 : ℕ) :
    ∀ L, Fn2 W d (t0 + L) = Fn2 W d t0 + EV W d t0 (t0 + L) := by
  intro L
  induction L with
  | zero => simp [EV_zero]
  | succ L ih =>
    rw [show t0 + (L + 1) = t0 + L + 1 by ring, Fn_succ' W hlo hhi, EV_succ W d t0 (t0 + L) (by omega), ih]
    ring

/-! ## The kernel part: packed jump tables, event sums -/

theorem sumR_nat (f : ℕ → ℕ) (k : ℕ) : sumR f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    have : sumR f (k + 1) = sumR f k + f k := rfl
    rw [this, ih, Finset.sum_range_succ]

theorem sum_Ioc_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a c : ℕ) :
    ∑ i ∈ Finset.range c, f (a + 1 + i) = ∑ k ∈ Finset.Ioc a (a + c), f k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show a + (c + 1) = (a + c) + 1 by ring,
      Finset.sum_Ioc_succ_top (by omega)]
    rw [show a + 1 + c = a + c + 1 by ring]

theorem sum_Ioc_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.range (b - a), f (a + 1 + i) = ∑ k ∈ Finset.Ioc a b, f k := by
  have := sum_Ioc_shift f a (b - a)
  rwa [show a + (b - a) = b by omega] at this

def gcls (g : ℕ) : ℕ := Nat.land (Nat.shiftRight R5T2.IDX (5 * g)) 31

def fld (x g : ℕ) : ℕ := Nat.land (Nat.shiftRight x (15 * gcls g)) 32767

def posE (pp d k : ℕ) : ℕ := (fld pp (Nat.gcd (k * d) 420) * 10000000000000 + (k - 1)) / k

def negE (nn d k : ℕ) : ℕ := fld nn (Nat.gcd (k * d) 420) * 10000000000000 / k

noncomputable def evP (t0 t1 d h pp : ℕ) : ℕ := sumR (fun i => posE pp d (t0 / h + 1 + i)) (t1 / h - t0 / h)
noncomputable def evN (t0 t1 d h nn : ℕ) : ℕ := sumR (fun i => negE nn d (t0 / h + 1 + i)) (t1 / h - t0 / h)

/-- the step ends `h` (jump of some `W_g` at `h`), with the packed positive and negative parts
(15 bits per divisor class). -/
def Hs : List (ℕ × ℕ × ℕ) := [
  (6, 1035828704399753983018742674287612855561086378192804960002105497002932757451503330262986211093583441070434065, 0),
  (7, 397723350962625992359788123644921060155373765095346831430676857035403372499631073557375063272661056350257152, 142285319254814140936484026378675701170098157157139125091685479228923653701553356800),
  (8, 7510551644887535519326574148980367986393353922611178435343604547162036940263909333828680810496, 207570285796535987801112889583742789584837795786897550553264597410884156233337912522964992),
  (9, 1771674009600, 358371237366060928578656462811335359257769543035448025635386728878984462441350943073315065313664754030673920),
  (10, 2786895119804292973809267130003661400251655904851164996795812919830517963834470825984, 358368953305597651382598735643934789257660970313882707930303892481174025847822085501246291780351380431044608),
  (11, 19191697386382238148460544, 242407286393343667223592056857258354723373985465550995265945109508464139564235183870357143552),
  (12, 0, 517916461803236989242687616873731492250448474153864407674875922617030257080096197959556096788264290494976904),
  (13, 25648191590960633026291401189053478834326828744515127130063310829495554714632192, 18426612643468023992712058412443721361074875382366208),
  (14, 36935126933996376518693810669216894022882887858880584299111946041425920, 198895402887491674111375504260688978486267435574233003939415755546842051219075472884557863091830716697215700),
  (15, 279073928757824593818814749317525484658484115775210227851501363665897790394737183654779289600, 123794003928538027489912422400),
  (16, 103820702845258463669502359060487632781944604574165425878324045231909783741986685189160960, 279073928757824593818851684444459481035002809585879444745524247139302308465745738937030148096),
  (17, 36183818732914580036321896294252544, 7808618320704200054594243368510725009854689292314319438072970387808111588830963826688),
  (18, 1200888094510765070839394249809404466270460063774503115040337432816708246415649800192, 103816225600545912184534224363126674861160101988327470805522046158069836464405574528896208),
  (19, 534992800398158109328540961335066973135432856370825831993757807589833028742686965760, 0),
  (20, 13117824080863570490665155208671715932303563141141424175173144151832357470895603392909096340658441651486720, 85570870721536130708273105886200307758124296397146979870962656751911610),
  (21, 65610822082125154569653583872, 13117824080863423824076595006568413413946710025755080684929406611163851159247704090276781893955536532209963),
  (22, 26798186987147735955899012996497512889595321556005504290285688828461755, 146666590296082998211328089565475227595705724343947410045802112353515453582960243237120376832),
  (24, 171519180696412370373671617064260447525793922559270463709896601210191872, 1723212534860493411359821660309),
  (25, 2264714504259702464776980688268933248733026462796580535635847612989440, 67080641557180114797218299637909141952971931648),
  (26, 88489356947789267692567686832861623669073739776, 124986391733129414810101233364382292075129307874201266469619481467420672),
  (27, 380581626112244075170917328426453198944185679880216017711906468745804159617456132456596969321459089408, 88489356947780262302703665491193391089469882918),
  (28, 12852921905342462994031424029047589929309569405289161995423782543682149894062080, 114795452908727424245692150240529587408347180066564711136847829586149376),
  (29, 0, 3187590725001048825385361816472663313655524056223407144960),
  (30, 417370271508527815369019676403939503569161466852015464749926699827838426210443460608, 380581626112244074840828240440408718315437499670756157491043271035565367954499726101491535833410306048),
  (31, 10546435989861396360828254055323620812230291068846287830968566079188436036517467521400544077807616, 1846355183224909596429295439892411471983332733243118808625266428039789543424),
  (32, 28633003552779632118181252141547094613867075704306564272634575269658624, 722809421899264495066701301823670841979758727117985983097623762936897987668525187072),
  (33, 291191176335595783738576043409623748003273399804004139008, 10546435989861421023616924930593248968276968708335147439056352259267931562270517895658754249949184),
  (34, 4368862807829129811629709438552535825607239389346968020975616, 366947516573827513088504167686056311699683445004571310432125452288),
  (35, 7753176881390080269940241423830739123699712, 4368862807829129811629709438552771037010344569458028821086208),
  (36, 120298789863065656371686148034591113655078784816558869885942013156035867466014636366060996086138996196, 183433463418318390460725374318687551488),
  (37, 1178906594175122861754144210765282982652148711424, 444286230476725631381841679290551122084052359346368897881689030656),
  (38, 9435981333502723928133455280456870735773000547889200368386263587225600, 120298789863065656371686148034541830401946987123992628937833474304015012472742529008160651579190411264),
  (39, 18971375900641885458197870183823426822714860538849049391623319995356007823046606848, 16984792738320749365664300016249746018551789568311081041880185703596032),
  (40, 5447225444031503359363574497724128824159500705114797410462820518348085906304682791536197103801695356190720, 18971375900642047217877873087662194824770276405402591835091266616646703246758380221),
  (41, 1629628783211354346034648196572835665754883595999605935268174971049721273269821082019542597632, 51380916937414555718153603256429194194521686016),
  (42, 854016865249705935878429005747272943920272844484213727567028420608, 5447225444033132988146290699159156760717852337115041066930595118167616322061286348824712419952945385538343),
  (43, 0, 495152911006753211312981277047497375950370592654166223235405042393780289845992620032),
  (44, 2079262798786325070507481492859418421197067135966124143430207457909989759536049684480, 43242097274985361343855539741786112),
  (45, 1510626413443583226062323984031422285013680164496744708190695849984, 2079262798786325070003957098319129372297646566103574888905482085333400217254874841088),
  (46, 2085924841690211268663975570392467273556399114933645805415928791378474130132704585176800296960, 2014150807983872274961756575389404444382090480879935404794101891072),
  (47, 0, 2085924841690211268663975570392467273556399114933701731503497265410603957495573372026816036864),
  (48, 343381903801620607705824217819309352947960286624004090898488296853609545637520474112, 688294138250287644672),
  (49, 2899963215158453526047445755027742842878859990335488, 343381903801620607705824217819309352245746538150783727548537960304199117060171628544),
  (50, 115924288413499632572266720596882421812757875363293999192463440234494345596145517362246671422806786550, 2899961787910760823900657703588328980152824088231936),
  (51, 626055404721182220242299313348085714972995172661090755829312378813324822966802841600, 115924288413499631991742618037233932363717979837340259834198954643773681023866538324253487941458624512),
  (52, 11863549778295651529561577412700795949395784070393413313306869832351744, 1206579507280823915141386805000219636464459562023193813454308298288511726722375221750),
  (53, 4259671573410147456944676524892859739570137666818473527641202753536000, 1816637031282611470573339922168263673721067495925252507174264897536),
  (54, 1881960489732381391704473274743609390973288377233986120126898541349893902963633094656, 22915954667078390194854250965110444186658662867730612800697764168073216),
  (55, 1324202038340085465628108796612222160484157713980648302191051476882362444075665195008, 15090112745116842795416754958794752),
  (56, 65617521743490357731175066813528640960595084545111664247160071851324129720756939290823050415907274752, 3206162528072466857332582071355831551457411376968724365976150473633572049480214118400),
  (57, 14127012053586935300905202253821154403727974870225550495895928075976704, 65617521743490357731175066813528640960595084545111664247195221658697594980278852034272321556957265920),
  (58, 128349355471054071288087596239473339388653397519419229341191503872, 14127012053586935300904347341033783682786346115406438084497685056847872),
  (59, 2403673328715726989056087419939466433547710516435259062265574269773579533577980215296, 128349355471054071573571587689751326777897752335276135719072956416),
  (60, 0, 2403673328715726989056087419939466434117241669291671836016790901885324033264134914048),
  (1200, 56, 0),
  (1248, 85, 0),
  (1297, 63, 0),
  (1348, 0, 6),
  (1401, 0, 43),
  (1457, 29, 0),
  (1515, 0, 24),
  (1575, 8, 0),
  (1638, 0, 25),
  (1703, 0, 30),
  (1771, 0, 11),
  (1841, 0, 13),
  (1914, 46, 0),
  (1990, 11, 0),
  (2069, 0, 29),
  (2151, 0, 10),
  (2419, 0, 23),
  (2515, 23, 0),
  (2615, 0, 51),
  (2719, 6, 0),
  (2827, 21, 0),
  (3057, 0, 25),
  (3179, 38, 0),
  (3306, 21, 0),
  (3438, 0, 15),
  (3575, 3, 0),
  (3718, 0, 39),
  (3866, 0, 23),
  (4020, 0, 14),
  (4180, 3, 0),
  (4347, 2, 0),
  (4700, 30, 0),
  (4888, 0, 4),
  (5083, 0, 16),
  (5286, 0, 15),
  (5497, 7, 0),
  (5716, 27, 0),
  (5944, 0, 15),
  (6000, 0, 48)
]

noncomputable def PL (t0 t1 d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evP t0 t1 d e.1 e.2.1 + PL t0 t1 d r

noncomputable def NL (t0 t1 d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | e :: r => evN t0 t1 d e.1 e.2.2 + NL t0 t1 d r

def okE (e : ℕ × ℕ × ℕ) : Bool :=
  rt2Divs.all fun g => decide (rt2Wx g e.1 + fld e.2.2 g = rt2Wx g (e.1 - 1) + fld e.2.1 g)

theorem Hs_ok : Hs.all okE = true := by decide +kernel
theorem Hs_range : Hs.all (fun e => decide (6 ≤ e.1 ∧ e.1 ≤ 6000)) = true := by decide +kernel
theorem Hs_nodup : (Hs.map (fun e => e.1)).Nodup := by decide +kernel

def okS (i : ℕ) : Bool := decide (i < 6) || Hs.any (fun e => e.1 == i) ||
    rt2Divs.all (fun g => decide (rt2Wx g i = rt2Wx g (i - 1)))

theorem comp_small : ∀ i, i < 61 → okS i = true := by decide +kernel

theorem band_in : ∀ e ∈ rt2Band, e.1 ≤ 60 ∨ Hs.any (fun x => x.1 == e.1) = true ∨
    rt2BandVal rt2Band e.1 0 = rt2BandVal rt2Band (e.1 - 1) 0 := by decide +kernel

theorem bv_step (l : List (Nat × Nat)) (acc i : ℕ) (hi : 1 ≤ i) (h : ∀ e ∈ l, e.1 ≠ i) :
    rt2BandVal l i acc = rt2BandVal l (i - 1) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, v⟩ := e
    have h1 : b ≠ i := h (b, v) (List.mem_cons_self ..)
    unfold rt2BandVal
    by_cases hb : b ≤ i - 1
    · rw [if_pos (by omega), if_pos hb]
      exact ih v (fun e he => h e (List.mem_cons_of_mem _ he))
    · rw [if_neg (by omega), if_neg hb]

theorem Hs_comp (h : ℕ) (h6 : 6 ≤ h) (h60 : h ≤ 6000) (hn : h ∉ Hs.map (fun e => e.1)) :
    ∀ g ∈ rt2Divs, rt2Wx g h = rt2Wx g (h - 1) := by
  have h2 : Hs.any (fun e => e.1 == h) = false := by
    rw [Bool.eq_false_iff]
    intro hh
    rw [List.any_eq_true] at hh
    obtain ⟨e, he, hee⟩ := hh
    apply hn
    rw [List.mem_map]
    exact ⟨e, he, by simpa using hee⟩
  intro g hg
  by_cases hs : h < 61
  · have h1 := comp_small h hs
    unfold okS at h1
    simp only [h2, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · omega
    · simpa using (List.all_eq_true.1 h1) g hg
  · unfold rt2Wx
    simp only [show ¬ h < 60 by omega, show ¬ h - 1 < 60 by omega, if_false]
    by_cases hg1 : g = 1
    · simp only [hg1, if_true]
      by_cases hb : ∃ e ∈ rt2Band, e.1 = h
      · obtain ⟨e, he, hne⟩ := hb
        rcases band_in e he with h3 | h3 | h3
        · omega
        · rw [hne, h2] at h3; exact absurd h3 (by decide)
        · rw [hne] at h3; exact h3
      · push_neg at hb
        exact bv_step rt2Band 0 h (by omega) hb
    · simp only [hg1, if_false]

/-! ## Soundness of the event sums -/

theorem term_bound (d h pp nn k : ℕ) (hk : 0 < k)
    (hok : ∀ g ∈ rt2Divs, rt2Wx g h + fld nn g = rt2Wx g (h - 1) + fld pp g) :
    (100000000000000000 : ℚ) * Psi rt2Wx d h k ≤ (posE pp d k : ℚ) - (negE nn d k : ℚ) := by
  have hg := mem_divs (Nat.gcd (k * d) 420) (Nat.gcd_dvd_right _ _)
  have h1 := hok _ hg
  unfold Psi posE negE
  generalize Nat.gcd (k * d) 420 = g at *
  have p1 := ceil_ge (fld pp g * 10000000000000) k hk
  have p2 := floor_le (fld nn g * 10000000000000) k hk
  push_cast at p1 p2
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have h1q : (rt2Wx g h : ℚ) + fld nn g = rt2Wx g (h - 1) + fld pp g := by exact_mod_cast h1
  have e : (100000000000000000 : ℚ) * (((rt2Wx g h : ℚ) - rt2Wx g (h - 1)) / (10000 * (k : ℚ))) =
      (fld pp g : ℚ) * 10000000000000 / k - (fld nn g : ℚ) * 10000000000000 / k := by
    have : (rt2Wx g h : ℚ) - rt2Wx g (h - 1) = (fld pp g : ℚ) - fld nn g := by linarith
    rw [this]; field_simp; ring
  rw [e]
  linarith

theorem evP_eq (t0 t1 d h pp : ℕ) (h01 : t0 ≤ t1) :
    evP t0 t1 d h pp = ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), posE pp d k := by
  unfold evP; rw [sumR_nat]
  exact sum_Ioc_eq (fun k => posE pp d k) _ _ (Nat.div_le_div_right h01)

theorem evN_eq (t0 t1 d h nn : ℕ) (h01 : t0 ≤ t1) :
    evN t0 t1 d h nn = ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), negE nn d k := by
  unfold evN; rw [sumR_nat]
  exact sum_Ioc_eq (fun k => negE nn d k) _ _ (Nat.div_le_div_right h01)

theorem entry_bound (d h pp nn : ℕ)
    (hok : ∀ g ∈ rt2Divs, rt2Wx g h + fld nn g = rt2Wx g (h - 1) + fld pp g) (t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    (100000000000000000 : ℚ) * ∑ k ∈ Finset.Ioc (t0 / h) (t1 / h), Psi rt2Wx d h k ≤
      (evP t0 t1 d h pp : ℚ) - (evN t0 t1 d h nn : ℚ) := by
  rw [evP_eq t0 t1 d h pp h01, evN_eq t0 t1 d h nn h01, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have := (Finset.mem_Ioc.1 hk).1
  exact term_bound d h pp nn k (Nat.lt_of_le_of_lt (Nat.zero_le _) this) hok

theorem list_bound (d t0 t1 : ℕ) (h01 : t0 ≤ t1) : ∀ l : List (ℕ × ℕ × ℕ), l.all okE = true →
    (100000000000000000 : ℚ) * (l.map (fun e => ∑ k ∈ Finset.Ioc (t0 / e.1) (t1 / e.1),
      Psi rt2Wx d e.1 k)).sum ≤ (PL t0 t1 d l : ℚ) - (NL t0 t1 d l : ℚ) := by
  intro l
  induction l with
  | nil => intro _; simp [PL, NL]
  | cons e r ih =>
    intro hall
    rw [List.all_cons, Bool.and_eq_true] at hall
    have hok : ∀ g ∈ rt2Divs, rt2Wx g e.1 + fld e.2.2 g = rt2Wx g (e.1 - 1) + fld e.2.1 g := by
      have := hall.1
      unfold okE at this
      rw [List.all_eq_true] at this
      intro g hg
      simpa using this g hg
    have h1 := entry_bound d e.1 e.2.1 e.2.2 hok t0 t1 h01
    have h2 := ih hall.2
    rw [List.map_cons, List.sum_cons, mul_add]
    have : (PL t0 t1 d (e :: r) : ℚ) - (NL t0 t1 d (e :: r) : ℚ) =
        ((evP t0 t1 d e.1 e.2.1 : ℚ) - (evN t0 t1 d e.1 e.2.2 : ℚ)) +
        ((PL t0 t1 d r : ℚ) - (NL t0 t1 d r : ℚ)) := by
      simp only [PL, NL]; push_cast; ring
    rw [this]
    linarith

theorem EV_bound (d t0 t1 : ℕ) (h01 : t0 ≤ t1) :
    (100000000000000000 : ℚ) * EV rt2Wx d t0 t1 ≤ (PL t0 t1 d Hs : ℚ) - (NL t0 t1 d Hs : ℚ) := by
  have hsub : (Hs.map (fun e => e.1)).toFinset ⊆ Finset.Icc 6 6000 := by
    intro h hh
    rw [List.mem_toFinset, List.mem_map] at hh
    obtain ⟨e, he, rfl⟩ := hh
    have := List.all_eq_true.1 Hs_range e he
    simp only [decide_eq_true_eq] at this
    exact Finset.mem_Icc.2 this
  have hEV : EV rt2Wx d t0 t1 = (Hs.map (fun e => ∑ k ∈ Finset.Ioc (t0 / e.1) (t1 / e.1),
      Psi rt2Wx d e.1 k)).sum := by
    unfold EV
    rw [← Finset.sum_subset hsub]
    · rw [List.sum_toFinset _ Hs_nodup, List.map_map]; rfl
    · intro h hh hn
      apply Finset.sum_eq_zero
      intro k _
      have hn' : h ∉ Hs.map (fun e => e.1) := by
        intro hc; exact hn (List.mem_toFinset.2 hc)
      have h6 := (Finset.mem_Icc.1 hh).1
      have h60 := (Finset.mem_Icc.1 hh).2
      have hg := mem_divs (Nat.gcd (k * d) 420) (Nat.gcd_dvd_right _ _)
      have := Hs_comp h h6 h60 hn' _ hg
      unfold Psi
      generalize Nat.gcd (k * d) 420 = g at *
      have hq : (rt2Wx g h : ℚ) = rt2Wx g (h - 1) := by exact_mod_cast this
      rw [hq]; simp
  rw [hEV]
  exact list_bound d t0 t1 h01 Hs (by simpa using Hs_ok)

theorem PL_mono (t0 t1 t1' d : ℕ) (h01 : t0 ≤ t1) (h : t1 ≤ t1') :
    ∀ l : List (ℕ × ℕ × ℕ), PL t0 t1 d l ≤ PL t0 t1' d l := by
  intro l
  induction l with
  | nil => simp [PL]
  | cons e r ih =>
    simp only [PL]
    apply Nat.add_le_add _ ih
    rw [evP_eq _ _ _ _ _ h01, evP_eq _ _ _ _ _ (le_trans h01 h)]
    apply Finset.sum_le_sum_of_subset
    exact Finset.Ioc_subset_Ioc_right (Nat.div_le_div_right h)

theorem window_sound (d t0 L V : ℕ) (hV : (100000000000000000 : ℚ) * Fn2 rt2Wx d t0 ≤ (V : ℚ)) :
    (∀ t, t0 ≤ t → t ≤ t0 + L →
      (100000000000000000 : ℚ) * Fn2 rt2Wx d t ≤ ((V + PL t0 (t0 + L) d Hs : ℕ) : ℚ)) ∧
    (100000000000000000 : ℚ) * Fn2 rt2Wx d (t0 + L) ≤
      ((V + PL t0 (t0 + L) d Hs - NL t0 (t0 + L) d Hs : ℕ) : ℚ) := by
  constructor
  · intro t ht0 ht1
    obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le ht0
    rw [Fn_window rt2Wx Wx_lo Wx_hi d t0 L']
    have h1 := EV_bound d t0 (t0 + L') (by omega)
    have h2 : PL t0 (t0 + L') d Hs ≤ PL t0 (t0 + L) d Hs := PL_mono t0 _ _ d (by omega) (by omega) Hs
    have h3 : (PL t0 (t0 + L') d Hs : ℚ) ≤ (PL t0 (t0 + L) d Hs : ℚ) := by exact_mod_cast h2
    have h4 : (0 : ℚ) ≤ (NL t0 (t0 + L') d Hs : ℚ) := by positivity
    push_cast
    linarith
  · rw [Fn_window rt2Wx Wx_lo Wx_hi d t0 L]
    have h1 := EV_bound d t0 (t0 + L) (by omega)
    have hnn : 0 ≤ Fn2 rt2Wx d (t0 + L) := Fn_nonneg rt2Wx d (t0 + L)
    rw [Fn_window rt2Wx Wx_lo Wx_hi d t0 L] at hnn
    by_cases hle : NL t0 (t0 + L) d Hs ≤ V + PL t0 (t0 + L) d Hs
    · rw [Nat.cast_sub hle, Nat.cast_add]
      linarith
    · exfalso
      have h2 : (V : ℚ) + (PL t0 (t0 + L) d Hs : ℚ) < (NL t0 (t0 + L) d Hs : ℚ) := by
        exact_mod_cast (by omega : V + PL t0 (t0 + L) d Hs < NL t0 (t0 + L) d Hs)
      linarith

noncomputable def scanL (B d : ℕ) : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, V => some V
  | L :: ls, t0, V =>
    if V + PL t0 (t0 + L) d Hs ≤ B then
      scanL B d ls (t0 + L) (V + PL t0 (t0 + L) d Hs - NL t0 (t0 + L) d Hs)
    else none

theorem scanL_sound (B d : ℕ) : ∀ (l : List ℕ) (t0 V V' : ℕ),
    (100000000000000000 : ℚ) * Fn2 rt2Wx d t0 ≤ (V : ℚ) → scanL B d l t0 V = some V' →
    (∀ t, t0 < t → t ≤ t0 + l.sum → (100000000000000000 : ℚ) * Fn2 rt2Wx d t ≤ (B : ℚ)) ∧
    (100000000000000000 : ℚ) * Fn2 rt2Wx d (t0 + l.sum) ≤ (V' : ℚ) := by
  intro l
  induction l with
  | nil =>
    intro t0 V V' hV h
    simp only [scanL, Option.some.injEq] at h
    subst h
    simp only [List.sum_nil, Nat.add_zero]
    exact ⟨fun t h1 h2 => by omega, hV⟩
  | cons L ls ih =>
    intro t0 V V' hV h
    simp only [scanL] at h
    split_ifs at h with hc
    obtain ⟨hw1, hw2⟩ := window_sound d t0 L V hV
    obtain ⟨ih1, ih2⟩ := ih (t0 + L) _ V' hw2 h
    rw [List.sum_cons, ← Nat.add_assoc]
    refine ⟨?_, ih2⟩
    intro t ht1 ht2
    by_cases htl : t ≤ t0 + L
    · have := hw1 t (by omega) htl
      have hc' : ((V + PL t0 (t0 + L) d Hs : ℕ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast hc
      linarith
    · exact ih1 t (by omega) (by omega)

/-! ## The start value: `F(540000)` by the direct sum (chunks of 10000 terms), rounded up -/

/-- packed `rt2Wx g s`, `s < 60` (15 bits, 900 bits per divisor class). -/
def PK : ℕ := 21636371186781154507189324087300458780855882019842938938603771322308056392782658032906504283919351581699717645418603378260407762624105776223643746266693294816310992509074373454014398717655299554355605603099916073454318949716206662728695443196402384708130628597547676603363834233420935286601334065763680925637306902984410546473343757492160723442755056304645408928381345223951131899680494095172934379599405538338136093775383249295907174910613011305024848977261044809782429396038533769760037158156535423308034942361252629469052119579224257960238413859497359953191553694431014841701620792715814333249779101996260376075253990573066523954425968142705588968817468774229100109014706038999647634084648674927212523029133542402453207804080070803985727605916555504039892803150268513166368663773020883927228814307230338196901997186978181527310970578931841960257149840961379382828652554631207739261107591379474769632039343589775141999968259951167519753339691111846458012970372070646004790077480523674605692084708496734261404184172185445715656643370199539898428443212360651902192174138409349095677027957075399038455655900095204958725251182489709357498185215330593551265956713861842564778778661611583207034518216885484203649761773412402758712134291630672262760538695503929935480685541661752448073094562895025699328676945436916167416268071140502925413793066982289876920314491938922039951360300120955972025063473551113740104043463534444089542577392264598027596906743335763743164215341367436954227352271059032991706998011851655053589283781878200564662678859471605995227601228054258161081188437471051424260039536413141224972763762373731544155093768684883326490316961110468012563282233013244854169138282020500983981802350681370394291382987963670617258436125528372018549610123780564685487356270756609895493484906796249808999984879716599184740293369146901001929378938355762522277234728864190137615754393453802129816911212980544846866842905811290238408672722748790700838437394073550259846740966898414458063548504477942522636334467850523866018852489379755081905613118819660230053507059987287023913166090877445287501360281697162012227275330666045717675348457562110752695786906477196992745562388451744153278019926312155204631266553287370159591434677979546830067324595877779550755112756405003384740250142717822157497184127746886900080153446078348622775834481344558271629042749130860085102926032100805397155080142490225641680963353056951364941585702483865104965160471278409531242130126011035030934544055100299788154900108239509612384752966388416814955449128962605833227049341992894461633108012896306595648259195598185260810993700442856328894190777494898299507883655471679906508973317143097008544140340707450300418406894894748289831215714041848124709471915125319038917733343771872093036663906073694552064254528603005748075229884974142198441987064073438268527950316058704331766905374807268918125556334937060482056010714314987242418373713413493921380284646025962893767532533145332332112110406741518636647044546384387000537079608553119979359942081120425906721242010680112984126067324404768655901268897819462686350875719798335675828395139778965776865171414922870898585617833080194782315058034469047801760462345319637073098587099938819440443454101688556429721647764304690518319608084552101932479648795431136186952094689192516832085392659463273235498562097112254941706931750717748410485568514741095073349085602435342230015958907333725529993453948170406752539769188996070278018955801229362204509088825392291265225531737722871303973956345713647926656635602293603066159094027261702019824189259168547549782880603625760237091099048960619132617710673219493038207047862929370198124876546091181380769048166944347506743438124851456660684417970285052257880418113645888938136284377861287712339377329080208885265174628336956110943250575024736353076982043624743436528933809228201978587748353480600726265338821973119274025355416534854018361427824546648841127142275372576535580484823498378439287177944258719683223995016153702412028678167647936570440809117360127977211815280483659128947780215923467595417922376503089595755159403875188680170162290044545748401779225830095399523218167193695242919317429635935159742094220518666629400780625476929388344567015255793025405730776929876873306250840036774009375613966627540274054143328772871710174270462912481420216941069871480875150467822473651995895334785978808553577494372984462735116192344801342336090320528764214964112553312959512927140940339370545898850140948270228237286750406751026603174371397057113766265880760543207435483397582104352671014964940829884912011468983253151203066981582604986180209864848272445470736430910925439068811563210637429639890334747834890073534664298735754266026913274204439494369662939268209860528655147486446337623975888873566164859686472008799727473811698021358716359714745920689034702959048288625851575855216470604415185256915636352940715614022506570309182517614449902811831768467789135956667268352485512538626116004906138775828936403283818500015324408435119670750674222734793091945576865550904570426637739360707301967381090820296830193758080899879737612088001943639027115136662742155528981757260600346422612415894607337772088397246255407993514229866129040995806755134372763803866068829530241211450811783514755103356194727707721884850595603320156044413586898925333471479621196640171857805319736282381016360272776636598519527092282474587699113033910892336847572836889460046494952446845561488680793369291425091755071611713247064817966169576181212177403038073260832300866575498425803757301203219280083524183882955285617425364683045312176395817074316723688896094904468457697984055545932414794686774674913118767930149442551191612583504389865869459898089385840904956816347491965898228836336906654933001624635895394674600703998492262719721962707013288146352908676951753228442549093466282572682479226425567909995282797363746249503484455390591832548055630589174752447963805016906912923954205841070668954349463847498369535066449256263220097997669371226422133564478558876276883090426597905024794656115869456812913149374983224550105608239955140723256479728361270729786211780269104921461343829555899296840831595014637439930111130757101944563433058232859962587550052953256855167972486122598656892414553368231394541872743433396260053850194982863171309118110986741272904907119541757813789478574127870530266498952707410546160253624298222141653814855021041585841731848734058276449788174682078012748885060766138368

def Wp (g s : ℕ) : ℕ :=
  if s < 60 then Nat.land (Nat.shiftRight PK (900 * gcls g + 15 * s)) 32767
  else if g = 1 then rt2BandVal rt2Band s 0 else 0

theorem Wp_small : ∀ g ∈ rt2Divs, ∀ s, s < 60 → Wp g s = rt2Wx g s := by decide +kernel

theorem Wp_eq (g : ℕ) (hg : g ∣ 420) (s : ℕ) : Wp g s = rt2Wx g s := by
  by_cases hs : s < 60
  · exact Wp_small g (mem_divs g hg) s hs
  · unfold Wp rt2Wx; rw [if_neg hs, if_neg hs]

def termS (t j : ℕ) : ℕ := (Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) * 10000000000000 + j) / (j + 1)

noncomputable def chunkS (t a c : ℕ) : ℕ := sumR (fun i => termS t (a + i)) c

theorem chunkS_succ (t a c : ℕ) : chunkS t a (c + 1) = chunkS t a c + termS t (a + c) := rfl

theorem chunkS_add (t a b c : ℕ) : chunkS t a (b + c) = chunkS t a b + chunkS t (a + b) c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← Nat.add_assoc, chunkS_succ, ih, chunkS_succ, Nat.add_assoc a b c]
    ring

theorem chunkS_zero (t c : ℕ) : chunkS t 0 c = sumR (termS t) c := by
  unfold chunkS; simp only [Nat.zero_add]

noncomputable def startV (t : ℕ) : ℕ := chunkS t 0 (t / 6)

theorem startV_sound (t : ℕ) :
    (100000000000000000 : ℚ) * Fn2 rt2Wx 1 t ≤ (startV t : ℚ) := by
  unfold startV Fn2 R5SF.Fn
  rw [chunkS_zero, sumR_cast, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < j + 1 := Nat.succ_pos j
  have p1 := ceil_ge (Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) * 10000000000000) (j + 1) hm
  simp only [Nat.add_sub_cancel] at p1
  unfold termS
  rw [Nat.mul_one, ← Wp_eq _ (Nat.gcd_dvd_right _ _)]
  push_cast at p1 ⊢
  have hq : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  have e : (100000000000000000 : ℚ) * ((Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) : ℚ) / (10000 * ((j : ℚ) + 1))) =
      (Wp (Nat.gcd (j + 1) 420) (t / (j + 1)) : ℚ) * 10000000000000 / ((j : ℚ) + 1) := by
    field_simp
    ring
  rw [e]
  exact p1

/-! ## Frame: segments of the scan.  `Seg T0 V0 T1 V1`: if `1e17 * F(T0) <= V0` then `1e17 * F(t) <= 0.99995e17`
for `T0 < t <= T1` and `1e17 * F(T1) <= V1`. -/

def Seg (T0 V0 T1 V1 : ℕ) : Prop :=
  (100000000000000000 : ℚ) * Fn2 rt2Wx 1 T0 ≤ (V0 : ℕ) →
    (∀ t, T0 < t → t ≤ T1 → (100000000000000000 : ℚ) * Fn2 rt2Wx 1 t ≤ 99995000000000000) ∧
    (100000000000000000 : ℚ) * Fn2 rt2Wx 1 T1 ≤ (V1 : ℕ)

theorem Seg_trans {T0 V0 T1 V1 T2 V2 : ℕ} (a : Seg T0 V0 T1 V1) (b : Seg T1 V1 T2 V2) :
    Seg T0 V0 T2 V2 := by
  intro h0
  obtain ⟨a1, a2⟩ := a h0
  obtain ⟨b1, b2⟩ := b a2
  refine ⟨?_, b2⟩
  intro t ht1 ht2
  by_cases h : t ≤ T1
  · exact a1 t ht1 h
  · exact b1 t (by omega) ht2

/-- one block of windows: `scanL` returns `some V1`, the window lengths add up to `T1 - T0`. -/
theorem blk_step (l : List ℕ) (T0 V0 T1 V1 : ℕ) (hsum : T0 + l.sum = T1)
    (hs : scanL 99995000000000000 1 l T0 V0 = some V1) : Seg T0 V0 T1 V1 := by
  intro h0
  subst hsum
  exact scanL_sound 99995000000000000 1 l T0 V0 V1 h0 hs

/-- from the bound on `F_1(t)`, `T0 < t <= T1`, to the cost bound for `n` with `T0 < 6n <= T1`. -/
theorem cost_of_bound (T0 T1 : ℕ)
    (h : ∀ t, T0 < t → t ≤ T1 → (100000000000000000 : ℚ) * Fn2 rt2Wx 1 t ≤ 99995000000000000)
    (n : ℕ) (h1 : T0 < 6 * n) (h2 : 6 * n ≤ T1) : rcF 6 420 W2 1 (6 * n) ≤ 99995 / 100000 := by
  rw [rcF_eq_Fn]
  have := h (6 * n) h1 h2
  linarith

end R5T2Cost
