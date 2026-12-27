import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import parts.R5Rc
import parts.R5T4bFrame
import parts.R5ScanFrame

/-!
# R5Row4bFrame (task t90), module `parts.r5p5b.R5Row4bFrame`
Frame of the 23 rows cov4b_dD (table 4b, divisors d | 420, d > 1).  Imports parts.r5.R5Rc (rcF), parts.r5p5.R5T4bFrame (t4bW, W4b, t4bDivs ...) and
parts.r5sf.R5ScanFrame (namespace R5SF: Fn, scan, scanAll, CovAll, covAll_step ... with K = 10^6, S = 10^11).  Text of the generic part of
parts/divscan4b/DivScan4b.lean (old t76), without its copies of rcF / table data / scan frame.  EVERY new name is in `namespace R5Row4b`
(no root name: R5BandFrame / R5T4bFrame / R5Sharp4bEps own T1 chk Cc SC Dq cS ...).
Contents: lo1, BIG, IDX, Wq (packed table of the weights for g > 1), mem_divs, Wq_eq_W, Wq_lo, ends, Wq_step, rcF_eq_Fn (rcF 6 420 W4b d t = R5SF.Fn 1000000 Wq d t);
Cov / CovAll / cov_of / covAll_step / covAll_start / covAll_cons (R5SF instantiated); summation by parts (sbp*, SbpOK, sbp_main, sbp_diff),
t4bSteps, t4b_sharp (|F_d(t) - L| <= E_d / t), eNum (integer E_d) and THE GENERAL LEMMA
  cov4b_gen d hd hd1 M V B hM (hcov : Cov d M V) (hE : eNum d <= B) (hnum : ...) : ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b d t
which every row R5Row4bA .. R5Row4bF instantiates (one `decide +kernel` for `eNum d <= B` and one for hnum per divisor).
MEASURED: lean -o against real oleans: 3.5 s wall, peak RSS 3,309,456 KB.
-/

namespace R5Row4b

open Finset

def lo1 (N : ℕ) : ℕ := 100000000000000000

/-! ## Packed copy of the weights for `s < 60` of all 24 rows of table 4b (`t4bW g s`, 22-bit digits, row `idx`
at bit `1320 * idx`; IDX maps `g ∣ 420` to its row index, 5 bits each).  Weight 0 from `s = 60` on: this is the
table for every `g > 1` (the band of `g = 1` is not represented).  Written by gen4b.py `--pack`. -/

def BIG : ℕ := 10509498350082435630910808102511630111673772045102725159459107430501047058410034204055613878120261847905672554282546962219260588337014347282480239035394779363054661719311781485034180559883296025770127120821652276376499730628634885046856344592594694807885381006445402366714569039412940232892683252969300320919682763036657414812804390033050598679043978104198592361889941739687906612911967548579453657484752298079510710355042117750345091245204806466074304564134377495588931562142557765282442756127060417209372572552479154470319240252476058174655049264366244785353453490415591072627314412640701176522522242548530249212715085807150103446342545540923261545688707504332665710910588735843810873887047180921264437238513897565178716243843262368761851486580679464750198395436122326032194294605634477646134552469965149590444269283541342634953133695248558360960245692134031414435978552613040424397375123334205546986991960578851817275298516348878438686038093891446848403622793293927806275667838516507778125034422461230840164334339704449713877587471374891399331815452358448423536777925448616173782732422687207598585202787779962249054696074278774993824815563067271277241228520321302499018345685908152743685772270059588282289343453591361809007362216952265576690341700897267024987445282704321212170846264074651605260678846588622487494756882189579346003076796758609617910114807711426152517877541459564886448297585414524008177696478946094594946501753527937601608620680810065305205196612456831284184742593295951684826057321619229506411827657574199798237399135866463013693510775705091996997724262857761087926086544121852757759212253367569018990723111884611877141833355432579964079176640500218126792448534949545105667852591965889619995419726457566745509801511372988815858648241113736554423274945693522454726234152660423220806931768831987262764291293151553350644829439153592877000682254252299518581566405855431905406707753884892752472225276415365064050002695495083275410314561288390510025894877902680517939511612294654069151505535860707313815235225219223226036200553882851456109755933872623627079261010735549693960526726008714878522823649390651626010091269062850686506201437361787081453666595714863746840070826981813444525826530261772913754593781263967969180297740732395295819251267495852480400879043932620382628723057721761351575067794832502551708303105050315705781770903729106382374113223775966549341961348614011173659465790492797499820835234586095303661840585245689262464158472391677090046679466415118629520148399108065320433751615326034709992829254447915941953223298445898137511404376117507403880892705961152727192830329812259038671926209303015419154946266322856250282451852239129104986148538659843763750144091632110568035159503293790316223949646023144902151691350340144615808339681017055096899498878027328331885355452920083087282643275654628822360476285764724568175154183681244345752329471470506337674717821091045592092736466033977494911740017136114117615304744080001506287502133701804498621620881288165974045494520437319143606647765934297822271621734607605460021378776713395283799514699399625369883512064101876997462150872652856620018121192825570724357134943403726029999371434487057998337732428246599229209677568430061941672934903744048726042069807738986605217724803887436674991189167973999994670192052599428267041058810832295806261596176187498590039027897220494663711976098298112673049998287509737037179282105224286359174813092729202039417673259518098133275913584686472317698668070307150367025499974014198491563496796964604126489626665438449810254087093119637535132774646300068645179817608540700350722110682780083271108821502626994893062512293892382396326545246608861890198198518036680567286147118051561610680244066648071877990403329454106169189139307213677733911078733468111940472952943521185204791524331904828090566848768594371310162114621857541577749647978965570118808527462479219743906256787303215553523948184629786747655055367282174283288135364217859996566791930801952013282827866026301750595989213727846399806495983184051132722371366587228486754912014202943425750959912951098836952642222430517969851491407574207481847825128236768881047202603888436319928783660945351508261573826318427229381031680520176431991727839837032094322392720946193509617942156658603628271628588964104315324196754199623270304488037164495041328365787828268728221197258327478539243705955133038850910357180498076662702434627002205229581367298367389227843368533185805158118255987147929327846251554340004788973182681691195759206599492373018901172094439232078100108431110495703916253956352481134623037748748426766525885353949663405122306274269865474066552704567033219611029734517763389197408194156527471160687861176652107947027257554574673823429602286385119137931822768050491249489682812573757916877802927168372397558609278306363733773637177186571927947168818331302727390594402537097753070794662871785260981909013482379518018281114245756948965537252453184713975331675801551896892262110965641787312824844764196505985026709806245822274127486323965716086695103517044865002372943302570123210708329454638310478926534598092275296230578410183241568555288159491041792819120720759906492415152417498917812580486900965761989113242801246622702306094869709976751130898773927854633505103644914249193649949932120465228070921663017721901808668231480834726125618238260428243987461082825348204551276156961587617280546207319526149613872666803142261401998313200139337631320427324977206757418674649969138106833258057714339146049849019678352556242380664994297788421894356722904190104835416673818152748761778999125722121023769977369178181092833761927085281391098451366513630928073778711901610426143082275109140738759822197777752257371676924877912543144541304158572868573843265541765173877129405055785771620475787271039693687598042411485596283778790121208150348520489628407913665119544942437085778365148498941594879613498172048204065922405231029699681239531260937699961342672436487979217571072417010016943963083943938412875672294054662334565801556987247887720686230280028737980029269509647146193678167285879733739076595165524189873758145469909161377550328578284134621671195788044902158743720385529780663699240812686885211371512357915663613823477197662603447641689438182733259175438932296175674136751448800765105667534397429025161628635544958625934923150982692564048214511819481762163066404934707279238442306664656502980999745976675993306963303368812649227484806713125213567459262696958671860207935083442133726318507225659180188697872661062695103764273276746589487663517354689222833280895039785336426829745882123031907695965318052349687120113549515700786092795705367523237738903637532989538683111057584027350835181935735544316231750740685471475219927462527008869002433464220250667535921009788175989376510317635942556252696249898254456941736753836680672318762285367402562125825655500148590720940788501503572406106486331153052415592322459417887432432303131589199394133065506885500773589871124791456845949063389902854468223222064447603956213334112399875860068862197340227642624122876957248419293736682662093236162143697683054282792198251650482896722436065091954704700475368638252363529418954520067005761101361658929366770043419814864749486092374901661684158553841161009123484394130841194448014609903211537639923225150810431542595842011392414542289708825988461253363299539945384912045163268249820430027157958473745919448479433610140026117139666450262593334630683674750148864254742065853392640756544797306974340959405748589179455740177699421027736239431314531522863848642784558443888008667563071888803965588016506738981943896528242314796944738153911767971898433505374063766692551188115527286892869117060303365297400206286118432156968313849381176326608874532977555593810630770082144964308018236872122539657826261624661341777226788752185314648559158115151780693815127222313235846410490506215204444195404350987020861718210537849597650119403393808583278334721588438187258701825440038623077881228093128122120072918908447496141295263593276539821356689927997704173708100436203653558114394207416982462795079577321257342235406128897915205307270216869763179701333614808759558315596611212414921765105142158998574848947390114422490942947139120829130488667843609737751364429664767069946407136028934048472348149154169318052510736064194801583460819539997968061481100305123559296661596360197782214040334171757937114331823071161462362380744220827893108201626789272933553830861345830272549946692323010550663548511996622247423458236740014315397706431537689884770625150583494365456942043361984875819819091633404761777875590809230926198252397282949709590542022916700685120375157969335536969493638155899416630471966721118973000566362563381888769959978503744277949193265902400644526864065097460577531358232037959799689924263305415034480053856404986079931163275985680294851809830535633781935158588534015958209309052688943839163869461423499529424233953491406211743713138042082031681719345895030258669252078700822315382112364053535797459159861709466478195111017000595204794915559425757133283261226454886601708793850780232501457399352614133025870511028197117957175708175921869291331199359913295626882553253053047096096546998664478821793005798122548410832661115807315862527746505193845523385284672213829476638879754653015925848716373981720322306184389669022068713494735605695180549262198738192425167044360905227496872984525764370951626479559417413476373446541921457104005531317213713527478358901052942435160516940791808

def IDX : ℕ := 3347485699511185115323475484334604943762617167361992295956748516059235208153180548961821058031122508957263776789854142166635927390023119393848151535200788839938962643639777607342034558918323624766761639521899494342572745227468713369804523976950034572633743585699744614993663219208708870211815977113777090127554423999027207322212664307064779584659316599461099621806717049595190809139388260187161786974868381478009821242425933373379264186979721684873498841658289044194974128984983200297846348843815782376833849099582987448084414529381991970700975788144077898173450600755184800702647010068788324850874310567812126500725827834659218719744

def Wq (g s : ℕ) : ℕ :=
  cond (Nat.ble 60 s) 0
    (Nat.land (Nat.shiftRight BIG (1320 * Nat.land (Nat.shiftRight IDX (5 * g)) 31 + 22 * s)) 4194303)

theorem t4b_divs_mem : ∀ g < 421, g ∣ 420 → g ∈ t4bDivs := by decide +kernel

theorem mem_divs (g : ℕ) (hg : g ∣ 420) : g ∈ t4bDivs :=
  t4b_divs_mem g (lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hg) (by norm_num)) hg

theorem Wq_eq_small : ∀ g ∈ t4bDivs, ∀ s < 60, Wq g s = t4bW g s := by decide +kernel

theorem t4bW_lo : ∀ g ∈ t4bDivs, ∀ s < 6, t4bW g s = 0 := by decide +kernel

theorem t4bW_big (g s : ℕ) (hg : g ≠ 1) (hs : 60 ≤ s) : t4bW g s = 0 := by
  unfold t4bW
  have h1 : ¬ (g = 1 ∧ 210 ≤ s) := fun h => hg h.1
  have h2 : ¬ (6 ≤ s ∧ s < 60) := by omega
  simp [h1, h2]

theorem Wq_ge (g s : ℕ) (hs : 60 ≤ s) : Wq g s = 0 := by
  have : Nat.ble 60 s = true := by simpa using hs
  unfold Wq
  rw [this]
  rfl

theorem Wq_eq_W (g : ℕ) (hg : g ∈ t4bDivs) (hg1 : g ≠ 1) (s : ℕ) : Wq g s = t4bW g s := by
  by_cases hs : s < 60
  · exact Wq_eq_small g hg s hs
  · rw [Wq_ge g s (by omega), t4bW_big g s hg1 (by omega)]

theorem Wq_lo : ∀ g, g ∣ 420 → ∀ s, s < 6 → Wq g s = 0 := by
  intro g hg s hs
  rw [Wq_eq_small g (mem_divs g hg) s (by omega)]
  exact t4bW_lo g (mem_divs g hg) s hs

/-- step ends: `s = 6, ..., 60` (every weight is constant from `s = 61` on) -/
def ends : List ℕ := (List.range 55).map (· + 6)

theorem ends_nodup : ends.Nodup := by decide

theorem Wq_step : ∀ g, g ∣ 420 → ∀ s, 6 ≤ s → s ∉ ends → Wq g s = Wq g (s - 1) := by
  intro g _ s h6 hn
  have h61 : 61 ≤ s := by
    by_contra hc
    exact hn (by unfold ends; simp only [List.mem_map, List.mem_range]; exact ⟨s - 6, by omega, by omega⟩)
  rw [Wq_ge g s (by omega), Wq_ge g (s - 1) (by omega)]

/-! ## Bridge: for `d ∣ 420`, `d ≠ 1`: `rcF 6 420 W4b d t = R5SF.Fn 1000000 Wq d t` -/

theorem rcF_eq_Fn (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (t : ℕ) : rcF 6 420 W4b d t = R5SF.Fn 1000000 Wq d t := by
  unfold rcF R5SF.Fn
  have hI : Finset.Icc 1 (t / 6) = Finset.Ico 1 (t / 6 + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  have hg : Nat.gcd ((j + 1) * d) 420 ≠ 1 := by
    intro h
    have : d ∣ Nat.gcd ((j + 1) * d) 420 := Nat.dvd_gcd (Dvd.intro_left _ rfl) hd
    rw [h] at this
    exact hd1 (Nat.dvd_one.1 this)
  unfold W4b
  rw [show d * (1 + j) = (j + 1) * d by ring, add_comm 1 j,
    Wq_eq_W _ (mem_divs _ (Nat.gcd_dvd_right _ _)) hg]
  push_cast
  rw [div_div]

/-! ## The scan frame R5SF instantiated for table 4b (K = 10^6, S = 10^11, S * K = 10^17) -/

def Cov (d M V : ℕ) : Prop := R5SF.Cov 1000000 100000000000 Wq lo1 d M V

abbrev CovAll (ds : List ℕ) (M : ℕ) (Vs : List ℕ) : Prop := R5SF.CovAll 1000000 100000000000 Wq lo1 ds M Vs

theorem cov_of {d M V : ℕ} (h : Cov d M V) :
    (V : ℚ) ≤ 100000000000000000 * R5SF.Fn 1000000 Wq d M ∧
      ∀ N, 6 ≤ N → N ≤ M → (lo1 N : ℚ) ≤ 100000000000000000 * R5SF.Fn 1000000 Wq d N := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun N hN1 hN2 => ?_⟩
  · push_cast at h1; linarith
  · have := h2 N hN1 hN2
    push_cast at this; linarith

theorem covAll_step (ds : List ℕ) (M n : ℕ) : ∀ Vs Vs' : List ℕ, CovAll ds M Vs →
    R5SF.scanAll 100000000000 Wq ends lo1 ds n (M + 1) Vs = some Vs' → CovAll ds (M + n) Vs' :=
  R5SF.covAll_step 1000000 100000000000 (by norm_num) Wq ends ends_nodup Wq_lo Wq_step lo1 ds M n

theorem covAll_start (ds : List ℕ) : CovAll ds 5 (ds.map (fun _ => 0)) :=
  R5SF.covAll_start 1000000 100000000000 Wq lo1 ds

theorem covAll_cons {d : ℕ} {ds : List ℕ} {V : ℕ} {Vs : List ℕ} {M : ℕ}
    (h : CovAll (d :: ds) M (V :: Vs)) : Cov d M V ∧ CovAll ds M Vs := List.forall₂_cons.1 h

/-! ## PART 3: summation by parts, copied textually from parts/t4sum/SumByParts.lean (lines 8..423) -/

/-!
# Table 4: `|F_d(t) - L_d| ≤ E_d / t` by summation by parts (generic part)

Only Mathlib is imported (narrow imports; a full `import Mathlib` is too slow here).

SETTING.  `F(t) = ∑_{steps (h, c)} ∑_{1 ≤ j ≤ t/h} c(j)/j` (`sbpF`), every `c` of period `P`.
For a step let `m = (c 1 + ... + c P)/P` (mean), `s(r) = ∑_{j ≤ r} (c j - m)` (`r = 0..P`),
`Δ = max s - min s`.  `E = ∑_steps h * (Δ + |m|)` (`sbpE`).

MAIN THEOREM `sbp_main`: if `∑ m = 0` then there is a real `L` with `|F(t) - L| ≤ E / t` for EVERY natural `t ≥ 1`.
(`sbp_diff`: for `s, t ≥ 1`, `|F(t) - F(s)| ≤ E/t + E/s`, no `L`.)
The step data come in two forms: (1) bounds: a tuple `(h, c, m, Δ)` with `SbpOK P c m Δ` (the sum of a period is
`P*m`, partial sums of `c - m` over `r ≤ P` oscillate by at most `Δ`); the theorem then uses the given `Δ`;
(2) computed: `sbpMean P c`, `sbpDelta P c` (recursion `sbpRun`, `decide +kernel` evaluates them), and
`sbp_ok_computed : SbpOK P c (sbpMean P c) (sbpDelta P c)` for EVERY `c`.  `sbp_ok_scale` gives the data of
`v * c` from those of `c` (a band: weight `v` times a fixed class indicator).

PROOF.  Put `N = ⌊t/h⌋`, `X = t/h`.  `∑_{j ≤ N} c(j)/j = m H_N + G(N)` with `G(N) = ∑_{j ≤ N} (c j - m)/j`.
(1) Abel summation (`sbp_abel_aux`, `sbp_abel_tail`): `|G(M) - G(N)| ≤ Δ/(N+1)` for `M ≥ N` (the partial sums of `c - m`
are periodic, mean 0, so their oscillation is `≤ Δ` for all `r, r'`: `sbp_S_bdd`); so `G` is Cauchy with a limit `C`,
`|C - G(N)| ≤ Δ/(N+1) ≤ Δ h/t` (`sbp_abel_limit`).  (2) `|H_N - γ - log X| ≤ 1/X` for every `X > 0`,
`N = ⌊X⌋`, `N = 0` included (`sbp_harm_bound`; from `H_N - log(N+1) < γ < H_{N+1} - log(N+1)`).
(3) summing over the steps, the terms `m (γ + log t)` cancel because `∑ m = 0`; `L = ∑ (C - m log h)` (`sbp_step`, `sbp_list`).
-/

open Finset

/-! ### harmonic numbers -/

noncomputable def sbpH (N : ℕ) : ℝ := ∑ i ∈ range N, 1 / ((i : ℝ) + 1)

theorem sbpH_eq (N : ℕ) : sbpH N = ((harmonic N : ℚ) : ℝ) := by
  unfold sbpH harmonic
  push_cast
  simp [one_div]

theorem sbp_harm_bound (X : ℝ) (N : ℕ) (hX : 0 < X) (h1 : (N : ℝ) ≤ X) (h2 : X < N + 1) :
    |sbpH N - Real.eulerMascheroniConstant - Real.log X| ≤ 1 / X := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hup : sbpH N - Real.log ((N : ℝ) + 1) < Real.eulerMascheroniConstant := by
    have := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
    unfold Real.eulerMascheroniSeq at this
    rw [sbpH_eq]; exact this
  have hlo : Real.eulerMascheroniConstant < sbpH (N + 1) - Real.log ((N : ℝ) + 1) := by
    have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (N + 1)
    unfold Real.eulerMascheroniSeq' at this
    rw [sbpH_eq]
    simpa using this
  have hsucc : sbpH (N + 1) = sbpH N + 1 / ((N : ℝ) + 1) := by
    unfold sbpH; rw [Finset.sum_range_succ]
  rw [abs_le]
  constructor
  · have hlog : Real.log X ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log hX h2.le
    have : 1 / ((N : ℝ) + 1) ≤ 1 / X := one_div_le_one_div_of_le hX h2.le
    linarith
  · have hl : Real.log (((N : ℝ) + 1) / X) ≤ ((N : ℝ) + 1) / X - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 1) / X by positivity)
      exact this
    rw [Real.log_div hN1.ne' hX.ne'] at hl
    have : ((N : ℝ) + 1) / X - 1 ≤ 1 / X := by
      rw [div_sub_one hX.ne', div_le_div_iff_of_pos_right hX]; linarith
    linarith

/-! ### Abel summation -/

/-- `S a r = ∑_{j = 1}^{r} a j` -/
noncomputable def sbpS (a : ℕ → ℝ) (r : ℕ) : ℝ := ∑ i ∈ range r, a (i + 1)
/-- `G a M = ∑_{j = 1}^{M} a j / j` -/
noncomputable def sbpG (a : ℕ → ℝ) (M : ℕ) : ℝ := ∑ i ∈ range M, a (i + 1) / ((i : ℝ) + 1)

theorem sbp_abel_aux (a : ℕ → ℝ) (Δ : ℝ) (hS : ∀ r r', |sbpS a r - sbpS a r'| ≤ Δ) (N k : ℕ) :
    ∃ Q : ℝ, sbpG a (N + 1 + k) - sbpG a N
        = (sbpS a (N + 1 + k) - sbpS a N) / ((N : ℝ) + 1 + k) + Q
      ∧ |Q| ≤ Δ * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + k)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    have e1 : sbpG a (N + 1) = sbpG a N + a (N + 1) / ((N : ℝ) + 1) := by
      unfold sbpG; rw [Finset.sum_range_succ]
    have e2 : sbpS a (N + 1) = sbpS a N + a (N + 1) := by
      unfold sbpS; rw [Finset.sum_range_succ]
    simp only [Nat.cast_zero, add_zero]
    rw [e1, e2]; ring
  | succ k ih =>
    obtain ⟨Q, hQ, hQb⟩ := ih
    have hM : (0 : ℝ) < (N : ℝ) + 1 + k := by positivity
    have hc : ((N : ℝ) + 1 + ((k + 1 : ℕ) : ℝ)) = ((N : ℝ) + 1 + k) + 1 := by push_cast; ring
    have e1 : sbpG a (N + 1 + (k + 1)) = sbpG a (N + 1 + k) + a (N + 1 + k + 1) / (((N : ℝ) + 1 + k) + 1) := by
      show sbpG a (N + 1 + k + 1) = _
      unfold sbpG; rw [Finset.sum_range_succ]; push_cast; ring_nf
    have e2 : sbpS a (N + 1 + (k + 1)) = sbpS a (N + 1 + k) + a (N + 1 + k + 1) := by
      show sbpS a (N + 1 + k + 1) = _
      unfold sbpS; rw [Finset.sum_range_succ]
    have hT : |sbpS a (N + 1 + k) - sbpS a N| ≤ Δ := hS _ _
    rw [hc]
    have hd : 0 ≤ 1 / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1) := by
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le hM
      linarith
    refine ⟨Q + (sbpS a (N + 1 + k) - sbpS a N) * (1 / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1)), ?_, ?_⟩
    · rw [e1, e2]
      have hG : sbpG a (N + 1 + k) = sbpG a N + (sbpS a (N + 1 + k) - sbpS a N) / ((N : ℝ) + 1 + k) + Q := by
        linarith
      rw [hG]
      ring
    · have hk1 : (1 : ℝ) / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1) = 1 / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1) := rfl
      calc _ ≤ |Q| + |sbpS a (N + 1 + k) - sbpS a N| * (1 / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1)) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hd]
        _ ≤ Δ * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + k)) +
              Δ * (1 / ((N : ℝ) + 1 + k) - 1 / (((N : ℝ) + 1 + k) + 1)) := by
            gcongr
        _ = _ := by ring

theorem sbp_abel_tail (a : ℕ → ℝ) (Δ : ℝ) (hS : ∀ r r', |sbpS a r - sbpS a r'| ≤ Δ) (N M : ℕ)
    (hNM : N ≤ M) : |sbpG a M - sbpG a N| ≤ Δ / ((N : ℝ) + 1) := by
  have hΔ : 0 ≤ Δ := le_trans (abs_nonneg _) (hS 0 0)
  rcases Nat.eq_or_lt_of_le hNM with rfl | hlt
  · simp only [sub_self, abs_zero]; positivity
  · obtain ⟨k, rfl⟩ : ∃ k, M = N + 1 + k := ⟨M - (N + 1), by omega⟩
    obtain ⟨Q, hQ, hQb⟩ := sbp_abel_aux a Δ hS N k
    have hM : (0 : ℝ) < (N : ℝ) + 1 + k := by positivity
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hQ]
    have h1 : |(sbpS a (N + 1 + k) - sbpS a N) / ((N : ℝ) + 1 + k)| ≤ Δ / ((N : ℝ) + 1 + k) := by
      rw [abs_div, abs_of_pos hM]
      exact div_le_div_of_nonneg_right (hS _ _) hM.le
    calc _ ≤ |(sbpS a (N + 1 + k) - sbpS a N) / ((N : ℝ) + 1 + k)| + |Q| := abs_add_le _ _
      _ ≤ Δ / ((N : ℝ) + 1 + k) + Δ * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + k)) := add_le_add h1 hQb
      _ = Δ / ((N : ℝ) + 1) := by field_simp; ring

/-- limit of the Abel sums -/
theorem sbp_abel_limit (a : ℕ → ℝ) (Δ : ℝ) (hS : ∀ r r', |sbpS a r - sbpS a r'| ≤ Δ) :
    ∃ C : ℝ, ∀ N : ℕ, |C - sbpG a N| ≤ Δ / ((N : ℝ) + 1) := by
  have hcau : CauchySeq (sbpG a) := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => (2 * Δ) * (1 / ((N : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      rw [Real.dist_eq]
      have h1 := sbp_abel_tail a Δ hS N n hn
      have h2 := sbp_abel_tail a Δ hS N m hm
      have : sbpG a n - sbpG a m = (sbpG a n - sbpG a N) - (sbpG a m - sbpG a N) := by ring
      rw [this]
      calc _ ≤ |sbpG a n - sbpG a N| + |sbpG a m - sbpG a N| := abs_sub _ _
        _ ≤ Δ / ((N : ℝ) + 1) + Δ / ((N : ℝ) + 1) := add_le_add h1 h2
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * Δ)
  obtain ⟨C, hC⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨C, fun N => ?_⟩
  have ht : Filter.Tendsto (fun M => |sbpG a M - sbpG a N|) Filter.atTop (nhds (|C - sbpG a N|)) :=
    (hC.sub_const _).abs
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  exact sbp_abel_tail a Δ hS N M hM

/-! ### periodic sequences -/

theorem sbp_S_add (a : ℕ → ℝ) (P : ℕ) (hper : ∀ j, a (j + P) = a j) (hP0 : sbpS a P = 0) (r : ℕ) :
    sbpS a (P + r) = sbpS a r := by
  unfold sbpS at *
  rw [Finset.sum_range_add, hP0, zero_add]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := hper (i + 1)
  rw [show P + i + 1 = i + 1 + P by ring]; exact this

theorem sbp_S_mod (a : ℕ → ℝ) (P : ℕ) (hper : ∀ j, a (j + P) = a j) (hP0 : sbpS a P = 0) (q x : ℕ) :
    sbpS a (x + P * q) = sbpS a x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show x + P * (q + 1) = P + (x + P * q) by ring, sbp_S_add a P hper hP0, ih]

theorem sbp_S_bdd (a : ℕ → ℝ) (P : ℕ) (hP : 0 < P) (hper : ∀ j, a (j + P) = a j) (hP0 : sbpS a P = 0)
    (Δ : ℝ) (hb : ∀ r ≤ P, ∀ r' ≤ P, |sbpS a r - sbpS a r'| ≤ Δ) (r r' : ℕ) :
    |sbpS a r - sbpS a r'| ≤ Δ := by
  have e : ∀ r, sbpS a r = sbpS a (r % P) := by
    intro r
    conv_lhs => rw [← Nat.mod_add_div r P]
    exact sbp_S_mod a P hper hP0 (r / P) (r % P)
  rw [e r, e r']
  exact hb _ (Nat.mod_lt _ hP).le _ (Nat.mod_lt _ hP).le

/-! ### one step -/

/-- the data of one step `c` (a rational sequence of period `P`): `m` its mean, `Δ` a bound for the
oscillation of the partial sums of `c - m` over one period -/
def SbpOK (P : ℕ) (c : ℕ → ℚ) (m Δ : ℚ) : Prop :=
  (∑ i ∈ range P, c (i + 1)) = P * m ∧
  ∀ r ≤ P, ∀ r' ≤ P, |(∑ i ∈ range r, (c (i + 1) - m)) - ∑ i ∈ range r', (c (i + 1) - m)| ≤ Δ

theorem sbp_Icc_range (f : ℕ → ℚ) (N : ℕ) : ∑ j ∈ Icc 1 N, f j = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem sbp_step (P : ℕ) (hP : 0 < P) (h : ℕ) (hh : 1 ≤ h) (c : ℕ → ℚ) (m Δ : ℚ)
    (hper : ∀ j, c (j + P) = c j) (hok : SbpOK P c m Δ) :
    ∃ K : ℝ, ∀ t : ℕ, 1 ≤ t →
      |(∑ i ∈ range (t / h), ((c (i + 1) : ℚ) : ℝ) / ((i : ℝ) + 1))
          - (m : ℝ) * (Real.eulerMascheroniConstant + Real.log t) - K|
        ≤ (h : ℝ) * ((Δ : ℝ) + |(m : ℝ)|) / t := by
  obtain ⟨hsum, hbd⟩ := hok
  set a : ℕ → ℝ := fun j => ((c j : ℚ) : ℝ) - (m : ℝ) with ha
  have hper' : ∀ j, a (j + P) = a j := by intro j; simp [ha, hper]
  have hP0 : sbpS a P = 0 := by
    unfold sbpS
    simp only [ha, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    have : (∑ i ∈ range P, ((c (i + 1) : ℚ) : ℝ)) = ((∑ i ∈ range P, c (i + 1) : ℚ) : ℝ) := by push_cast; rfl
    rw [this, hsum]; push_cast; simp
  have hbd' : ∀ r ≤ P, ∀ r' ≤ P, |sbpS a r - sbpS a r'| ≤ (Δ : ℝ) := by
    intro r hr r' hr'
    have := hbd r hr r' hr'
    have h2 : ((|(∑ i ∈ range r, (c (i + 1) - m)) - ∑ i ∈ range r', (c (i + 1) - m)| : ℚ) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast this
    push_cast at h2
    exact h2
  have hS := sbp_S_bdd a P hP hper' hP0 (Δ : ℝ) hbd'
  obtain ⟨C, hC⟩ := sbp_abel_limit a (Δ : ℝ) hS
  refine ⟨C - (m : ℝ) * Real.log h, fun t ht => ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  set N := t / h with hN
  have hX1 : (N : ℝ) ≤ (t : ℝ) / h := by
    rw [le_div_iff₀ hh0]
    have : N * h ≤ t := Nat.div_mul_le_self t h
    exact_mod_cast this
  have hX2 : (t : ℝ) / h < N + 1 := by
    rw [div_lt_iff₀ hh0]
    have : t < (N + 1) * h := by
      have := Nat.lt_mul_div_succ t (show 0 < h by omega)
      rw [hN]; linarith [mul_comm h (t / h + 1)]
    exact_mod_cast this
  have hX0 : (0 : ℝ) < (t : ℝ) / h := by positivity
  have hH := sbp_harm_bound _ N hX0 hX1 hX2
  have hlog : Real.log ((t : ℝ) / h) = Real.log t - Real.log h := Real.log_div ht0.ne' hh0.ne'
  have hG : sbpG a N = (∑ i ∈ range N, ((c (i + 1) : ℚ) : ℝ) / ((i : ℝ) + 1)) - (m : ℝ) * sbpH N := by
    unfold sbpG sbpH
    simp only [ha, sub_div, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_); ring
  have hC' := hC N
  have hinv : 1 / ((t : ℝ) / h) = h / t := by field_simp
  rw [hinv] at hH
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hb1 : Δ / ((N : ℝ) + 1) ≤ Δ * h / t := by
    have hΔ : (0 : ℝ) ≤ Δ := le_trans (abs_nonneg _) (hS 0 0)
    rw [div_le_div_iff₀ hN1 ht0]
    have : (t : ℝ) ≤ h * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hh0).mp hX2
      linarith [mul_comm (h : ℝ) ((N : ℝ) + 1)]
    nlinarith
  set e := sbpH N - Real.eulerMascheroniConstant - Real.log ((t : ℝ) / h) with he
  have hexp : (∑ i ∈ range N, ((c (i + 1) : ℚ) : ℝ) / ((i : ℝ) + 1)) - (m : ℝ) * (Real.eulerMascheroniConstant + Real.log t)
      - (C - (m : ℝ) * Real.log h) = (sbpG a N - C) + (m : ℝ) * e := by
    rw [he, hlog] at *
    rw [hG]; ring
  rw [hexp]
  calc |(sbpG a N - C) + (m : ℝ) * e| ≤ |sbpG a N - C| + |(m : ℝ) * e| := abs_add_le _ _
    _ ≤ Δ * h / t + |(m : ℝ)| * (h / t) := by
        refine add_le_add ?_ ?_
        · rw [abs_sub_comm]; exact hC'.trans hb1
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hH (abs_nonneg _)
    _ = _ := by ring

/-! ### a list of steps -/

/-- a step: `(h, c, m, Δ)` -/
abbrev SbpStep := ℕ × (ℕ → ℚ) × ℚ × ℚ

/-- `F(t) = ∑_steps ∑_{j ≤ t/h} c(j)/j` -/
def sbpF (steps : List SbpStep) (t : ℕ) : ℚ :=
  (steps.map fun s => ∑ j ∈ Icc 1 (t / s.1), s.2.1 j / (j : ℚ)).sum

/-- `E = ∑ h (Δ + |m|)` -/
def sbpE (steps : List SbpStep) : ℚ :=
  (steps.map fun s => (s.1 : ℚ) * (s.2.2.2 + |s.2.2.1|)).sum

/-- `∑ m` -/
def sbpM (steps : List SbpStep) : ℚ := (steps.map fun s => s.2.2.1).sum

theorem sbp_list (P : ℕ) (hP : 0 < P) (steps : List SbpStep)
    (hh : ∀ s ∈ steps, 1 ≤ s.1) (hper : ∀ s ∈ steps, ∀ j, s.2.1 (j + P) = s.2.1 j)
    (hok : ∀ s ∈ steps, SbpOK P s.2.1 s.2.2.1 s.2.2.2) :
    ∃ L : ℝ, ∀ t : ℕ, 1 ≤ t →
      |(steps.map fun s => ∑ i ∈ range (t / s.1), ((s.2.1 (i + 1) : ℚ) : ℝ) / ((i : ℝ) + 1)).sum
          - (steps.map fun s => ((s.2.2.1 : ℚ) : ℝ)).sum * (Real.eulerMascheroniConstant + Real.log t) - L|
        ≤ (steps.map fun s => (s.1 : ℝ) * (((s.2.2.2 : ℚ) : ℝ) + |((s.2.2.1 : ℚ) : ℝ)|)).sum / t := by
  induction steps with
  | nil => exact ⟨0, fun t ht => by simp⟩
  | cons s rest ih =>
    obtain ⟨L, hL⟩ := ih (fun s' hs' => hh s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hper s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hok s' (List.mem_cons_of_mem _ hs'))
    obtain ⟨K, hK⟩ := sbp_step P hP s.1 (hh s (List.mem_cons_self ..)) s.2.1 s.2.2.1 s.2.2.2
      (hper s (List.mem_cons_self ..)) (hok s (List.mem_cons_self ..))
    refine ⟨K + L, fun t ht => ?_⟩
    have h1 := hK t ht
    have h2 := hL t ht
    simp only [List.map_cons, List.sum_cons]
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    rw [add_div]
    refine le_trans ?_ (add_le_add h1 h2)
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring

theorem sbp_main (P : ℕ) (hP : 0 < P) (steps : List SbpStep)
    (hh : ∀ s ∈ steps, 1 ≤ s.1) (hper : ∀ s ∈ steps, ∀ j, s.2.1 (j + P) = s.2.1 j)
    (hok : ∀ s ∈ steps, SbpOK P s.2.1 s.2.2.1 s.2.2.2) (hsum : sbpM steps = 0) :
    ∃ L : ℝ, ∀ t : ℕ, 1 ≤ t → |((sbpF steps t : ℚ) : ℝ) - L| ≤ ((sbpE steps : ℚ) : ℝ) / t := by
  obtain ⟨L, hL⟩ := sbp_list P hP steps hh hper hok
  refine ⟨L, fun t ht => ?_⟩
  have h := hL t ht
  have hs : (steps.map fun s => ((s.2.2.1 : ℚ) : ℝ)).sum = 0 := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hsum
    simp only [sbpM, Rat.cast_zero] at this
    rw [← this, Rat.cast_list_sum, List.map_map]; rfl
  rw [hs, zero_mul, sub_zero] at h
  have e1 : ((sbpF steps t : ℚ) : ℝ) =
      (steps.map fun s => ∑ i ∈ range (t / s.1), ((s.2.1 (i + 1) : ℚ) : ℝ) / ((i : ℝ) + 1)).sum := by
    unfold sbpF
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    simp only [Function.comp]
    rw [sbp_Icc_range]
    push_cast; rfl
  have e2 : ((sbpE steps : ℚ) : ℝ) =
      (steps.map fun s => (s.1 : ℝ) * (((s.2.2.2 : ℚ) : ℝ) + |((s.2.2.1 : ℚ) : ℝ)|)).sum := by
    unfold sbpE
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
  rw [e1, e2]; exact h

/-! ### computed data of one step (a caller checks it by `decide +kernel`) -/

/-- `c 1 + ... + c n` -/
def sbpSum (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => sbpSum c n + c (n + 1)

/-- the mean of `c` over one period `P` -/
def sbpMean (P : ℕ) (c : ℕ → ℚ) : ℚ := sbpSum c P / P

/-- running data: (partial sum of `c - m`, running max, running min) -/
def sbpRun (c : ℕ → ℚ) (m : ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (0, 0, 0)
  | n + 1 =>
    match sbpRun c m n with
    | (s, mx, mn) => (s + (c (n + 1) - m), max mx (s + (c (n + 1) - m)), min mn (s + (c (n + 1) - m)))

/-- `Δ` = max minus min of the partial sums `s_r = ∑_{j ≤ r} (c j - m)`, `r = 0..P` -/
def sbpDelta (P : ℕ) (c : ℕ → ℚ) : ℚ :=
  match sbpRun c (sbpMean P c) P with
  | (_, mx, mn) => mx - mn

theorem sbpSum_eq (c : ℕ → ℚ) (n : ℕ) : sbpSum c n = ∑ i ∈ range n, c (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sbpSum, ih, Finset.sum_range_succ]

theorem sbpRun_spec (c : ℕ → ℚ) (m : ℚ) (n : ℕ) :
    ∃ mx mn : ℚ, sbpRun c m n = (∑ i ∈ range n, (c (i + 1) - m), mx, mn) ∧
      ∀ r ≤ n, mn ≤ (∑ i ∈ range r, (c (i + 1) - m)) ∧ (∑ i ∈ range r, (c (i + 1) - m)) ≤ mx := by
  induction n with
  | zero =>
    refine ⟨0, 0, rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    simp
  | succ n ih =>
    obtain ⟨mx, mn, h1, h2⟩ := ih
    refine ⟨max mx (∑ i ∈ range n, (c (i + 1) - m) + (c (n + 1) - m)),
      min mn (∑ i ∈ range n, (c (i + 1) - m) + (c (n + 1) - m)), ?_, ?_⟩
    · rw [sbpRun, h1]; simp only [Finset.sum_range_succ]
    · intro r hr
      rcases Nat.lt_or_ge r (n + 1) with hlt | hge
      · have := h2 r (by omega)
        exact ⟨le_trans (min_le_left _ _) this.1, le_trans this.2 (le_max_left _ _)⟩
      · obtain rfl : r = n + 1 := by omega
        rw [Finset.sum_range_succ]
        exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- the computed mean and `Δ` satisfy the hypothesis of the main theorem, for every `c` -/
theorem sbp_ok_computed (P : ℕ) (hP : 0 < P) (c : ℕ → ℚ) : SbpOK P c (sbpMean P c) (sbpDelta P c) := by
  have hm : (∑ i ∈ range P, c (i + 1)) = P * sbpMean P c := by
    unfold sbpMean; rw [sbpSum_eq]; field_simp
  refine ⟨hm, fun r hr r' hr' => ?_⟩
  obtain ⟨mx, mn, h1, h2⟩ := sbpRun_spec c (sbpMean P c) P
  have e : sbpDelta P c = mx - mn := by unfold sbpDelta; rw [h1]
  rw [e]
  have a := h2 r hr
  have b := h2 r' hr'
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- scaling a step by a number `v` (used for the bands: `v` times a fixed indicator) -/
theorem sbp_ok_scale (P : ℕ) (c : ℕ → ℚ) (m Δ v : ℚ) (h : SbpOK P c m Δ) :
    SbpOK P (fun j => v * c j) (v * m) (|v| * Δ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun r hr r' hr' => ?_⟩
  · simp only [← Finset.mul_sum, h1]; ring
  · have := h2 r hr r' hr'
    have e : ((∑ i ∈ range r, (v * c (i + 1) - v * m)) - ∑ i ∈ range r', (v * c (i + 1) - v * m))
        = v * ((∑ i ∈ range r, (c (i + 1) - m)) - ∑ i ∈ range r', (c (i + 1) - m)) := by
      simp only [← mul_sub, ← Finset.mul_sum]
    show |(∑ i ∈ range r, (v * c (i + 1) - v * m)) - ∑ i ∈ range r', (v * c (i + 1) - v * m)| ≤ |v| * Δ
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

/-- the corollary with no `L`: for `s, t ≥ 1`, `|F(t) - F(s)| ≤ E/t + E/s` -/
theorem sbp_diff (P : ℕ) (hP : 0 < P) (steps : List SbpStep)
    (hh : ∀ s ∈ steps, 1 ≤ s.1) (hper : ∀ s ∈ steps, ∀ j, s.2.1 (j + P) = s.2.1 j)
    (hok : ∀ s ∈ steps, SbpOK P s.2.1 s.2.2.1 s.2.2.2) (hsum : sbpM steps = 0) (s t : ℕ)
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    |((sbpF steps t : ℚ) : ℝ) - ((sbpF steps s : ℚ) : ℝ)| ≤ ((sbpE steps : ℚ) : ℝ) / t + ((sbpE steps : ℚ) : ℝ) / s := by
  obtain ⟨L, hL⟩ := sbp_main P hP steps hh hper hok hsum
  have h1 := hL t ht
  have h2 := hL s hs
  calc _ = |(((sbpF steps t : ℚ) : ℝ) - L) - (((sbpF steps s : ℚ) : ℝ) - L)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)

/-! ## PART 4: the bridge to the steps and the sharp bound -/

/-! ### from the list of steps to the weights -/

theorem sbp_swap_one (h : ℕ) (hh : 1 ≤ h) (c : ℕ → ℚ) (t : ℕ) :
    ∑ j ∈ Icc 1 (t / h), c j / (j : ℚ) = ∑ j ∈ Icc 1 t, (if h ≤ t / j then c j else 0) / (j : ℚ) := by
  have hfil : Icc 1 (t / h) = (Icc 1 t).filter (fun j => h ≤ t / j) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : j * h ≤ t := (Nat.le_div_iff_mul_le (by omega)).mp h2
      refine ⟨⟨h1, ?_⟩, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [mul_comm h j])⟩
      nlinarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp h3
      exact ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [mul_comm h j])⟩
  rw [hfil, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem sbp_swap (l : List SbpStep) (hl : ∀ s ∈ l, 1 ≤ s.1) (t : ℕ) :
    sbpF l t = ∑ j ∈ Icc 1 t, ((l.map fun s => if s.1 ≤ t / j then s.2.1 j else 0).sum) / (j : ℚ) := by
  induction l with
  | nil => simp [sbpF]
  | cons s rest ih =>
    have ih' := ih (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
    have e : sbpF (s :: rest) t = (∑ j ∈ Icc 1 (t / s.1), s.2.1 j / (j : ℚ)) + sbpF rest t := by
      simp [sbpF]
    rw [e, ih', sbp_swap_one s.1 (hl s (List.mem_cons_self ..)) s.2.1 t, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [List.map_cons, List.sum_cons]
    ring


/-! ## The steps of a row `d > 1`: jumps `Wq g h - Wq g (h-1)` (integers, unit 1e-6), `h = 6..60` -/

theorem sbp_listrange (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- jump at `h` of the class `gcd (d j, 420)`, as an integer (unit 1e-6) -/
def t4bRowI (d h j : ℕ) : ℤ := (Wq (Nat.gcd (d * j) 420) h : ℤ) - (Wq (Nat.gcd (d * j) 420) (h - 1) : ℤ)

def t4bRowC (d h j : ℕ) : ℚ := (t4bRowI d h j : ℚ) / 1000000

/-- the steps `h = 6..60` of the row `d` -/
def t4bSteps (d : ℕ) : List SbpStep :=
  (List.range 55).map fun i =>
    (i + 6, t4bRowC d (i + 6), sbpMean 420 (t4bRowC d (i + 6)), sbpDelta 420 (t4bRowC d (i + 6)))

/-- `E_d` -/
def t4bE (d : ℕ) : ℚ := sbpE (t4bSteps d)

theorem t4b_gcd_per (d j : ℕ) : Nat.gcd (d * (j + 420)) 420 = Nat.gcd (d * j) 420 := by
  rw [Nat.mul_add, show d * 420 = 420 * d by ring]
  exact Nat.gcd_add_mul_left_left 420 (d * j) d

theorem t4b_hh (d : ℕ) : ∀ s ∈ t4bSteps d, 1 ≤ s.1 := by
  intro s hs
  unfold t4bSteps at hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  simp

theorem t4b_per (d : ℕ) : ∀ s ∈ t4bSteps d, ∀ j, s.2.1 (j + 420) = s.2.1 j := by
  intro s hs j
  unfold t4bSteps at hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  simp only [t4bRowC, t4bRowI, t4b_gcd_per]

theorem t4b_ok (d : ℕ) : ∀ s ∈ t4bSteps d, SbpOK 420 s.2.1 s.2.2.1 s.2.2.2 := by
  intro s hs
  unfold t4bSteps at hs
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
  dsimp only
  exact sbp_ok_computed 420 (by norm_num) (t4bRowC d (i + 6))

/-- telescoping of the jumps of one class `g ∣ 420` -/
theorem Wq_tele (g k : ℕ) (hg : g ∣ 420) :
    ∑ i ∈ Finset.range 55, (if i + 6 ≤ k then ((Wq g (i + 6) : ℚ) - (Wq g (i + 5) : ℚ)) else 0) = (Wq g k : ℚ) := by
  have key : ∀ n, n ≤ 55 → ∑ i ∈ Finset.range n, (if i + 6 ≤ k then ((Wq g (i + 6) : ℚ) - (Wq g (i + 5) : ℚ)) else 0)
      = (Wq g (min n (k - 5) + 5) : ℚ) - (Wq g 5 : ℚ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      by_cases hk : n + 6 ≤ k
      · simp only [hk, ↓reduceIte]
        rw [show min (n + 1) (k - 5) = n + 1 by omega, show min n (k - 5) = n by omega]
        ring
      · simp only [hk, ↓reduceIte]
        rw [show min (n + 1) (k - 5) = min n (k - 5) by omega]
        ring
  rw [key 55 le_rfl, Wq_lo g hg 5 (by omega)]
  simp only [Nat.cast_zero, sub_zero]
  by_cases hk : k < 60
  · by_cases hk5 : k < 5
    · rw [show min 55 (k - 5) + 5 = 5 by omega, Wq_lo g hg 5 (by omega), Wq_lo g hg k (by omega)]
    · rw [show min 55 (k - 5) + 5 = k by omega]
  · rw [show min 55 (k - 5) + 5 = 60 by omega, Wq_ge g 60 le_rfl, Wq_ge g k (by omega)]

theorem t4b_steps_sum (d : ℕ) (hd : d ∣ 420) (j k : ℕ) :
    ((t4bSteps d).map fun s => if s.1 ≤ k then s.2.1 j else 0).sum
      = (Wq (Nat.gcd (d * j) 420) k : ℚ) / 1000000 := by
  have hg : Nat.gcd (d * j) 420 ∣ 420 := Nat.gcd_dvd_right _ _
  unfold t4bSteps
  rw [List.map_map, sbp_listrange]
  have h1 : ∀ i ∈ Finset.range 55, ((fun s : SbpStep => if s.1 ≤ k then s.2.1 j else 0) ∘
      (fun i => ((i + 6, t4bRowC d (i + 6), sbpMean 420 (t4bRowC d (i + 6)), sbpDelta 420 (t4bRowC d (i + 6))) : SbpStep))) i
      = (if i + 6 ≤ k then ((Wq (Nat.gcd (d * j) 420) (i + 6) : ℚ) - (Wq (Nat.gcd (d * j) 420) (i + 5) : ℚ)) else 0) / 1000000 := by
    intro i _
    simp only [Function.comp]
    by_cases hk : i + 6 ≤ k
    · simp only [hk, ↓reduceIte, t4bRowC, t4bRowI]
      push_cast
      try rfl
    · simp [hk]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Wq_tele _ k hg]

theorem t4b_M (d : ℕ) (hd : d ∣ 420) : sbpM (t4bSteps d) = 0 := by
  unfold sbpM t4bSteps
  rw [List.map_map, sbp_listrange]
  have e : ∀ i ∈ Finset.range 55, sbpMean 420 (t4bRowC d (i + 6)) =
      (∑ j ∈ Finset.range 420, (((Wq (Nat.gcd (d * (j + 1)) 420) (i + 6) : ℚ) - (Wq (Nat.gcd (d * (j + 1)) 420) (i + 5) : ℚ)) / 1000000)) / 420 := by
    intro i _
    unfold sbpMean
    rw [sbpSum_eq]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [t4bRowC, t4bRowI]
    push_cast
    try rfl
  simp only [Function.comp]
  rw [Finset.sum_congr rfl e]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j ∈ Finset.range 420, ∑ i ∈ Finset.range 55,
      ((Wq (Nat.gcd (d * (j + 1)) 420) (i + 6) : ℚ) - (Wq (Nat.gcd (d * (j + 1)) 420) (i + 5) : ℚ)) = 0 := by
    intro j _
    have h := Wq_tele (Nat.gcd (d * (j + 1)) 420) 100 (Nat.gcd_dvd_right _ _)
    rw [Finset.sum_congr rfl (fun i hi => (ite_cond_eq_true _ _ (by have := Finset.mem_range.mp hi; simp only [eq_iff_iff, iff_true]; omega) :
      (if i + 6 ≤ 100 then ((Wq (Nat.gcd (d * (j + 1)) 420) (i + 6) : ℚ) - (Wq (Nat.gcd (d * (j + 1)) 420) (i + 5) : ℚ)) else 0)
        = ((Wq (Nat.gcd (d * (j + 1)) 420) (i + 6) : ℚ) - (Wq (Nat.gcd (d * (j + 1)) 420) (i + 5) : ℚ))))] at h
    rw [h, Wq_ge _ 100 (by norm_num)]
    simp
  rw [Finset.sum_congr rfl this]; simp

theorem t4b_rcF (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (t : ℕ) : rcF 6 420 W4b d t = sbpF (t4bSteps d) t := by
  rw [sbp_swap _ (t4b_hh d) t]
  have h1 : ∀ j ∈ Icc 1 t, ((t4bSteps d).map fun s => if s.1 ≤ t / j then s.2.1 j else 0).sum / (j : ℚ)
      = W4b (Nat.gcd (d * j) 420) (t / j) / (j : ℚ) := by
    intro j _
    rw [t4b_steps_sum d hd]
    have hg : Nat.gcd (d * j) 420 ≠ 1 := by
      intro h
      have : d ∣ Nat.gcd (d * j) 420 := Nat.dvd_gcd (dvd_mul_right d j) hd
      rw [h] at this
      exact hd1 (Nat.dvd_one.1 this)
    unfold W4b
    rw [Wq_eq_W _ (mem_divs _ (Nat.gcd_dvd_right _ _)) hg]
  rw [Finset.sum_congr rfl h1]
  unfold rcF
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, le_trans hj.2 (Nat.div_le_self _ _)⟩
  · intro j hj hj'
    simp only [Finset.mem_Icc, not_and, not_le] at hj hj'
    have h2 : t / 6 < j := hj' hj.1
    have h3 : t < j * 6 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp h2
    have h4 : t / j < 6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have hg : Nat.gcd (d * j) 420 ≠ 1 := by
      intro h
      have : d ∣ Nat.gcd (d * j) 420 := Nat.dvd_gcd (dvd_mul_right d j) hd
      rw [h] at this
      exact hd1 (Nat.dvd_one.1 this)
    unfold W4b
    rw [← Wq_eq_W _ (mem_divs _ (Nat.gcd_dvd_right _ _)) hg, Wq_lo _ (Nat.gcd_dvd_right _ _) _ h4]
    simp

/-- THE BRIDGE AND THE BOUND for a row `d ∣ 420`, `d ≠ 1`: a real `L` with `|F_d(t) - L| ≤ E_d / t` for all `t ≥ 1`;
`F_d(t) = rcF 6 420 W4b d t`, `E_d = t4bE d = ∑ h (Δ_h + |m_h|)` -/
theorem t4b_sharp (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) :
    ∃ L : ℝ, ∀ t : ℕ, 1 ≤ t → |((rcF 6 420 W4b d t : ℚ) : ℝ) - L| ≤ ((t4bE d : ℚ) : ℝ) / t := by
  obtain ⟨L, hL⟩ := sbp_main 420 (by norm_num) (t4bSteps d) (t4b_hh d) (t4b_per d) (t4b_ok d) (t4b_M d hd)
  exact ⟨L, fun t ht => by rw [t4b_rcF d hd hd1 t]; exact hL t ht⟩

/-! ## `E_d` in integers: `E_d = eNum d / (420 * 10^6)` -/

/-- `a 1 + ... + a n` -/
def iSum (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => iSum a n + a (n + 1)

/-- max and min on `ℤ` with the core instances only (the Mathlib `max` is slow in the kernel) -/
def imax (a b : ℤ) : ℤ := if a ≤ b then b else a
def imin (a b : ℤ) : ℤ := if a ≤ b then a else b

theorem cast_imax (a b : ℤ) : ((imax a b : ℤ) : ℚ) = max (a : ℚ) b := by
  unfold imax
  split_ifs with h
  · rw [max_eq_right (by exact_mod_cast h)]
  · rw [max_eq_left (by exact_mod_cast (not_le.mp h).le)]

theorem cast_imin (a b : ℤ) : ((imin a b : ℤ) : ℚ) = min (a : ℚ) b := by
  unfold imin
  split_ifs with h
  · rw [min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right (by exact_mod_cast (not_le.mp h).le)]

/-- one step of the running data -/
def iAdd (s mx mn x : ℤ) : ℤ × ℤ × ℤ := (s + x, imax mx (s + x), imin mn (s + x))

/-- integer version of `sbpRun`: `s_r = P * (a 1 + .. + a r) - r * T`, running max and min -/
def iRun (P : ℤ) (a : ℕ → ℤ) (T : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | n + 1 => match iRun P a T n with
    | (s, mx, mn) => iAdd s mx mn (P * a (n + 1) - T)

theorem iRun_spec (a : ℕ → ℤ) (c : ℕ → ℚ) (K : ℚ) (hK : 0 < K) (hc : ∀ j, c j = (a j : ℚ) / K)
    (P : ℕ) (hP : 0 < P) (T : ℤ) (n : ℕ) :
    sbpRun c ((T : ℚ) / (P * K)) n =
      (((iRun P a T n).1 : ℚ) / (P * K), ((iRun P a T n).2.1 : ℚ) / (P * K), ((iRun P a T n).2.2 : ℚ) / (P * K)) := by
  have hPK : (0 : ℚ) < P * K := by positivity
  induction n with
  | zero => simp [sbpRun, iRun]
  | succ n ih =>
    rcases hrun : iRun P a T n with ⟨s, mx, mn⟩
    rw [sbpRun, ih, hrun]
    simp only [iRun, hrun, iAdd]
    have e : (s : ℚ) / (P * K) + (c (n + 1) - (T : ℚ) / (P * K)) = ((s + (P * a (n + 1) - T) : ℤ) : ℚ) / (P * K) := by
      rw [hc]; push_cast; field_simp
    rw [e]
    ext <;> simp only [cast_imax, cast_imin, max_div_div_right hPK.le, min_div_div_right hPK.le]

theorem sbpSum_int (a : ℕ → ℤ) (c : ℕ → ℚ) (K : ℚ) (hc : ∀ j, c j = (a j : ℚ) / K) (n : ℕ) :
    sbpSum c n = (iSum a n : ℚ) / K := by
  induction n with
  | zero => simp [sbpSum, iSum]
  | succ n ih => rw [sbpSum, ih, iSum, hc]; push_cast; ring

theorem sbpMean_int (a : ℕ → ℤ) (c : ℕ → ℚ) (K : ℚ) (hc : ∀ j, c j = (a j : ℚ) / K) (P : ℕ) :
    sbpMean P c = (iSum a P : ℚ) / (P * K) := by
  unfold sbpMean
  rw [sbpSum_int a c K hc, div_div, mul_comm]

theorem sbpDelta_int (a : ℕ → ℤ) (c : ℕ → ℚ) (K : ℚ) (hK : 0 < K) (hc : ∀ j, c j = (a j : ℚ) / K)
    (P : ℕ) (hP : 0 < P) :
    sbpDelta P c = (((iRun P a (iSum a P) P).2.1 - (iRun P a (iSum a P) P).2.2 : ℤ) : ℚ) / (P * K) := by
  have hPK : (0 : ℚ) < P * K := by positivity
  unfold sbpDelta
  rw [sbpMean_int a c K hc P, iRun_spec a c K hK hc P hP]
  push_cast
  ring

/-- the numerator of `E_d` (integer, unit `1/(420 * 10^6)`) -/
def eNum (d : ℕ) : ℤ :=
  ((List.range 55).map fun i =>
    ((i + 6 : ℕ) : ℤ) * (((iRun 420 (t4bRowI d (i + 6)) (iSum (t4bRowI d (i + 6)) 420) 420).2.1
      - (iRun 420 (t4bRowI d (i + 6)) (iSum (t4bRowI d (i + 6)) 420) 420).2.2) + ((iSum (t4bRowI d (i + 6)) 420).natAbs : ℤ))).sum

theorem int_list_sum_cast (l : List ℕ) (f : ℕ → ℤ) :
    (((l.map f).sum : ℤ) : ℚ) = (l.map fun x => (f x : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; rw [Int.cast_add, ih]

theorem t4bE_eq (d : ℕ) : t4bE d = (eNum d : ℚ) / (420 * 1000000) := by
  unfold t4bE sbpE t4bSteps eNum
  rw [List.map_map, int_list_sum_cast, sbp_listrange, sbp_listrange, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hc : ∀ j, t4bRowC d (i + 6) j = ((t4bRowI d (i + 6) j : ℤ) : ℚ) / 1000000 := fun j => rfl
  have h1 := sbpMean_int (t4bRowI d (i + 6)) (t4bRowC d (i + 6)) 1000000 hc 420
  have h2 := sbpDelta_int (t4bRowI d (i + 6)) (t4bRowC d (i + 6)) 1000000 (by norm_num) hc 420 (by norm_num)
  simp only [Function.comp]
  rw [h1, h2]
  push_cast
  rw [abs_div, abs_of_pos (show (0 : ℚ) < 420 * 1000000 by norm_num)]
  ring
/-! ## The generic lemma -/

theorem cov4b_gen (d : ℕ) (hd : d ∣ 420) (hd1 : d ≠ 1) (M V B : ℕ) (hM : 1 ≤ M)
    (hcov : Cov d M V) (hE : eNum d ≤ (B : ℤ))
    (hnum : 100000000000000000 * (420000000 * M * (M + 1) + B * (2 * M + 1)) ≤ V * (420000000 * M * (M + 1))) :
    ∀ t, 6 ≤ t → 1 ≤ rcF 6 420 W4b d t := by
  intro t ht6
  by_cases htM : t ≤ M
  · have := (cov_of hcov).2 t ht6 htM
    rw [rcF_eq_Fn d hd hd1]
    unfold lo1 at this
    push_cast at this
    linarith
  · push_neg at htM
    obtain ⟨L, hL⟩ := t4b_sharp d hd hd1
    have hLt := hL t (by omega)
    have hLM := hL M hM
    rw [rcF_eq_Fn d hd hd1] at hLt hLM
    have hV : (V : ℝ) / 100000000000000000 ≤ ((R5SF.Fn 1000000 Wq d M : ℚ) : ℝ) := by
      have := (cov_of hcov).1
      have h2 : ((V : ℚ) : ℝ) ≤ ((100000000000000000 * R5SF.Fn 1000000 Wq d M : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hEq : ((t4bE d : ℚ) : ℝ) = (eNum d : ℝ) / (420 * 1000000) := by
      rw [t4bE_eq]; push_cast; ring
    have hBR : (eNum d : ℝ) ≤ (B : ℝ) := by exact_mod_cast hE
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hE0 : 0 ≤ ((t4bE d : ℚ) : ℝ) := by
      have h0 : 0 ≤ ((t4bE d : ℚ) : ℝ) / t := le_trans (abs_nonneg _) hLt
      by_contra hneg
      push_neg at hneg
      exact absurd h0 (not_le.mpr (div_neg_of_neg_of_pos hneg htpos))
    have hEB : ((t4bE d : ℚ) : ℝ) ≤ (B : ℝ) / (420 * 1000000) := by
      rw [hEq]; exact div_le_div_of_nonneg_right hBR (by norm_num)
    have htM' : (M : ℝ) + 1 ≤ t := by exact_mod_cast htM
    have e1 : ((t4bE d : ℚ) : ℝ) / t ≤ (B : ℝ) / (420 * 1000000) / ((M : ℝ) + 1) := by
      calc ((t4bE d : ℚ) : ℝ) / t ≤ ((t4bE d : ℚ) : ℝ) / ((M : ℝ) + 1) :=
            div_le_div_of_nonneg_left hE0 (by positivity) htM'
        _ ≤ _ := div_le_div_of_nonneg_right hEB (by positivity)
    have e2 : ((t4bE d : ℚ) : ℝ) / M ≤ (B : ℝ) / (420 * 1000000) / (M : ℝ) :=
      div_le_div_of_nonneg_right hEB hMpos.le
    have hn : (100000000000000000 : ℝ) * (420000000 * M * (M + 1) + B * (2 * M + 1)) ≤ V * (420000000 * M * (M + 1)) := by
      exact_mod_cast hnum
    have hfin : 1 + (B : ℝ) / (420 * 1000000) / (M : ℝ) + (B : ℝ) / (420 * 1000000) / ((M : ℝ) + 1) ≤ (V : ℝ) / 100000000000000000 := by
      have hA : (0 : ℝ) < 420000000 * M * (M + 1) := by positivity
      have : 1 + (B : ℝ) / (420 * 1000000) / (M : ℝ) + (B : ℝ) / (420 * 1000000) / ((M : ℝ) + 1)
          = (420000000 * M * (M + 1) + B * (2 * M + 1)) / (420000000 * M * (M + 1)) := by
        field_simp; ring
      rw [this, div_le_div_iff₀ hA (by norm_num)]
      linarith
    have h1 := (abs_le.mp hLt).1
    have h2 := (abs_le.mp hLM).2
    have hcastM : ((R5SF.Fn 1000000 Wq d M : ℚ) : ℝ) = ((R5SF.Fn 1000000 Wq d M : ℚ) : ℝ) := rfl
    have : (1 : ℝ) ≤ ((R5SF.Fn 1000000 Wq d t : ℚ) : ℝ) := by linarith
    rw [rcF_eq_Fn d hd hd1]
    exact_mod_cast this



end R5Row4b
