import OMAReductions.R_oeis_a002110_R1_H2_R1

namespace OMA.P_oeis_a002110_R1_H2_R1_H1

open OMA.S_oeis_a002110

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

def M : ℕ := 13658785750776674518861903560795824631334265755350826794122553081311564693756957032897688068908855170438031155360752440764852594093955440235209671668957437745551959190989698670253042112260802707594787966519440888224533717293464827871483998795349610474622389958295917330093814726084579678869157621618245364370163324515745570695955571034565245314049833964625028192882619834064932505642520312948693374954562695532974784642029027418345848910103139547292839940144469190347516036120314599845075307228057834774080744713488317079844014393089041320719571773410490708471032842970643877196470306349777662598577083723782736235676070597312530267641936456122074234404788765576714569349347386023370441540507678126403432570190800758472655908143994420222282536649490854686021990416491520920338895958531929136853301409201567038562957067602958858810033246997014003136676232974299602217856726660878230924691439619346805470943450026882230745650760795247176755705398201704470278420521672392065092689033189918671704682876887391139084056531693831906759404839299783208838804086718401824317235076513312030196403052353644235331441331366299241679676330477105776545318146341350778558404759852274704737086135308649639048783955781261674984332097700483567427799711707266697664035548014099598937003889806550209724367865140856928674369152181499148558931237296599851194690516472284538222230517673331949368581971184784031003391170588410088015568300764563544110143905010484724205654117257538888369364162203303621737772029602328392969091561867071572204955239062155684470711404665777290896527844730056839427594688582495918519364536059297617128237389928780829585781977745838111816715788596551623602755314160247592604285215354876120798278148975099526074313894039967015227257778183090580848845689680230515226344765060017824673021756205330404351672786418600108415903431630500510415767624518353652498879182402725976713270918162108810020217588653614081537258265735635596331191103078315373831805314107872024498413253155474105481195322227682932339601696239803887955808565397085530824922173793025242614808364049006108660779724165208269360162299163556097089768393569700999712252046247704381361394435074600159438581815633716547744219502457655867467496595693991080013692345552550631800918186635945515238243239086740334527560638923016893944449565160646295504590043590067005686388026818540313370460650463219122381782050603163590988795963410873406867438545407941319986977680301157149016783709311802540990242001133038620127357236860204314275552406464068864245770486360262499969657999949964935749722577362537407629117526799249822530364983297658924569033110969384890151350755452199370017140497679754675182644147995752833050466112737665988741234839482972705500028264459596495288059752134995749163338823355532669734792049611864680591444533367849048861140760908398109608990153240891775163349909522075108818508727810110333848326450087813612883184182411134320110114569328072560566287145274549979113809075951793062151025838819021033249588359719013532788025375533020136423917201244116461763289163081080429274028091088914234168164641198382619264736060122298212962024337804235890351966910200441151858523600932243989375602808531133958619074670632667098541867045048164715084510121040449441313313604369954776198944750808586970241172221894088012169634790205695449577368598902994920183524223090854414748708224329100712265021225629825832448146965324752405117467343706500373589701889036008910132007586618833681711149382741363283817785417013720621152430497066486246898788752307141213634624286922142905489929905836177653628454460351731081850695293580685597041008022941376190773994514572952901016454908086636236301045319980329068875901490413433445689163854475241858905625132066736422339623761944041411114509134623437533600728291171173329543721376090099799260454545414825194450484951048077713692914241030186162923923544229057651674126631699910693478561936975038961797336838417202056036914671940838159978495136448108701708201255981224551571643734404626516733583709153545124065219034778014595233010480211150787813128387058979530548685010005209638864576778698472163344407132110217895249834429097929019125458426733328853896696522092246501169430116926256017470776589363675160439913279896122678360438534078612410409146106918859723718214765147474968441390214278751134102650606843382467106634657688256343690965908274607428027507570031998306132550097476475926862754902310275787845613379952653743775173627727091924722944304401956568393786288794048875231273640384239144355795355163132914688815997692029592461004094225835172283319242167154166010538546538064599298380550689989216358523231196356789803251992069011745912635560875247093787772318302549481144071335036907342162307801070025531585587232045864599976147898400946598166762803393591186815407557891097581106759127240136006953607235586196573031454977446182386026962489140065852606529602974398715334390412486973946958850635292609479666246308510840747919469993861653045089014160461956028344379953381050391659798408497419501435584726964221271171812913678501496584427534278777959661904959202892823792789033412467209727865786594212040109824015695878389937174056970179282572620904760857970659948836020806545002005371159909322731730998588510914718656517006867444824663364937110674860263609857743854114354281856822283923534170844154118146253272283755973765075837715882762467060282242231330626803704107617063480411017921741891188624546602460560481485314756888946823710448774325312790348074110090202491092600532036302935411026492685638755953396127940279646695241091060924078027850353943003078688591661954579563418614881029239427898526947733280922425700417043535940123631352851032392322666413533531297827820015347893140011493548

def badPrimes : List ℕ := [1327, 4297, 4831, 5351, 5591, 5749, 6491, 6917, 7253, 7759, 7963, 8389, 8467, 8893, 9551, 9973, 10799, 11743, 12163, 12853, 13063, 13187, 13933, 13967, 14107, 14251, 14983, 15683, 15823, 16141, 16381, 16573, 17257, 17627, 18553, 18803]

abbrev Trial (p : ℕ) : Prop := 2 ≤ p ∧ ∀ q ∈ smallPrimes, q * q ≤ p → p % q ≠ 0

def trialBool (p : ℕ) : Bool := decide (Trial p)

def gapBool (p : ℕ) : Bool :=
  (List.range 29).any (fun r => M.testBit (p + 1 + r)) || decide (p ∈ badPrimes)

def maskChunk (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => trialBool (lo + i) == M.testBit (lo + i))

def gapChunk (lo len : ℕ) : Bool :=
  (List.range len).all (fun i => !(M.testBit (lo + i)) || gapBool (lo + i))

def comboChunk (lo ml gl : ℕ) : Bool := maskChunk lo ml && gapChunk lo gl

set_option maxRecDepth 100000 in
lemma combo0 : comboChunk 0 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo1 : comboChunk 900 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo2 : comboChunk 1800 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo3 : comboChunk 2700 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo4 : comboChunk 3600 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo5 : comboChunk 4500 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo6 : comboChunk 5400 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo7 : comboChunk 6300 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo8 : comboChunk 7200 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo9 : comboChunk 8100 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo10 : comboChunk 9000 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo11 : comboChunk 9900 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo12 : comboChunk 10800 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo13 : comboChunk 11700 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo14 : comboChunk 12600 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo15 : comboChunk 13500 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo16 : comboChunk 14400 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo17 : comboChunk 15300 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo18 : comboChunk 16200 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo19 : comboChunk 17100 900 900 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma combo20 : comboChunk 18000 899 869 = true := by
  decide +kernel

lemma maskChunk_spec {lo len p : ℕ} (h : maskChunk lo len = true)
    (hlo : lo ≤ p) (hhi : p < lo + len) : Trial p ↔ M.testBit p = true := by
  unfold maskChunk at h
  have hmem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp h (p - lo) hmem
  have heq : lo + (p - lo) = p := by omega
  rw [heq] at hb
  cases hbit : M.testBit p with
  | false =>
      have hbf : trialBool p = false := by simpa [hbit] using hb
      have ht : ¬ Trial p := by simpa [trialBool] using hbf
      constructor
      · intro h; exact (ht h).elim
      · intro h; cases h
  | true =>
      have hbt : trialBool p = true := by simpa [hbit] using hb
      have ht : Trial p := by simpa [trialBool] using hbt
      constructor
      · intro _; trivial
      · intro _; exact ht

lemma gapChunk_spec {lo len p : ℕ} (h : gapChunk lo len = true)
    (hlo : lo ≤ p) (hhi : p < lo + len) (hbit : M.testBit p = true) :
    (∃ r : Fin (p + 30), p < r.val ∧ M.testBit r.val = true) ∨ p ∈ badPrimes := by
  unfold gapChunk at h
  have hmem : p - lo ∈ List.range len := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp h (p - lo) hmem
  have heq : lo + (p - lo) = p := by omega
  rw [heq] at hb
  have hgap : gapBool p = true := by simpa [hbit] using hb
  unfold gapBool at hgap
  rcases Bool.or_eq_true.mp hgap with hclose | hbad
  · obtain ⟨i, hi, hbi⟩ := List.any_eq_true.mp hclose
    have hi29 : i < 29 := by simpa using hi
    have hbound : p + 1 + i < p + 30 := by omega
    refine Or.inl ⟨⟨p + 1 + i, hbound⟩, by change p < p + 1 + i; omega, ?_⟩
    simpa [Nat.add_assoc] using hbi
  · exact Or.inr (by simpa using hbad)

lemma comboMask_spec {lo ml gl p : ℕ} (h : comboChunk lo ml gl = true)
    (hlo : lo ≤ p) (hhi : p < lo + ml) : Trial p ↔ M.testBit p = true := by
  exact maskChunk_spec (Bool.and_eq_true.mp h).1 hlo hhi

lemma comboGap_spec {lo ml gl p : ℕ} (h : comboChunk lo ml gl = true)
    (hlo : lo ≤ p) (hhi : p < lo + gl) (hbit : M.testBit p = true) :
    (∃ r : Fin (p + 30), p < r.val ∧ M.testBit r.val = true) ∨ p ∈ badPrimes := by
  exact gapChunk_spec (Bool.and_eq_true.mp h).2 hlo hhi hbit

theorem trial_iff_M {p : ℕ} (hp : p < 18899) : Trial p ↔ M.testBit p = true := by
  have hk : p / 900 < 21 := by omega
  have hrem : p % 900 < 900 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p / 900
  · exact comboMask_spec combo0 (by omega) (by omega)
  · exact comboMask_spec combo1 (by omega) (by omega)
  · exact comboMask_spec combo2 (by omega) (by omega)
  · exact comboMask_spec combo3 (by omega) (by omega)
  · exact comboMask_spec combo4 (by omega) (by omega)
  · exact comboMask_spec combo5 (by omega) (by omega)
  · exact comboMask_spec combo6 (by omega) (by omega)
  · exact comboMask_spec combo7 (by omega) (by omega)
  · exact comboMask_spec combo8 (by omega) (by omega)
  · exact comboMask_spec combo9 (by omega) (by omega)
  · exact comboMask_spec combo10 (by omega) (by omega)
  · exact comboMask_spec combo11 (by omega) (by omega)
  · exact comboMask_spec combo12 (by omega) (by omega)
  · exact comboMask_spec combo13 (by omega) (by omega)
  · exact comboMask_spec combo14 (by omega) (by omega)
  · exact comboMask_spec combo15 (by omega) (by omega)
  · exact comboMask_spec combo16 (by omega) (by omega)
  · exact comboMask_spec combo17 (by omega) (by omega)
  · exact comboMask_spec combo18 (by omega) (by omega)
  · exact comboMask_spec combo19 (by omega) (by omega)
  · exact comboMask_spec combo20 (by omega) (by omega)

theorem gap_iff_M {p : ℕ} (hp : p < 18869) (hbit : M.testBit p = true) :
    (∃ r : Fin (p + 30), p < r.val ∧ M.testBit r.val = true) ∨ p ∈ badPrimes := by
  have hk : p / 900 < 21 := by omega
  have hrem : p % 900 < 900 := Nat.mod_lt _ (by norm_num)
  interval_cases h : p / 900
  · exact comboGap_spec combo0 (by omega) (by omega) hbit
  · exact comboGap_spec combo1 (by omega) (by omega) hbit
  · exact comboGap_spec combo2 (by omega) (by omega) hbit
  · exact comboGap_spec combo3 (by omega) (by omega) hbit
  · exact comboGap_spec combo4 (by omega) (by omega) hbit
  · exact comboGap_spec combo5 (by omega) (by omega) hbit
  · exact comboGap_spec combo6 (by omega) (by omega) hbit
  · exact comboGap_spec combo7 (by omega) (by omega) hbit
  · exact comboGap_spec combo8 (by omega) (by omega) hbit
  · exact comboGap_spec combo9 (by omega) (by omega) hbit
  · exact comboGap_spec combo10 (by omega) (by omega) hbit
  · exact comboGap_spec combo11 (by omega) (by omega) hbit
  · exact comboGap_spec combo12 (by omega) (by omega) hbit
  · exact comboGap_spec combo13 (by omega) (by omega) hbit
  · exact comboGap_spec combo14 (by omega) (by omega) hbit
  · exact comboGap_spec combo15 (by omega) (by omega) hbit
  · exact comboGap_spec combo16 (by omega) (by omega) hbit
  · exact comboGap_spec combo17 (by omega) (by omega) hbit
  · exact comboGap_spec combo18 (by omega) (by omega) hbit
  · exact comboGap_spec combo19 (by omega) (by omega) hbit
  · exact comboGap_spec combo20 (by omega) (by omega) hbit

lemma smallPrimes_two_le : ∀ q ∈ smallPrimes, 2 ≤ q := by
  decide +kernel

lemma smallPrimes_complete : ∀ q : Fin 138, q.val.Prime → q.val ∈ smallPrimes := by
  decide +kernel

theorem prime_iff_M {p : ℕ} (hp : p < 18899) : p.Prime ↔ M.testBit p = true := by
  rw [← trial_iff_M hp]
  constructor
  · intro hprime
    refine ⟨hprime.two_le, ?_⟩
    intro q hq hsq hmod
    have hq2 : 2 ≤ q := smallPrimes_two_le q hq
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have hqp : q < p := by nlinarith
    rcases hprime.eq_one_or_self_of_dvd q hdvd with hq1 | hpq
    · omega
    · subst p; nlinarith
  · intro ht
    by_contra hnp
    have hp2 := ht.1
    have hminprime : p.minFac.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : p.minFac < 138 := by nlinarith
    have hmem : p.minFac ∈ smallPrimes := smallPrimes_complete ⟨p.minFac, hlt⟩ hminprime
    exact ht.2 _ hmem hsq (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

lemma prime_gap_or_bad {p : ℕ} (hp : p < 18869) (hprime : p.Prime) :
    (∃ r : ℕ, p < r ∧ r < p + 30 ∧ r.Prime) ∨ p ∈ badPrimes := by
  have hb : M.testBit p = true := (prime_iff_M (by omega)).mp hprime
  rcases gap_iff_M hp hb with hclose | hbad
  · obtain ⟨r, hpr, hbit⟩ := hclose
    exact Or.inl ⟨r.val, hpr, r.isLt, (prime_iff_M (by omega)).mpr hbit⟩
  · exact Or.inr hbad

lemma card_lt_three_of_lt_30 {g : ℕ} (hg : g < 30) : g.primeFactors.card ≤ 2 := by
  have h : ∀ g : Fin 30, g.val.primeFactors.card ≤ 2 := by decide +kernel
  exact h ⟨g, hg⟩

set_option maxRecDepth 100000 in
lemma prime_18869 : Nat.Prime 18869 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, ?_⟩
  intro m hm2 hle hdvd
  have hm138 : m < 138 := by
    have hsqrt : Nat.sqrt 18869 < 138 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  interval_cases m <;> norm_num at hdvd

set_option maxRecDepth 100000 in
lemma prime_18899 : Nat.Prime 18899 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, ?_⟩
  intro m hm2 hle hdvd
  have hm138 : m < 138 := by
    have hsqrt : Nat.sqrt 18899 < 138 := Nat.sqrt_lt.mpr (by norm_num)
    omega
  interval_cases m <;> norm_num at hdvd

set_option maxRecDepth 100000 in
lemma between_18869_18899 : ∀ r : Fin 29, ¬ Nat.Prime (18869 + (r.val + 1)) := by
  let divisors : List ℕ := [2, 113, 2, 3, 2, 5, 2, 43, 2, 3, 2, 79, 2, 23, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2]
  let d (r : Fin 29) := divisors.getD r.val 1
  have checks : ∀ r : Fin 29, 2 ≤ d r ∧ d r < 18869 + (r.val + 1) ∧
      (18869 + (r.val + 1)) % d r = 0 := by decide +kernel
  intro r
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (checks r).2.2) (checks r).1 (checks r).2.1

lemma primorial_zero : primorialFirst 0 = 1 := by simp [primorialFirst]

lemma primorial_one : primorialFirst 1 = 2 := by
  simp [primorialFirst, Nat.nth_prime_zero_eq_two]

lemma primorial_two : primorialFirst 2 = 6 := by
  simp [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three]

lemma primorial_three : primorialFirst 3 = 30 := by
  simp [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

lemma goodPair0 : GoodPair 0 2 3 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_⟩
  · intro r h2 h3; omega
  · rw [← Nat.primeFactors_gcd (by norm_num : 2 + 1 ≠ 0) (by norm_num : 3 + 1 ≠ 0)]
    decide +kernel

lemma goodPair1 : GoodPair 1 3 5 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_⟩
  · intro r h3 h5; interval_cases r <;> decide
  · rw [← Nat.primeFactors_gcd (by norm_num : 3 + 1 ≠ 0) (by norm_num : 5 + 1 ≠ 0)]
    decide +kernel

lemma goodPair2 : GoodPair 2 23 29 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_⟩
  · intro r h23 h29; interval_cases r <;> decide
  · rw [← Nat.primeFactors_gcd (by norm_num : 23 + 1 ≠ 0) (by norm_num : 29 + 1 ≠ 0)]
    decide +kernel

lemma goodPair3 : GoodPair 3 18869 18899 := by
  refine ⟨prime_18869, prime_18899, by norm_num, ?_, ?_⟩
  · intro r hlo hhi
    have hfin : r - 18869 - 1 < 29 := by omega
    have hb := between_18869_18899 ⟨r - 18869 - 1, hfin⟩
    change ¬ Nat.Prime (18869 + ((r - 18869 - 1) + 1)) at hb
    have heq : 18869 + ((r - 18869 - 1) + 1) = r := by omega
    rw [heq] at hb
    exact hb
  · rw [← Nat.primeFactors_gcd (by norm_num : 18869 + 1 ≠ 0) (by norm_num : 18899 + 1 ≠ 0)]
    decide +kernel

lemma next_unique {p q v : ℕ} (h : p < q) (h' : p < v) (hq : q.Prime) (hv : v.Prime)
    (sq : ∀ x, p < x → x < q → ¬ x.Prime) (sv : ∀ x, p < x → x < v → ¬ x.Prime) : q = v := by
  rcases lt_trichotomy q v with lt | eq | gt
  · exact (sv q h lt hq).elim
  · exact eq
  · exact (sq v h' gt hv).elim

lemma no_goodPair1_below {p q : ℕ} (hp : p < 3) (hpair : GoodPair 1 p q) : False := by
  have hp2 : p = 2 := by have := hpair.1.two_le; omega
  subst p
  have hq3 : q = 3 := next_unique hpair.2.2.1 (by decide) hpair.2.1 (by decide)
    hpair.2.2.2.1 (by intro x h2 h3; omega)
  subst q
  have hc := hpair.2.2.2.2
  have hzero : ((2 + 1).primeFactors ∩ (3 + 1).primeFactors).card = 0 := by decide +kernel
  omega

lemma no_goodPair2_below {p q : ℕ} (hp : p < 23) (hpair : GoodPair 2 p q) : False := by
  interval_cases p
  · exact (by decide : ¬ Nat.Prime 0) hpair.1
  · exact (by decide : ¬ Nat.Prime 1) hpair.1
  · have hq : q = 3 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((2 + 1).primeFactors ∩ (3 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · have hq : q = 5 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((3 + 1).primeFactors ∩ (5 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 4) hpair.1
  · have hq : q = 7 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((5 + 1).primeFactors ∩ (7 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 6) hpair.1
  · have hq : q = 11 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((7 + 1).primeFactors ∩ (11 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 8) hpair.1
  · exact (by decide : ¬ Nat.Prime 9) hpair.1
  · exact (by decide : ¬ Nat.Prime 10) hpair.1
  · have hq : q = 13 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((11 + 1).primeFactors ∩ (13 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 12) hpair.1
  · have hq : q = 17 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((13 + 1).primeFactors ∩ (17 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 14) hpair.1
  · exact (by decide : ¬ Nat.Prime 15) hpair.1
  · exact (by decide : ¬ Nat.Prime 16) hpair.1
  · have hq : q = 19 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((17 + 1).primeFactors ∩ (19 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 18) hpair.1
  · have hq : q = 23 := next_unique hpair.2.2.1 (by norm_num) hpair.2.1 (by decide)
      hpair.2.2.2.1 (by intro x h1 h2; interval_cases x <;> decide)
    subst q
    have hc := hpair.2.2.2.2
    have hsmall : ((19 + 1).primeFactors ∩ (23 + 1).primeFactors).card < 2 := by decide +kernel
    omega
  · exact (by decide : ¬ Nat.Prime 20) hpair.1
  · exact (by decide : ¬ Nat.Prime 21) hpair.1
  · exact (by decide : ¬ Nat.Prime 22) hpair.1

lemma no_goodPair3_of_gap {p q : ℕ} (hpair : GoodPair 3 p q)
    (hgap : ∃ r : ℕ, p < r ∧ r < p + 30 ∧ r.Prime) : False := by
  obtain ⟨r, hpr, hr30, hprime⟩ := hgap
  have hqr : q ≤ r := by
    by_contra h
    exact hpair.2.2.2.1 r hpr (by omega) hprime
  have hpq : p < q := hpair.2.2.1
  have hgap30 : q - p < 30 := by omega
  let g := Nat.gcd (p + 1) (q + 1)
  have hgpos : 0 < g := by
    simpa [g] using Nat.gcd_pos_of_pos_left (q + 1) (by omega : 0 < p + 1)
  have hgdvd : g ∣ q - p := by
    have h1 := Nat.gcd_dvd_left (p + 1) (q + 1)
    have h2 := Nat.gcd_dvd_right (p + 1) (q + 1)
    have hsub : g ∣ (q + 1) - (p + 1) := Nat.dvd_sub h2 h1
    simpa [g] using hsub
  have hgle : g ≤ q - p := Nat.le_of_dvd (by omega) hgdvd
  have hg30 : g < 30 := by omega
  have hcard := card_lt_three_of_lt_30 hg30
  have hgcard : g.primeFactors.card = 3 := by
    simpa [g, Nat.primeFactors_gcd (by omega : p + 1 ≠ 0) (by omega : q + 1 ≠ 0)] using hpair.2.2.2.2
  omega

def nextGoodBool (p d : ℕ) : Bool :=
  decide (0 < d) && M.testBit (p + d) &&
    (List.range d).all (fun e => decide (¬ (0 < e) || !(M.testBit (p + e))))

def badNextCheck : Bool :=
  badPrimes.all (fun p => (List.range 45).any (fun d => nextGoodBool p d))

def badCardCheck : Bool :=
  badPrimes.all (fun p => (List.range 45).all (fun d =>
    !(nextGoodBool p d) ||
      (decide (Nat.gcd (p + 1) (p + d + 1) ≠ 30) &&
       decide (Nat.gcd (p + 1) (p + d + 1) ≠ 42))))

set_option maxRecDepth 100000 in
lemma badNext_check : badNextCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma badCard_check : badCardCheck = true := by
  decide +kernel

lemma badPrimes_lt : ∀ p ∈ badPrimes, p ≤ 18803 := by
  decide +kernel

lemma nextGoodBool_spec {p d : ℕ} (h : nextGoodBool p d = true) :
    0 < d ∧ M.testBit (p + d) = true ∧
      ∀ e < d, 0 < e → M.testBit (p + e) = false := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  refine ⟨by simpa using h2.1, h2.2, ?_⟩
  intro e hed hepos
  have hmem : e ∈ List.range d := List.mem_range.mpr hed
  have hb := List.all_eq_true.mp h1.2 e hmem
  simpa [hepos] using hb

lemma bad_next_exists {p : ℕ} (hp : p ∈ badPrimes) :
    ∃ d : Fin 45, 0 < d.val ∧ (p + d.val).Prime ∧
      ∀ e : Fin d.val, 0 < e.val → ¬ (p + e.val).Prime := by
  have hall := List.all_eq_true.mp badNext_check p hp
  obtain ⟨d, hd, hgood⟩ := List.any_eq_true.mp hall
  have hd45 : d < 45 := List.mem_range.mp hd
  obtain ⟨hdpos, hbit, hnone⟩ := nextGoodBool_spec hgood
  have hplt := badPrimes_lt p hp
  refine ⟨⟨d, hd45⟩, hdpos, (prime_iff_M (by omega)).mpr hbit, ?_⟩
  intro e hepos
  have hed : e.val < d := by simpa using e.isLt
  have hb := hnone e.val hed hepos
  exact fun hprime => by
    have hbtrue := (prime_iff_M (by omega)).mp hprime
    rw [hb] at hbtrue
    cases hbtrue

lemma card_le_two_of_lt_45 {g : ℕ} (hg : g < 45) (h30 : g ≠ 30) (h42 : g ≠ 42) :
    g.primeFactors.card ≤ 2 := by
  have h : ∀ g : Fin 45, g.val ≠ 30 → g.val ≠ 42 → g.val.primeFactors.card ≤ 2 := by
    decide +kernel
  exact h ⟨g, hg⟩ h30 h42

lemma bad_card_bound {p : ℕ} (hp : p ∈ badPrimes) (d : Fin 45)
    (hdpos : 0 < d.val) (hprime : (p + d.val).Prime)
    (hbetween : ∀ e : Fin d.val, 0 < e.val → ¬ (p + e.val).Prime) :
    ((p + 1).primeFactors ∩ (p + d.val + 1).primeFactors).card ≤ 2 := by
  have hplt := badPrimes_lt p hp
  have hgood : nextGoodBool p d.val = true := by
    unfold nextGoodBool
    rw [decide_eq_true hdpos, (prime_iff_M (by omega)).mp hprime]
    congr 1
    apply List.all_eq_true.mpr
    intro e he
    have hed : e < d.val := List.mem_range.mp he
    by_cases hepos : 0 < e
    · have hnot := hbetween ⟨e, hed⟩ hepos
      have hb : M.testBit (p + e) = false := by
        by_contra hb
        have hbtrue : M.testBit (p + e) = true := by simpa using hb
        exact hnot ((prime_iff_M (by omega)).mpr hbtrue)
      simp [hepos, hb]
    · simp [hepos]
  have hall := List.all_eq_true.mp badCard_check p hp
  have hdmem : d.val ∈ List.range 45 := List.mem_range.mpr d.isLt
  have hb := List.all_eq_true.mp hall d.val hdmem
  have hgcd : Nat.gcd (p + 1) (p + d.val + 1) ≠ 30 ∧
      Nat.gcd (p + 1) (p + d.val + 1) ≠ 42 := by
    simpa [hgood] using hb
  have hsub : Nat.gcd (p + 1) (p + d.val + 1) ∣ (p + d.val + 1) - (p + 1) :=
    Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hdvd : Nat.gcd (p + 1) (p + d.val + 1) ∣ d.val := by simpa using hsub
  have hg45 : Nat.gcd (p + 1) (p + d.val + 1) < 45 :=
    lt_of_le_of_lt (Nat.le_of_dvd hdpos hdvd) d.isLt
  rw [← Nat.primeFactors_gcd (by omega : p + 1 ≠ 0) (by omega : p + d.val + 1 ≠ 0)]
  exact card_le_two_of_lt_45 hg45 hgcd.1 hgcd.2
lemma no_goodPair3_bad {p q : ℕ} (hp : p ∈ badPrimes) (hpair : GoodPair 3 p q) : False := by
  obtain ⟨d, hdpos, hdprime⟩ := bad_next_exists p hp
  have hpq : p < q := hpair.2.2.1
  have hqr : q ≤ p + d.val := by
    by_contra h
    exact hpair.2.2.2.1 (p + d.val) (by omega) (by omega) hdprime
  have hqle : q - p ≤ d.val := by
    simpa using Nat.sub_le_sub_right hqr p
  have hq45 : q - p < 45 := lt_of_le_of_lt hqle d.isLt
  have hcard := bad_card_bound p hp ⟨q - p, hq45⟩ (by change 0 < q - p; omega) (by simpa [Nat.add_sub_of_le (Nat.le_of_lt hpq)] using hpair.2.1) (by
    intro e hepos
    have he : e.val < q - p := by simpa using e.isLt
    exact hpair.2.2.2.1 (p + e.val) (by omega) (by omega))
  have hcard' : ((p + 1).primeFactors ∩ (q + 1).primeFactors).card ≤ 2 := by
    change ((p + 1).primeFactors ∩ (p + (q - p) + 1).primeFactors).card ≤ 2 at hcard
    rw [Nat.add_sub_of_le (Nat.le_of_lt hpq)] at hcard
    exact hcard
  have hgcard := hpair.2.2.2.2
  omega

lemma no_goodPair3_below {p q : ℕ} (hp : p < 18869) (hpair : GoodPair 3 p q) : False := by
  rcases prime_gap_or_bad hp hpair.1 with hgap | hbad
  · exact no_goodPair3_of_gap hpair hgap
  · exact no_goodPair3_bad hbad hpair

theorem solution : ∀ n : ℕ, n ≤ 3 → ∃ u v : ℕ, GoodPair n u v ∧
    v - u = primorialFirst n ∧ ∀ p q : ℕ, GoodPair n p q → u ≤ p := by
  intro n hn
  interval_cases n
  · exact ⟨2, 3, goodPair0, by rw [primorial_zero], fun p q h => h.1.two_le⟩
  · refine ⟨3, 5, goodPair1, by rw [primorial_one], ?_⟩
    intro p q hpair
    by_contra h
    exact no_goodPair1_below (by omega) hpair
  · refine ⟨23, 29, goodPair2, by rw [primorial_two], ?_⟩
    intro p q hpair
    by_contra h
    exact no_goodPair2_below (by omega) hpair
  · refine ⟨18869, 18899, goodPair3, by rw [primorial_three], ?_⟩
    intro p q hpair
    by_cases hp : p < 18869
    · exact (no_goodPair3_below hp hpair).elim
    · omega

end OMA.P_oeis_a002110_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a002110_R1_H2_R1.H1 :=
  OMA.P_oeis_a002110_R1_H2_R1_H1.solution

