import OMAReductions.R_oeis_a057368_R1_H1_R1

namespace OMA.A057368Certificate

/-! Each row supplies a positive witness for one even input. In the larger
range, a gcd with the product of all small primes tests primality. -/

def sieveProduct : ℕ := 96536305149585156542268896370899810184649865460156396518497622819789146084172785403820319604089021110502166649393365369489152241153462634496274345729832246811492628500742108883894941951840886508734529072391047490388978967818388845844649448116875361630733090993630137917799999255006420073113325146132836167066607167676154592322230485609459416513168834800293238203408800457347039613954152342033189331681050983915053636928770781471177523782449850634023566747294527448407536947788847146153254865081827935508604477692704660265574447937985216450647259088645841081113662846409547822834299408954642884636806323115495464756759243882689437495225487806889785153574502755089543787968581322230122442712141716053522032167231504767669310259367410462434974700603681925717642404482610867131714944074942830519682587813320147927238837061788698133643170139186209363450672840091753627707105745337341774587079860891220103943343825626773895475197658624876677730925051469140356964356316407750983984425459150699229094540922236744953027941674290952450913001251264660291234677858299527398254848457930112422678320804010002066466388313759849705387093889749765092382296179067652294224102399451871288109825249187738733065685037246566457292441346332832930594107591488133993213197938567446376954550923970475370

set_option maxRecDepth 16384 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 3001 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 100000 in
lemma small_divisors : ((List.range 3001).all fun i => sieveProduct ^ 12 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 3001) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 3001 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 12)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else Nat.gcd n 12696403353658275925965100847566516959580321051449436762275840000000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 3001) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 55 = 12696403353658275925965100847566516959580321051449436762275840000000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 55) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 3001 then smallTest n else
    Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 9000050) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 3001 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr fun hd =>
      hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))

private def row (i b : ℕ) : Prop :=
  let n := 2 * (i + 1)
  1 ≤ b ∧ b ≤ n ∧ n ^ 2 + b ^ 2 < 9000050 ∧ test (n ^ 2 + b ^ 2) = true

private instance (i b : ℕ) : Decidable (row i b) := by
  unfold row
  infer_instance

private def verified (lo : ℕ) (witnesses : List ℕ) : Prop :=
  (witnesses.zipIdx lo).all (fun rowData => decide (row rowData.2 rowData.1)) = true

private instance (lo : ℕ) (witnesses : List ℕ) : Decidable (verified lo witnesses) := by
  unfold verified
  infer_instance

private theorem of_verified {lo i : ℕ} {witnesses : List ℕ}
    (h : verified lo witnesses) (hl : lo ≤ i) (hu : i < lo + witnesses.length) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2 * (i + 1) ∧ ((2 * (i + 1)) ^ 2 + b ^ 2).Prime := by
  have hi : i - lo < witnesses.length := by omega
  have hz : i - lo < (witnesses.zipIdx lo).length := by simpa only [List.length_zipIdx] using hi
  have hm := List.getElem_mem (l := witnesses.zipIdx lo) (n := i - lo) (h := hz)
  rw [List.getElem_zipIdx, show lo + (i - lo) = i by omega] at hm
  have hr : row i witnesses[i - lo] := decide_eq_true_eq.mp (List.all_eq_true.mp h _ hm)
  exact ⟨_, hr.1, hr.2.1, (test_spec _ hr.2.2.1).mp hr.2.2.2⟩

private def data0 : List ℕ := [1, 1, 1, 3, 1, 7, 1, 1, 5, 1, 5, 1, 1, 5, 11, 3, 5, 1, 3, 1, 5, 9, 5, 13, 7, 3, 1, 1, 3, 13, 3, 9, 1, 5, 3, 5, 1, 5, 7, 7, 3, 1, 9, 3, 1, 7, 1, 5, 3, 3, 5, 11, 5, 5, 1, 3, 35, 1, 3, 1, 13, 1, 1, 7, 1, 5, 1, 5, 5, 3, 3, 11, 1, 5, 1, 23, 5, 1, 5, 1, 7, 5, 5, 13, 1, 7, 19, 1, 17, 1, 5, 1, 25, 3, 3, 7, 9, 25, 5, 3]
set_option maxRecDepth 15000 in
private theorem part0 : verified 0 data0 := by
  decide +kernel

private def data100 : List ℕ := [3, 1, 1, 7, 1, 3, 5, 5, 3, 3, 7, 1, 9, 5, 1, 5, 11, 1, 13, 1, 3, 5, 11, 7, 1, 17, 19, 1, 13, 1, 5, 1, 11, 5, 1, 15, 19, 19, 15, 1, 5, 1, 15, 17, 9, 7, 5, 5, 3, 1, 5, 15, 1, 3, 7, 5, 1, 5, 5, 3, 25, 11, 1, 5, 7, 3, 5, 5, 5, 1, 5, 5, 9, 23, 1, 7, 25, 5, 3, 13, 13, 15, 5, 3, 7, 7, 5, 11, 13, 3, 3, 1, 1, 15, 17, 5, 9, 1, 5, 1]
set_option maxRecDepth 15000 in
private theorem part100 : verified 100 data100 := by
  decide +kernel

private def data200 : List ℕ := [13, 11, 1, 47, 3, 3, 11, 5, 5, 1, 3, 5, 5, 17, 1, 5, 9, 1, 13, 1, 5, 1, 5, 3, 7, 5, 9, 11, 5, 9, 13, 1, 1, 17, 1, 3, 1, 5, 5, 7, 3, 5, 31, 13, 1, 25, 11, 1, 17, 7, 3, 5, 9, 7, 13, 3, 5, 5, 13, 17, 7, 11, 15, 5, 3, 13, 19, 1, 3, 7, 3, 1, 11, 17, 9, 5, 5, 1, 13, 11, 7, 19, 11, 3, 1, 3, 9, 1, 3, 11, 7, 1, 11, 5, 7, 45, 1, 9, 3, 7]
set_option maxRecDepth 15000 in
private theorem part200 : verified 200 data200 := by
  decide +kernel

private def data300 : List ℕ := [5, 11, 5, 3, 7, 13, 5, 15, 5, 9, 15, 5, 15, 3, 23, 3, 1, 1, 23, 3, 5, 1, 1, 5, 7, 13, 1, 19, 5, 7, 3, 15, 19, 7, 19, 5, 1, 5, 37, 1, 3, 5, 1, 3, 1, 7, 15, 1, 3, 1, 7, 1, 5, 25, 7, 7, 1, 1, 13, 11, 5, 5, 25, 15, 7, 5, 11, 5, 13, 1, 13, 5, 15, 3, 1, 7, 5, 11, 13, 1, 7, 1, 9, 7, 19, 5, 25, 5, 5, 1, 5, 1, 11, 13, 7, 13, 19, 25, 5, 3]
set_option maxRecDepth 15000 in
private theorem part300 : verified 300 data300 := by
  decide +kernel

private def data400 : List ℕ := [3, 11, 5, 7, 11, 3, 19, 1, 3, 11, 17, 21, 1, 5, 11, 5, 5, 9, 5, 13, 5, 9, 41, 7, 3, 5, 25, 5, 37, 1, 5, 1, 9, 27, 23, 7, 5, 41, 5, 23, 17, 5, 15, 5, 1, 7, 29, 15, 7, 7, 3, 11, 1, 5, 1, 5, 5, 21, 23, 1, 3, 29, 25, 13, 1, 13, 5, 1, 15, 11, 13, 5, 1, 7, 1, 3, 5, 15, 3, 1, 5, 11, 1, 3, 7, 7, 11, 9, 25, 11, 3, 11, 1, 7, 7, 17, 5, 29, 13, 9]
set_option maxRecDepth 15000 in
private theorem part400 : verified 400 data400 := by
  decide +kernel

private def data500 : List ℕ := [7, 1, 15, 5, 1, 13, 5, 11, 5, 7, 5, 5, 11, 3, 7, 7, 19, 1, 5, 9, 7, 5, 11, 3, 13, 17, 1, 19, 5, 1, 23, 9, 1, 17, 1, 3, 11, 21, 3, 1, 23, 19, 5, 3, 7, 17, 1, 1, 5, 7, 3, 19, 1, 7, 11, 3, 9, 19, 15, 17, 13, 1, 9, 5, 7, 3, 5, 19, 5, 1, 15, 1, 1, 5, 1, 37, 19, 1, 23, 7, 15, 31, 5, 27, 11, 17, 1, 1, 7, 7, 35, 1, 9, 5, 3, 17, 5, 5, 5, 31]
set_option maxRecDepth 15000 in
private theorem part500 : verified 500 data500 := by
  decide +kernel

private def data600 : List ℕ := [13, 15, 5, 23, 1, 5, 15, 11, 5, 9, 3, 25, 21, 3, 11, 5, 9, 25, 7, 9, 5, 1, 1, 25, 27, 3, 25, 5, 3, 19, 3, 5, 29, 3, 13, 7, 1, 1, 17, 13, 13, 55, 11, 15, 1, 5, 1, 5, 5, 3, 17, 5, 1, 17, 3, 13, 1, 1, 17, 1, 43, 1, 5, 17, 13, 47, 11, 9, 7, 1, 3, 5, 11, 13, 1, 5, 1, 5, 5, 3, 7, 15, 1, 5, 7, 5, 1, 1, 3, 11, 5, 5, 5, 5, 3, 7, 1, 11, 13, 3]
set_option maxRecDepth 15000 in
private theorem part600 : verified 600 data600 := by
  decide +kernel

private def data700 : List ℕ := [5, 5, 1, 13, 1, 15, 45, 1, 3, 1, 13, 5, 29, 13, 1, 15, 1, 11, 3, 1, 13, 9, 31, 3, 7, 13, 5, 1, 7, 1, 7, 11, 5, 37, 17, 7, 5, 19, 5, 9, 17, 11, 9, 5, 17, 5, 1, 19, 13, 37, 3, 1, 19, 5, 11, 5, 5, 11, 5, 7, 3, 1, 19, 3, 13, 5, 19, 25, 5, 3, 5, 9, 1, 7, 1, 5, 25, 1, 5, 7, 7, 1, 1, 3, 1, 7, 15, 1, 23, 1, 3, 19, 1, 5, 11, 15, 11, 31, 15, 7]
set_option maxRecDepth 15000 in
private theorem part700 : verified 700 data700 := by
  decide +kernel

private def data800 : List ℕ := [25, 11, 31, 13, 11, 3, 1, 1, 13, 29, 13, 11, 35, 5, 3, 23, 15, 9, 25, 1, 5, 1, 9, 3, 17, 3, 1, 5, 3, 1, 17, 1, 9, 37, 13, 3, 1, 1, 7, 13, 3, 1, 1, 17, 7, 35, 31, 11, 5, 1, 3, 11, 5, 5, 13, 5, 15, 1, 7, 9, 25, 9, 25, 23, 3, 3, 5, 1, 3, 13, 3, 21, 35, 3, 3, 5, 15, 1, 7, 7, 5, 5, 1, 3, 31, 3, 1, 5, 3, 7, 23, 1, 5, 37, 1, 5, 1, 11, 3, 13]
set_option maxRecDepth 15000 in
private theorem part800 : verified 800 data800 := by
  decide +kernel

private def data900 : List ℕ := [7, 5, 29, 17, 3, 7, 15, 1, 5, 17, 7, 1, 5, 5, 13, 7, 11, 19, 3, 3, 37, 5, 15, 17, 1, 23, 29, 9, 13, 1, 3, 15, 11, 13, 1, 17, 19, 1, 5, 7, 13, 1, 11, 3, 17, 25, 1, 25, 17, 9, 5, 19, 11, 13, 1, 3, 5, 15, 13, 1, 5, 35, 5, 5, 13, 5, 9, 51, 23, 1, 15, 5, 29, 5, 11, 7, 11, 19, 15, 9, 37, 1, 1, 13, 1, 15, 1, 9, 5, 1, 7, 15, 19, 27, 1, 7, 5, 21, 5, 9]
set_option maxRecDepth 15000 in
private theorem part900 : verified 900 data900 := by
  decide +kernel

private def data1000 : List ℕ := [3, 5, 1, 7, 17, 17, 51, 25, 17, 3, 7, 9, 1, 17, 9, 3, 1, 21, 3, 11, 17, 29, 71, 5, 1, 35, 1, 1, 67, 7, 5, 1, 9, 35, 31, 13, 1, 11, 5, 1, 5, 1, 1, 17, 17, 7, 1, 1, 7, 11, 37, 15, 1, 5, 27, 7, 19, 1, 13, 1, 3, 19, 1, 15, 13, 3, 5, 1, 3, 3, 23, 29, 9, 23, 3, 37, 1, 9, 3, 11, 3, 11, 29, 5, 11, 13, 1, 15, 5, 3, 15, 5, 21, 13, 7, 5, 9, 19, 13, 7]
set_option maxRecDepth 15000 in
private theorem part1000 : verified 1000 data1000 := by
  decide +kernel

private def data1100 : List ℕ := [43, 21, 9, 5, 1, 13, 31, 5, 7, 19, 15, 1, 5, 5, 3, 13, 5, 25, 25, 11, 5, 19, 5, 7, 11, 13, 5, 5, 3, 1, 5, 15, 1, 5, 3, 3, 11, 11, 3, 7, 5, 5, 1, 17, 47, 13, 1, 19, 7, 7, 3, 1, 11, 5, 1, 7, 1, 11, 3, 1, 7, 29, 1, 43, 1, 3, 5, 1, 17, 11, 15, 5, 5, 5, 19, 23, 1, 25, 7, 1, 3, 5, 11, 13, 17, 3, 9, 71, 7, 1, 7, 5, 5, 5, 7, 5, 25, 9, 23, 11]
set_option maxRecDepth 15000 in
private theorem part1100 : verified 1100 data1100 := by
  decide +kernel

private def data1200 : List ℕ := [7, 1, 1, 5, 11, 13, 29, 5, 7, 1, 5, 19, 5, 7, 1, 45, 9, 5, 3, 11, 17, 5, 11, 23, 3, 3, 1, 1, 13, 1, 15, 1, 5, 17, 1, 17, 29, 11, 13, 3, 3, 29, 19, 3, 7, 15, 5, 1, 7, 3, 25, 5, 19, 7, 3, 3, 11, 1, 35, 19, 5, 31, 55, 13, 9, 5, 1, 1, 17, 3, 3, 25, 9, 5, 1, 3, 11, 29, 3, 13, 55, 9, 19, 23, 1, 7, 5, 1, 15, 7, 5, 29, 19, 17, 9, 5, 1, 9, 25, 1]
set_option maxRecDepth 15000 in
private theorem part1200 : verified 1200 data1200 := by
  decide +kernel

private def data1300 : List ℕ := [5, 1, 21, 7, 23, 13, 11, 55, 5, 7, 5, 1, 5, 35, 11, 25, 29, 5, 7, 49, 3, 5, 1, 3, 7, 23, 1, 5, 77, 43, 7, 1, 1, 17, 7, 13, 9, 1, 43, 37, 5, 1, 11, 13, 13, 13, 25, 5, 5, 1, 33, 11, 1, 15, 7, 17, 35, 29, 7, 13, 3, 19, 9, 13, 1, 7, 11, 1, 3, 7, 17, 9, 1, 5, 19, 13, 1, 5, 13, 1, 23, 5, 1, 3, 1, 5, 9, 1, 25, 1, 25, 25, 11, 3, 11, 3, 1, 29, 7, 9]
set_option maxRecDepth 15000 in
private theorem part1300 : verified 1300 data1300 := by
  decide +kernel

private def data1400 : List ℕ := [7, 1, 5, 7, 9, 3, 11, 9, 7, 17, 3, 1, 19, 33, 27, 5, 1, 1, 17, 7, 3, 35, 9, 13, 1, 3, 11, 11, 13, 19, 5, 1, 15, 13, 9, 25, 25, 1, 13, 13, 23, 1, 29, 7, 1, 5, 5, 1, 37, 1, 7, 31, 11, 3, 7, 5, 15, 1, 5, 3, 23, 1, 1, 5, 3, 5, 1, 5, 7, 11, 17, 1, 5, 3, 33, 13, 5, 15, 5, 1, 5, 1, 21, 5, 41, 3, 1, 41, 7, 13, 13, 11, 1, 5, 3, 5, 29, 11, 3, 7]
set_option maxRecDepth 15000 in
private theorem part1400 : verified 1400 data1400 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem bounded : OMA.R_oeis_a057368_R1_H1_R1.H1 := by
  intro n he hn hmax
  obtain ⟨k, hk⟩ := he
  let i := k - 1
  have hn' : n = 2 * (i + 1) := by dsimp [i]; omega
  have hi : i < 1500 := by omega
  rw [hn']
  obtain h0 | h100 | h200 | h300 | h400 | h500 | h600 | h700 | h800 | h900 | h1000 | h1100 | h1200 | h1300 | h1400 :
    (0 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 300) ∨ (300 ≤ i ∧ i < 400) ∨ (400 ≤ i ∧ i < 500) ∨ (500 ≤ i ∧ i < 600) ∨ (600 ≤ i ∧ i < 700) ∨ (700 ≤ i ∧ i < 800) ∨ (800 ≤ i ∧ i < 900) ∨ (900 ≤ i ∧ i < 1000) ∨ (1000 ≤ i ∧ i < 1100) ∨ (1100 ≤ i ∧ i < 1200) ∨ (1200 ≤ i ∧ i < 1300) ∨ (1300 ≤ i ∧ i < 1400) ∨ (1400 ≤ i ∧ i < 1500) := by omega
  · exact of_verified part0 h0.1 h0.2
  · exact of_verified part100 h100.1 h100.2
  · exact of_verified part200 h200.1 h200.2
  · exact of_verified part300 h300.1 h300.2
  · exact of_verified part400 h400.1 h400.2
  · exact of_verified part500 h500.1 h500.2
  · exact of_verified part600 h600.1 h600.2
  · exact of_verified part700 h700.1 h700.2
  · exact of_verified part800 h800.1 h800.2
  · exact of_verified part900 h900.1 h900.2
  · exact of_verified part1000 h1000.1 h1000.2
  · exact of_verified part1100 h1100.1 h1100.2
  · exact of_verified part1200 h1200.1 h1200.2
  · exact of_verified part1300 h1300.1 h1300.2
  · exact of_verified part1400 h1400.1 h1400.2

end OMA.A057368Certificate

theorem OMA.solution : OMA.R_oeis_a057368_R1_H1_R1.H1 := OMA.A057368Certificate.bounded
