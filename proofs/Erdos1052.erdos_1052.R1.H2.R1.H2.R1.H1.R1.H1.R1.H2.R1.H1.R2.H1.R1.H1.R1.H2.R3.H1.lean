import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3

/-!
The three known repeated primes consume part of the product budget. The remaining
budget forces a larger lower bound for every other repeated prime. A prime dividing
a unitary component must be repeated when its successor would reuse an exhausted
small factor or introduce an excluded small prime.

The component-divisor and modular exponentiation lemmas are from the ancestor
reduction by @survexman. The three anchors are from @survexman and @EmmettOsborne.
-/

namespace OMA.Fermat256

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2

def anchors : Finset ℕ := {65537, 414721, 44479210368001}
def mass (p : ℕ) : ℚ := 1 + 5 / (p : ℚ)
def small : Finset ℕ := {2,3,5,7,19,31,223,607,3967}

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n
  known : anchors ⊆ S
  floor : ∀ p ∈ S, 25000 ≤ p
  massCap : ∏ p ∈ S, mass p ≤ 5001 / 5000
  low : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 → q ∈ small
  donors : ∀ p ∈ ({5,19,223,607,3967} : Finset ℕ), p ∣ n
  two : 2 ∣ n

private lemma mass_subset {n : ℕ} {S T : Finset ℕ} (D : Data n S) (h : T ⊆ S) :
    ∏ p ∈ T, mass p ≤ 5001 / 5000 :=
  (prod_le_prod_of_subset_of_one_le h (fun p _ => by unfold mass; positivity)
    (fun p _ _ => by unfold mass; exact le_add_of_nonneg_right (by positivity))).trans D.massCap

theorem floor_all {n : ℕ} {S : Finset ℕ} (D : Data n S) {p : ℕ} (hp : p ∈ S) :
    44787 ≤ p := by
  by_contra! bad
  have off : p ∉ anchors := by
    simp only [anchors, mem_insert, mem_singleton]
    omega
  have h := mass_subset D (insert_subset hp D.known)
  rw [prod_insert off] at h
  have value : ∏ q ∈ anchors, mass q = (1+5/65537)*(1+5/414721)*(1+5/44479210368001) := by decide +kernel
  rw [value] at h
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by have := D.floor _ hp; omega)
  have ub : (p:ℚ) ≤ 44786 := by exact_mod_cast (show p ≤ 44786 by omega)
  unfold mass at h
  field_simp at h
  linarith

private theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (off : p ∉ S) : n.factorization p = 1 := by
  have h := hp.factorization_pos_of_dvd D.perfect.2.ne' hd
  have hh : ¬2 ≤ n.factorization p := fun v => off ((D.kernel p).mpr
    ⟨hp,h2,(hp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr v⟩)
  omega

private theorem unique_source {n c p r : ℕ} {S : Finset ℕ} (D : Data n S)
    (hc : c.Prime) (c2 : c ≠ 2) (clo : c < 25000)
    (pMem : p ∈ n.primeFactors) (rMem : r ∈ n.primeFactors) (ne : p ≠ r)
    (cp : c ∣ 1 + p ^ n.factorization p) (cr : c ∣ 1 + r ^ n.factorization r) : False := by
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨pMem,rMem⟩
  have eqn := prod_dvd_prod_of_subset _ _ (fun q => 1 + q ^ n.factorization q) sub
  rw [prod_pair ne, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul D.perfect] at eqn
  have dv : c^2 ∣ 2*n := by rw [pow_two]; exact (mul_dvd_mul cp cr).trans eqn
  have cop := (Nat.coprime_primes hc Nat.prime_two).mpr c2
  exact (Nat.not_le_of_gt clo) (D.floor c ((D.kernel c).mpr
    ⟨hc,c2,(cop.pow_left 2).dvd_of_dvd_mul_left dv⟩))

/-- A blocked charge is either missing or already supplied by a fixed simple prime. -/
def Blocked (q c : ℕ) : Prop :=
  c.Prime ∧ c ≠ 2 ∧ c < 5057 ∧ c ∣ q+1 ∧
    (c ∉ small ∨ ∃ r ∈ ({5,19,223,607,3967}:Finset ℕ), r.Prime ∧ r ≠ q ∧ c ∣ r+1)

instance (q c : ℕ) : Decidable (Blocked q c) := by unfold Blocked; infer_instance

theorem repeated {n q c : ℕ} {S : Finset ℕ} (D : Data n S) (hq : q.Prime)
    (h2 : q ≠ 2) (hqn : q ∣ n) (block : Blocked q c) : q ∈ S := by
  by_contra off
  obtain ⟨hc,c2,clo,cd,charge⟩ := block
  have eq := simple D hq h2 hqn off
  have cdiv : c ∣ q^n.factorization q+1 := by simpa [eq] using cd
  rcases charge with miss | ⟨r,hm,rp,rne,rd⟩
  · exact miss (D.low c hc (component_dvd D.perfect hq hqn hc c2 cdiv) clo)
  · have data : ∀ r ∈ ({5,19,223,607,3967}:Finset ℕ), r ≠ 2 ∧ r < 25000 := by decide
    obtain ⟨r2,rlo⟩ := data r hm
    have roff : r ∉ S := fun h => (Nat.not_le_of_gt rlo) (D.floor _ h)
    have re := simple D rp r2 (D.donors r hm) roff
    exact unique_source D hc c2 (by omega)
      (Nat.mem_primeFactors.mpr ⟨hq,hqn,D.perfect.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨rp,D.donors r hm,D.perfect.2.ne'⟩) rne.symm
      (by simpa only [Nat.add_comm 1] using cdiv) (by simpa [re,Nat.add_comm] using rd)

private def support (L : List (ℕ × ℕ)) : Finset ℕ := (L.map Prod.fst).toFinset

private def bits (d : ℕ) : List Bool := (List.range 21).reverse.map d.testBit

private def verifies (p b d : ℕ) : Prop :=
  1 < p ∧ (bits d).foldl (fun v f => if f then 2*v+1 else 2*v) 0 = d ∧
    (bits d).foldl (fun v f => if f then (v*v%p)*(b%p)%p else v*v%p) 1 = p-1

private instance (p b d : ℕ) : Decidable (verifies p b d) := by unfold verifies; infer_instance

private theorem verified {p b d : ℕ} (v : verifies p b d) : p ∣ b^d+1 :=
  dvd_pow_add_one_bits v.1 (bits d) v.2.1 v.2.2

private def checkedPrimes : Finset ℕ := {5441, 5953, 6529, 6977, 7873, 11777, 12161, 13537, 14657, 15937, 17921, 18433, 25601, 26113, 28097, 29633, 32257, 36161, 36929, 37889, 39937, 40961, 42689, 44417, 47681, 48449, 163841, 292141, 505409, 581377, 584281, 619009, 619841, 677057, 691841, 1130497}

private theorem isPrime {q : ℕ} (hq : q ∈ checkedPrimes) : q.Prime := by
  simp only [checkedPrimes, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def cert (b d : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ w ∈ L, w.1 ∈ checkedPrimes ∧ w.1 ≠ 2 ∧ Blocked w.1 w.2 ∧ verifies w.1 b d) ∧
  5001 / 5000 < ∏ q ∈ anchors ∪ support L, mass q

private instance (b d : ℕ) (L : List (ℕ × ℕ)) : Decidable (cert b d L) := by
  unfold cert
  infer_instance

private theorem impossible_phase {n b d : ℕ} {S : Finset ℕ} {L : List (ℕ × ℕ)}
    (D : Data n S) (bp : b.Prime) (bn : b ∣ n) (valid : cert b d L) :
    n.factorization b % (2 * d) ≠ d := by
  intro e
  have sub : anchors ∪ support L ⊆ S := by
    apply union_subset D.known
    intro q qm
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp qm)
    obtain ⟨qp,q2,ch,div⟩ := valid.1 w mem
    exact repeated D (isPrime qp) q2 (component_dvd D.perfect bp bn (isPrime qp) q2 (lift_odd_dvd e (verified div))) ch
  exact (not_lt_of_ge (mass_subset D sub)) valid.2

private abbrev Packet := ℕ × List (ℕ × ℕ)

private def binary : List Packet := [
  (17,[(5441,3)]), (19,[(12161,3)]), (31,[(5953,13)]), (41,[(7873,31)]),
  (83,[(15937,13)]), (109,[(6977,3)]), (113,[(36161,3)]), (229,[(14657,3)]),
  (347,[(44417,3)]), (439,[(28097,3)]), (463,[(29633,3)]), (577,[(36929,3)]),
  (667,[(42689,3)]), (757,[(48449,3),(581377,7)]),
  (1937,[(47681,3),(619841,3)]), (7003,[(47681,3),(691841,3)]),
  (7897,[(47681,3),(505409,3)]), (10579,[(47681,3),(677057,3)])]

private def middle : List Packet := [
  (1280,[(17921,3)]), (2048,[(40961,3)]), (3072,[(18433,13)]),
  (4352,[(26113,11)]), (5376,[(32257,127)]), (5888,[(11777,3)]),
  (9472,[(37889,3)]), (12800,[(25601,3)]), (19968,[(39937,19)])]

private def large : List Packet := [(2,[(13537,7)]),(64,[(6529,5)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem binary_checked : ∀ w ∈ binary, w.1 % 2 = 1 ∧ cert 2 (80*w.1) w.2 := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem middle_checked : ∀ w ∈ middle, cert 414721 w.1 w.2 := by decide +kernel

set_option maxRecDepth 50000 in
private theorem large_checked : ∀ w ∈ large, cert 44479210368001 w.1 w.2 := by decide +kernel

def exclusions : Finset ℕ := {17,19,31,41,83,109,113,229,347,439,463,577,667,757,1937,7003,7897,10579}
def phases : Finset ℕ := {1280,2048,3072,4352,5376,5888,9472,12800,19968}

theorem binary_exclusions {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (h32 : padicValNat 2 n % 32 = 16) (h5 : 5 ∣ padicValNat 2 n) :
    ∀ d ∈ exclusions, ¬d ∣ padicValNat 2 n := by
  intro d hd dvd
  have cover : exclusions = (binary.map Prod.fst).toFinset := by decide
  obtain ⟨w,wm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (cover ▸ hd))
  obtain ⟨odd,valid⟩ := binary_checked w wm
  have prime5 : Nat.Prime 5 := by norm_num
  have cop : Nat.Coprime 5 w.1 := by
    apply prime5.coprime_iff_not_dvd.mpr
    exact (by decide +kernel : ∀ u ∈ binary, ¬5 ∣ u.1) w wm
  have hd5 := cop.mul_dvd_of_dvd_of_dvd h5 dvd
  have lift := mod_mul_two_pow (k := 16) ⟨4,by decide⟩ h32
    (d := 5*w.1) (by rw [Nat.mul_mod]; omega) hd5
  have lift' : n.factorization 2 % (2*(80*w.1)) = 80*w.1 := by
    rw [Nat.factorization_def n Nat.prime_two]
    rwa [show 16 * (5 * w.1) = 80 * w.1 by ring] at lift
  exact impossible_phase D Nat.prime_two D.two valid lift'

set_option maxRecDepth 10000 in
theorem repeated_exclusions {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (even : Even (n.factorization 44479210368001)) :
    (∀ d ∈ phases, n.factorization 414721 % (2*d) ≠ d) ∧
      4 ∣ n.factorization 44479210368001 ∧
      n.factorization 44479210368001 % 128 ≠ 64 := by
  have anchor {p} (hp : p ∈ anchors) : p.Prime ∧ p ∣ n := by
    obtain ⟨pr,_,sq⟩ := (D.kernel p).mp (D.known hp)
    exact ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans sq⟩
  obtain ⟨mp,md⟩ := anchor (by decide : 414721 ∈ anchors)
  obtain ⟨lp,ld⟩ := anchor (by decide : 44479210368001 ∈ anchors)
  refine ⟨?_,?_,?_⟩
  · intro d hd
    have cover : phases = (middle.map Prod.fst).toFinset := by decide
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (cover ▸ hd))
    exact impossible_phase D mp md (middle_checked w wm)
  · have h := impossible_phase D lp ld (large_checked (2,[(13537,7)]) (by decide))
    change n.factorization 44479210368001 % 4 ≠ 2 at h
    obtain ⟨k,hk⟩ := even
    omega
  · have v := impossible_phase D lp ld (large_checked (64,[(6529,5)]) (by decide))
    change n.factorization 44479210368001 % 128 ≠ 64 at v
    exact v

private theorem phase_dvd {n b q d : ℕ} {S : Finset ℕ} (D : Data n S) (bp : b.Prime)
    (bn : b ∣ n) (qp : q ∈ checkedPrimes) (q2 : q ≠ 2) (v : verifies q b d)
    (e : n.factorization b % (2*d) = d) : q ∣ n :=
  component_dvd D.perfect bp bn (isPrime qp) q2 (lift_odd_dvd e (verified v))

private theorem anchor_factor {n p : ℕ} {S : Finset ℕ} (D : Data n S) (mem : p ∈ anchors) :
    p.Prime ∧ p ∣ n := by
  obtain ⟨pr,_,sq⟩ := (D.kernel p).mp (D.known mem)
  exact ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans sq⟩

theorem seed149 {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (h32 : padicValNat 2 n % 32 = 16) (h5 : 5 ∣ padicValNat 2 n)
    (h149 : 149 ∣ padicValNat 2 n) : 47681 ∈ S := by
  have e : n.factorization 2 % (2*11920) = 11920 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have q : 47681 ∣ n := phase_dvd D Nat.prime_two D.two (by decide) (by decide)
    (by decide +kernel : verifies 47681 2 11920) e
  exact repeated D (isPrime (by decide)) (by decide) q (by decide +kernel : Blocked 47681 3)

def extended : Finset ℕ := insert 47681 anchors

theorem floor149 {n : ℕ} {S : Finset ℕ} (D : Data n S) (m : 47681 ∈ S) {p}
    (hp : p ∈ S) (off : p ∉ extended) : 737915 ≤ p := by
  have h := mass_subset D (insert_subset hp (show extended ⊆ S from insert_subset m D.known))
  rw [prod_insert off] at h
  have value : ∏ q ∈ extended, mass q =
      (1+5/47681)*(1+5/65537)*(1+5/414721)*(1+5/44479210368001) := by decide +kernel
  rw [value] at h
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by have := D.floor _ hp; omega)
  by_contra! bad
  have ub : (p:ℚ) ≤ 737914 := by exact_mod_cast (show p ≤ 737914 by omega)
  unfold mass at h
  field_simp at h
  linarith

theorem no_phase149 {n : ℕ} {S : Finset ℕ} (D : Data n S) (m : 47681 ∈ S)
    (b4 : 4 ∣ n.factorization 44479210368001)
    (b16 : n.factorization 44479210368001 % 16 ≠ 8)
    (b32 : n.factorization 44479210368001 % 32 ≠ 16)
    (b128 : n.factorization 44479210368001 % 128 ≠ 64)
    (b256 : n.factorization 44479210368001 % 256 ≠ 128) :
    256 ∣ n.factorization 44479210368001 ∧ n.factorization 414721 % 8192 ≠ 4096 := by
  obtain ⟨lp,ld⟩ := anchor_factor D (by decide : 44479210368001 ∈ anchors)
  obtain ⟨mp,md⟩ := anchor_factor D (by decide : 414721 ∈ anchors)
  have gap {p} (off : p ∉ extended) (low : p < 737915) : p ∉ S :=
    fun h => (Nat.not_le_of_gt low) (floor149 D m h off)
  have b8 : n.factorization 44479210368001 % 8 ≠ 4 := by
    intro e
    have q : 584281 ∣ n := phase_dvd D lp ld (by decide) (by decide)
      (by decide +kernel : verifies 584281 44479210368001 4) e
    have qp : Nat.Prime 584281 := isPrime (by decide)
    have eq := simple D qp (by decide) q (gap (by decide) (by decide))
    have r : 292141 ∣ n := component_dvd D.perfect qp q (isPrime (by decide)) (by decide)
      (by rw [eq]; decide)
    exact gap (by decide : 292141 ∉ extended) (by decide)
      (repeated D (isPrime (by decide)) (by decide) r (by decide +kernel : Blocked 292141 43))
  have b64 : n.factorization 44479210368001 % 64 ≠ 32 := by
    intro e
    have q : 619009 ∣ n := phase_dvd D lp ld (by decide) (by decide)
      (by decide +kernel : verifies 619009 44479210368001 32) e
    exact gap (by decide : 619009 ∉ extended) (by decide)
      (repeated D (isPrime (by decide)) (by decide) q (by decide +kernel : Blocked 619009 5))
  refine ⟨by omega,?_⟩
  intro e
  have q : 163841 ∣ n := phase_dvd D mp md (by decide) (by decide)
    (by decide +kernel : verifies 163841 414721 4096) e
  exact gap (by decide : 163841 ∉ extended) (by decide)
    (repeated D (isPrime (by decide)) (by decide) q (by decide +kernel : Blocked 163841 3))


end OMA.Fermat256

open OMA.Fermat256

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R3.H1 := by
  intro n S
  dsimp only
  intro hn hS inc cap allowed fixed eighty m32 five b16 b32 b256 floor evenBig
  have D : Data n S := {
    perfect := hn
    kernel := hS
    known := inc
    floor := floor
    massCap := cap
    low := allowed
    donors := fun p mem => fixed p
      ((by decide : ({5,19,223,607,3967}:Finset ℕ) ⊆ {3,5,7,19,31,223,607,3967,8191}) mem)
    two := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 80) eighty) }
  obtain ⟨middle,b4,b128⟩ := repeated_exclusions D evenBig
  refine ⟨fun _ h => floor_all D h, binary_exclusions D m32 five, middle, b4, b128, ?_⟩
  intro h149
  have m := seed149 D m32 five h149
  obtain ⟨hi,off⟩ := no_phase149 D m b4 b16 b32 b128 b256
  exact ⟨m,fun _ h ex => floor149 D m h ex,hi,off⟩

