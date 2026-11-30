import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4

/-! Isolate the three seed factors in the product and cancel their contribution.
The shifted factor of 17 supplies a square of 3, which cannot be supplied by the
squarefree support alone. -/

open scoped BigOperators

private lemma seedSeventeen {a : ℕ} (ha : a % 8 = 4) : 17 ∣ 2 ^ a + 1 := by
  have odd : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  have hd := odd.nat_add_dvd_pow_add_pow (2 ^ 4) 1
  have he : 4 * (a / 4) = a := by omega
  rw [← pow_mul, he, one_pow] at hd
  simpa using hd

private lemma halfShift {p : ℕ} (h : p % 8 = 1) :
    ordCompl[2] (1 + p) = (1 + p) / 2 := by
  let m := (1 + p) / 2
  have hm : ¬ 2 ∣ m := by dsimp [m]; omega
  have hx : 1 + p = 2 ^ 1 * m := by dsimp [m]; omega
  conv_lhs => rw [hx, Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two hm]

private lemma separateThree (S : Finset ℕ) (f : ℕ → ℕ) {p r : ℕ}
    (hp : p ∈ S) (hr : r ∈ S) (h17 : 17 ∈ S) (hp17 : 17 < p) (hr17 : 17 < r)
    (hne : p ≠ r) :
    ∏ q ∈ S, f q = f 17 * f p * f r * ∏ q ∈ ((S.erase 17).erase p).erase r, f q := by
  have hp' : p ∈ S.erase 17 := Finset.mem_erase.mpr ⟨by omega, hp⟩
  have hr' : r ∈ (S.erase 17).erase p :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨by omega, hr⟩⟩
  rw [← Finset.prod_erase_mul S f h17, ← Finset.prod_erase_mul (S.erase 17) f hp',
    ← Finset.prod_erase_mul ((S.erase 17).erase p) f hr']
  ac_rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H1_R4.H1 := by
  intro c a hc hpower ha S hS hbudget h17
  have hthree : Nat.Prime 3 := by decide
  have shift : ordCompl[2] (1 + (17 : ℕ)) = 9 := by decide +kernel
  have h9 : 9 ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [← shift]
    exact Finset.dvd_prod_of_mem (fun q => ordCompl[2] (1 + q)) h17
  have h9total : 9 ∣ c * ∏ q ∈ S, q := (dvd_mul_of_dvd_right h9 _).trans hbudget
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have hc3 : 3 ∣ c := by
    by_contra no
    have hcprod : Nat.Coprime (3 ^ 2) c := ((hthree.coprime_iff_not_dvd.mpr no).pow_left 2)
    have hcontr := hcprod.dvd_of_dvd_mul_left (show 3 ^ 2 ∣ c * ∏ q ∈ S, q from h9total)
    have sf : Squarefree (∏ q ∈ S, q) := by
      apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro p hp r hr hne
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp).1 (hS r hr).1).mpr hne)
      · exact fun q hq => (hS q hq).1.squarefree
    exact Nat.squarefree_iff_prime_squarefree.mp sf 3 hthree (by simpa [pow_two] using hcontr)
  have hc9 : 9 ∣ c :=
    (hthree.pow_dvd_iff_le_factorization c0).mpr (hpower 3 (Nat.mem_primeFactors.mpr ⟨hthree, hc3, c0⟩))
  refine ⟨hc9, ?_⟩
  intro p r hp hr hne hp17 hr17 hpr hp8 hr8
  have prime17 : Nat.Prime 17 := by decide
  have cop : Nat.Coprime 17 (p * r) := Nat.Coprime.mul_right
    ((Nat.coprime_primes prime17 (hS p hp).1).mpr (by omega))
    ((Nat.coprime_primes prime17 (hS r hr).1).mpr (by omega))
  have triple := cop.mul_dvd_of_dvd_of_dvd (seedSeventeen ha) hpr
  refine ⟨by simpa only [mul_assoc] using triple, ?_⟩
  have hsprod := separateThree S (fun q => ordCompl[2] (1 + q)) hp hr h17 hp17 hr17 hne
  have hs : 9 * ((1 + p) / 2) * ((1 + r) / 2) ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := by
    rw [hsprod, shift, halfShift hp8, halfShift hr8]
    exact dvd_mul_right _ _
  have prod := separateThree S id hp hr h17 hp17 hr17 hne
  change (∏ q ∈ S, q) = 17 * p * r * ∏ q ∈ ((S.erase 17).erase p).erase r, q at prod
  have h := (mul_dvd_mul (show 17 * p * r ∣ 2 ^ a + 1 by simpa only [mul_assoc] using triple) hs).trans hbudget
  rw [prod] at h
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 17 * p * r by positivity)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h
