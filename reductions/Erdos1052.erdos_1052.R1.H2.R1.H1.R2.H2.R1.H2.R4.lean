import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1

/-!
# Bounded witnesses and the binary endpoint supplier

For a set of at most K repeated primes, H1 localizes the entire failure of
the Kobayashi–Wall test to a bounded subset. The product on that subset retains
the original cardinal parameter. Reaching the threshold with equality suffices.

For p≥5 the first prime successor forces 3 to divide p−1. Therefore the
terminal cannot equal the entire binary row. H2 bounds its binary supplier by
factoring 2^a+1 into two factors congruent to 1 modulo 2^(i+1+v₂(p−1)).

H3 fixes the entire witness before choosing a length bound. The terminal then
has either a binary supplier meeting H2's cost or an odd supplier outside the
chain. H1 reduces the witnesses to a finite family, whose bounds can be
maximized independently of the original anchor z. Short roots inside a
witness use the Fermat cap established in reduction #57930.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R4
open Finset

/-- Localize every failed test to bounded primes, uniformly in its ambient set. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ S : Finset ℕ, S.card ≤ K →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) ∧
      ∏ q ∈ S, ((q:ℚ)+1)/((q:ℚ)-2-S.card) ≤ 2101/2097) →
    ∃ U ⊆ S, U ⊆ range (N+1) ∧
      ((∃ q ∈ U, q < 128 ∨ q < S.card+3) ∨
       ((∀ q ∈ U, S.card+3 ≤ q) ∧ (2101/2097 : ℚ) ≤ ∏ q ∈ U, ((q:ℚ)+1)/((q:ℚ)-2-S.card)))

/-- A terminal supplied by the binary row has three times its binary shift available. -/
def H2 : Prop :=
  ∀ p i a : ℕ, p.Prime → 5≤p → (2*(p-1)+1).Prime →
    2^(i+1)*(p-1)+1 ∣ 2^a+1 → 3*(i+1+(p-1).factorization 2) ≤ a

/-- Bound the residual chains for each fixed witness and actual endpoint supplier. -/
def H3 : Prop :=
  ∀ (s : ℕ) (U : Finset ℕ), ((∃ q ∈ U, q < 128 ∨ q < s+3) ∨
    ((∀ q ∈ U, s+3 ≤ q) ∧ (2101/2097 : ℚ) ≤ ∏ q ∈ U, ((q:ℚ)+1)/((q:ℚ)-2-s))) →
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
      S.card = s → U ⊆ S → ∀ p ∈ S, p ∉ U → 5 ≤ p → ∀ i : ℕ,
        (∀ j ≤ i, let q := 2^(j+1)*(p-1)+1; q ∈ n.primeFactors ∧ q ∉ S) →
        (let C := 2^(i+1)*(p-1)+1
         (C ∣ 2^(n.factorization 2)+1 ∧ 3*(i+1+(p-1).factorization 2) ≤ n.factorization 2) ∨
         (∃ r ∈ n.primeFactors, r ≠ 2 ∧ (∀ j ≤ i, r ≠ 2^(j+1)*(p-1)+1) ∧ C ∣ 1+r^n.factorization r)) →
        i ≤ B

private theorem fermat_cap {p i : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (chain : ∀ j ≤ i, (2^(j+1)*(p-1)+1).Prime) : i < p-2 := by
  by_contra! h
  have ge := prime.two_le
  have step : p-2+1 = p-1 := by omega
  have tail := chain (p-2) h
  rw [step] at tail
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two prime).mpr odd.symm
  have orbit := (Nat.ModEq.pow_card_sub_one_eq_one prime cop).mul_right (p-1)
  have div : p ∣ 2^(p-1)*(p-1)+1 := Nat.modEq_zero_iff_dvd.mp
    (show 2^(p-1)*(p-1)+1 ≡ 0 [MOD p] from (orbit.add_right 1).trans (by
      simp [Nat.sub_add_cancel prime.one_le]))
  have eq := (Nat.prime_dvd_prime_iff_eq prime tail).mp div
  have pow2 : 2 ≤ 2^(p-1) := (by decide : 2 ≤ 2^1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have mult := Nat.mul_le_mul_right (p-1) pow2
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro localize binary fixed K z
  obtain ⟨N, select⟩ := localize K
  let test (s : ℕ) (U : Finset ℕ) := ((∃ q ∈ U, q < 128 ∨ q < s+3) ∨
    ((∀ q ∈ U, s+3 ≤ q) ∧ (2101/2097 : ℚ) ≤ ∏ q ∈ U, ((q:ℚ)+1)/((q:ℚ)-2-s)))
  let bound (t : ℕ × Finset ℕ) := if c : test t.1 t.2 then (fixed t.1 t.2 c).choose else 0
  let cases := range (K+1) ×ˢ (range (N+1)).powerset
  refine ⟨max 5 (max N (cases.sup bound)), ?_⟩
  intro n hn ns S hs bad card _ p hp _ i chain
  obtain ⟨U, sub, bnd, cert⟩ := select S card bad
  obtain ⟨pp, po, _⟩ := (hs p).mp hp
  have cap := fermat_cap pp po (fun j hj => Nat.prime_of_mem_primeFactors (chain j hj).1)
  by_cases pin : p ∈ U
  · have := mem_range.mp (bnd pin)
    omega
  by_cases big : 5 ≤ p
  · have mem : (S.card,U) ∈ cases := mem_product.mpr ⟨mem_range.mpr (by omega),mem_powerset.mpr bnd⟩
    have c : test S.card U := cert
    have b : i ≤ bound (S.card,U) := by
      change i ≤ (if d : test S.card U then (fixed S.card U d).choose else 0)
      rw [dif_pos c]
      apply (fixed S.card U c).choose_spec n hn ns S hs rfl sub p hp pin big i chain
      let C := 2^(i+1)*(p-1)+1
      have cm := (chain i le_rfl).1
      have prime : C.Prime := Nat.prime_of_mem_primeFactors cm
      by_cases two : C ∣ 2^(n.factorization 2)+1
      · exact Or.inl ⟨two,binary p i _ pp big
          (by simpa using Nat.prime_of_mem_primeFactors (chain 0 (Nat.zero_le _)).1) two⟩
      · apply Or.inr
        have pay : C ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r) := by
          rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
          exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors cm) 2
        obtain ⟨r, hr, hit⟩ := (prime.prime.dvd_finsetProd_iff _).mp pay
        refine ⟨r,hr,?_,?_,hit⟩
        · rintro rfl
          exact two (by simpa only [Nat.add_comm] using hit)
        · intro j hj eq
          let q := 2^(j+1)*(p-1)+1
          have qm := (chain j hj).1
          have qp : q.Prime := Nat.prime_of_mem_primeFactors qm
          have qlo : 2<q := by
            dsimp [q]
            have := Nat.le_mul_of_pos_left (p-1) (Nat.two_pow_pos (j+1))
            omega
          have notsq : ¬q^2 ∣ n := fun sq => (chain j hj).2 ((hs q).mpr ⟨qp,by omega,sq⟩)
          have he : n.factorization q = 1 := by
            have := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qm)
            have := mt (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr notsq
            omega
          change r = q at eq
          rw [eq,he,pow_one] at hit
          have row : 1+q = 2*(2^j*(p-1)+1) := by dsimp [q]; rw [pow_succ]; ring
          rw [row] at hit
          have cp : 2<C := by
            dsimp [C]
            have := Nat.le_mul_of_pos_left (p-1) (Nat.two_pow_pos (i+1))
            omega
          rcases prime.dvd_mul.mp hit with htwo|hprev
          · exact (Nat.not_dvd_of_pos_of_lt (by decide) cp) htwo
          · have powlt : 2^j < 2^(i+1) := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
            have less : 2^j*(p-1)+1 < C := Nat.add_lt_add_right
              (Nat.mul_lt_mul_of_pos_right powlt (by omega)) _
            exact (Nat.not_dvd_of_pos_of_lt (by positivity) less) hprev
    exact b.trans (((le_sup (f := bound) mem).trans (le_max_right _ _)).trans (le_max_right _ _))
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R4

