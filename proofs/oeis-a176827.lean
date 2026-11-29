import OMAStatements.S_oeis_a176827
import Mathlib

-- Credit: @i-kacba
/-!
# The scaled coefficients of Hanna's exponential equation

The equation determines each rational coefficient from the earlier ones.
For primes away from q, the Dwork criterion and the Frobenius congruence
for the source exponent show that the rational coefficients are integral
at those primes. At primes dividing q, expand the exponential by its
total X-shift. The scaling supplies enough powers of q for shifts at
least three. The two contributions with shift two pair to an integer
after division by q. The contribution with shift one is precisely the
previous scaled coefficient.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section

namespace A176827

open OMA.S_oeis_a176827

/-! ## The rational fixed point -/

private def seriesTerm (q k : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((k : ℚ)⁻¹) * X ^ k * (rescale (((q : ℚ)⁻¹) ^ k) F) ^ k

private theorem coeff_seriesTerm (q k n : ℕ) (F : PowerSeries ℚ) :
    coeff n (seriesTerm q k F) =
      if k ≤ n then (k : ℚ)⁻¹ * coeff (n - k) ((rescale (((q : ℚ)⁻¹) ^ k) F) ^ k) else 0 := by
  simp [seriesTerm, mul_assoc, coeff_X_pow_mul', mul_ite]

private theorem seriesTerm_zero (q : ℕ) (F : PowerSeries ℚ) : seriesTerm q 0 F = 0 := by
  simp [seriesTerm]

private theorem coeff_source (q n : ℕ) (F : PowerSeries ℚ) :
    coeff n (sourceExponent q F) = ∑ k ∈ range (n + 1), coeff n (seriesTerm q k F) := by
  simp [sourceExponent, seriesTerm]

private theorem source_zero (q : ℕ) (F : PowerSeries ℚ) : constantCoeff (sourceExponent q F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_source]
  simp [seriesTerm_zero]

private theorem source_subst (q : ℕ) (F : PowerSeries ℚ) : HasSubst (sourceExponent q F) := by
  exact HasSubst.of_constantCoeff_zero (source_zero q F)

private theorem coeff_mul_congr {F F' G G' : PowerSeries ℚ} {n : ℕ}
    (hF : ∀ i ≤ n, coeff i F = coeff i F') (hG : ∀ i ≤ n, coeff i G = coeff i G') :
    coeff n (F * G) = coeff n (F' * G') := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  have he := mem_antidiagonal.mp hij
  simp only [hF i (by omega), hG j (by omega)]

private theorem coeff_pow_congr {F G : PowerSeries ℚ} (k n : ℕ)
    (hFG : ∀ i ≤ n, coeff i F = coeff i G) : coeff n (F ^ k) = coeff n (G ^ k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    apply coeff_mul_congr (fun i hi => ih i (fun j hj => hFG j (hj.trans hi))) hFG

private theorem coeff_source_congr {q n : ℕ} {F G : PowerSeries ℚ}
    (hFG : ∀ i < n, coeff i F = coeff i G) :
    coeff n (sourceExponent q F) = coeff n (sourceExponent q G) := by
  rw [coeff_source, coeff_source]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  by_cases hk0 : k = 0
  · subst k; simp [seriesTerm_zero]
  · simp only [coeff_seriesTerm, if_pos (show k ≤ n by omega)]
    congr 1
    apply coeff_pow_congr
    intro i hi
    rw [coeff_rescale, coeff_rescale, hFG i (by omega)]

private def transform (q : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst (sourceExponent q F)

private theorem coeff_transform_congr {q n : ℕ} {F G : PowerSeries ℚ}
    (hFG : ∀ i < n, coeff i F = coeff i G) : coeff n (transform q F) = coeff n (transform q G) := by
  rw [transform, transform, coeff_subst' (source_subst q F), coeff_subst' (source_subst q G)]
  apply finsum_congr
  intro k
  congr 1
  apply coeff_pow_congr
  intro i hi
  exact coeff_source_congr (fun j hj => hFG j (hj.trans_le hi))

private def fixedCoeff (q n : ℕ) : ℚ :=
  Nat.strongRecOn n fun k prev =>
    coeff k (transform q (mk fun i => if hi : i < k then prev i hi else 0))

private theorem fixedCoeff_eq (q n : ℕ) :
    fixedCoeff q n = coeff n (transform q (mk fun i => if i < n then fixedCoeff q i else 0)) := by
  unfold fixedCoeff
  rw [Nat.strongRecOn_eq]
  rfl

private theorem source_unique (q : ℕ) : ∃! F : PowerSeries ℚ, SourceEquation q F := by
  let F : PowerSeries ℚ := mk fun i => fixedCoeff q i
  refine ⟨F, ?_, ?_⟩
  · change F = transform q F
    apply PowerSeries.ext
    intro n
    rw [show coeff n F = fixedCoeff q n by simp [F], fixedCoeff_eq]
    apply coeff_transform_congr
    intro i hi
    simp [F, hi]
  · intro G hG
    change G = transform q G at hG
    apply PowerSeries.ext
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [show coeff n F = fixedCoeff q n by simp [F], fixedCoeff_eq]
      exact (congrArg (coeff n) hG).trans (coeff_transform_congr (fun i hi => by
        simp [hi, ← show coeff i F = fixedCoeff q i by simp [F], ih i hi]))

/-! ## The finite expansion by exponential factors -/

private theorem coeff_exp_subst {E : PowerSeries ℚ} (hE : constantCoeff E = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst E) =
      ∑ l ∈ range (n + 1), (l.factorial : ℚ)⁻¹ * coeff n (E ^ l) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hE)]
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · simp [one_div]
  · intro l hl
    apply mem_range.mpr
    by_contra! hle
    have hpow := le_order_pow_of_constantCoeff_eq_zero l hE
    have hlt : (n : ℕ∞) < l := by exact_mod_cast (show n < l by omega)
    apply hl
    change coeff l (exp ℚ) • coeff n (E ^ l) = 0
    rw [coeff_of_lt_order _ (hlt.trans_le hpow), smul_zero]

private def finiteSource (q n : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ k : Fin n, seriesTerm q (k.val + 1) F

private theorem coeff_finiteSource (q n i : ℕ) (F : PowerSeries ℚ) (hi : i ≤ n) :
    coeff i (finiteSource q n F) = coeff i (sourceExponent q F) := by
  rw [finiteSource, map_sum, coeff_source]
  change (∑ k : Fin n, (fun j : ℕ => coeff i (seriesTerm q (j + 1) F)) (k : ℕ)) = _
  have hf := Fin.sum_univ_eq_sum_range (fun j : ℕ => coeff i (seriesTerm q (j + 1) F)) n
  rw [hf]
  have hzero := seriesTerm_zero q F
  have hsum : (∑ k ∈ range n, coeff i (seriesTerm q (k + 1) F)) =
      ∑ k ∈ range (n + 1), coeff i (seriesTerm q k F) := by
    rw [sum_range_succ']; simp [hzero]
  rw [hsum]
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right hi 1))
  intro k hkn hki
  simp only [mem_range, not_lt] at hki
  rw [coeff_seriesTerm, if_neg (by omega)]

private def totalShift {n l : ℕ} (v : Fin l → Fin n) : ℕ := ∑ j, ((v j).val + 1)

private def cycleDen {n l : ℕ} (v : Fin l → Fin n) : ℕ := l.factorial * ∏ j, ((v j).val + 1)

private def cycleSeries {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ) (v : Fin l → Fin n) : PowerSeries ℚ :=
  ∏ j, (rescale (((q : ℚ)⁻¹) ^ ((v j).val + 1)) F) ^ ((v j).val + 1)

private def cycleContribution {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ)
    (v : Fin l → Fin n) : ℚ :=
  if totalShift v ≤ n then coeff (n - totalShift v) (cycleSeries q F v) / (cycleDen v : ℚ) else 0

private theorem cycle_expansion {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ) (v : Fin l → Fin n) :
    (l.factorial : ℚ)⁻¹ * coeff n (∏ j, seriesTerm q ((v j).val + 1) F) =
      cycleContribution q F v := by
  have hX : (∏ j : Fin l, (X : PowerSeries ℚ) ^ ((v j).val + 1)) =
      (X : PowerSeries ℚ) ^ (∑ j, ((v j).val + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum]
  simp only [seriesTerm, Finset.prod_mul_distrib, ← map_prod, hX,
    mul_assoc, coeff_C_mul, coeff_X_pow_mul', cycleSeries, cycleDen, totalShift, cycleContribution,
    mul_ite, mul_zero, Nat.cast_mul, Nat.cast_prod, mul_inv, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  split_ifs <;> ring

private theorem transform_finite (q n : ℕ) (F : PowerSeries ℚ) :
    coeff n (transform q F) =
      ∑ l ∈ range (n + 1), ∑ v : Fin l → Fin n, cycleContribution q F v := by
  rw [transform, coeff_exp_subst (source_zero q F)]
  apply sum_congr rfl
  intro l hl
  have hpow := coeff_pow_congr l n (fun i hi => coeff_finiteSource q n i F hi)
  rw [← hpow, finiteSource, Fintype.sum_pow, map_sum, Finset.mul_sum]
  exact sum_congr rfl fun v _ => cycle_expansion q F v
/-! ## The powers of q in each contribution -/

private def IsInt (r : ℚ) : Prop := ∃ z : ℤ, r = (z : ℚ)

private theorem int_zero : IsInt 0 := ⟨0, by simp⟩

private theorem int_nat (n : ℕ) : IsInt (n : ℚ) := ⟨n, by simp⟩

private theorem int_mul {r s : ℚ} (hr : IsInt r) (hs : IsInt s) : IsInt (r * s) := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  exact ⟨a * b, by push_cast; rfl⟩

private theorem int_add {r s : ℚ} (hr : IsInt r) (hs : IsInt s) : IsInt (r + s) := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  exact ⟨a + b, by push_cast; rfl⟩

private theorem int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using int_zero
  | insert x s hx ih =>
    rw [sum_insert hx]
    exact int_add (h x (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem int_nat_pow (q n : ℕ) : IsInt ((q : ℚ) ^ n) := by
  simpa using int_nat (q ^ n)

private theorem choose_two_add (i j : ℕ) :
    (i + j).choose 2 = i.choose 2 + j.choose 2 + i * j := by
  have hs (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
    simpa [add_comm] using (Nat.choose_succ_succ k 1)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show i + (j + 1) = i + j + 1 by omega, hs, hs, ih, Nat.mul_succ]
    omega

private def Weighted (q K n : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ i ≤ n, IsInt ((q : ℚ) ^ (K * i + i.choose 2) * coeff i F)

private theorem weighted_one (q K n : ℕ) : Weighted q K n 1 := by
  intro i hi
  by_cases hz : i = 0
  · subst i; simpa using int_nat 1
  · simpa [coeff_one, hz] using int_zero

private theorem weighted_mul {q K n : ℕ} {F G : PowerSeries ℚ}
    (hF : Weighted q K n F) (hG : Weighted q K n G) : Weighted q K n (F * G) := by
  intro m hm
  rw [coeff_mul, Finset.mul_sum]
  apply int_sum
  rintro ⟨i, j⟩ hij
  have hs : i + j = m := mem_antidiagonal.mp hij
  have hsum : K * m + m.choose 2 = (K * i + i.choose 2) + (K * j + j.choose 2) + i * j := by
    rw [← hs, choose_two_add, Nat.mul_add]
    omega
  simp only
  rw [hsum, pow_add, pow_add]
  have h := int_mul (int_nat_pow q (i * j))
    (int_mul (hF i (by omega)) (hG j (by omega)))
  convert h using 1
  ring

private theorem weighted_pow {q K n : ℕ} {F : PowerSeries ℚ} (hF : Weighted q K n F) (k : ℕ) :
    Weighted q K n (F ^ k) := by
  induction k with
  | zero => simpa using weighted_one q K n
  | succ k ih => simpa [pow_succ] using weighted_mul ih hF

private theorem weighted_prod {ι : Type*} {q K n : ℕ} (s : Finset ι) (F : ι → PowerSeries ℚ)
    (hF : ∀ i ∈ s, Weighted q K n (F i)) : Weighted q K n (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_one q K n
  | insert x s hx ih =>
    rw [prod_insert hx]
    exact weighted_mul (hF x (mem_insert_self _ _)) (ih fun i hi => hF i (mem_insert_of_mem hi))

private theorem weighted_rescale {q K k n : ℕ} {F : PowerSeries ℚ} (hq : 0 < q) (hk : k ≤ K)
    (hF : ∀ i ≤ n, IsInt (scaledCoeff q i F)) :
    Weighted q K n (rescale (((q : ℚ)⁻¹) ^ k) F) := by
  intro i hi
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hK : K * i + i.choose 2 = k * i + ((K - k) * i + i.choose 2) := by
    have hsplit : k + (K - k) = K := by omega
    conv_lhs => rw [← hsplit, Nat.add_mul, Nat.add_assoc]
  have ht : ((q : ℚ) ^ (K * i + i.choose 2)) * coeff i (rescale (((q : ℚ)⁻¹) ^ k) F) =
      (q : ℚ) ^ ((K - k) * i) * scaledCoeff q i F := by
    simp only [coeff_rescale, ← pow_mul, inv_pow, scaledCoeff]
    rw [hK, pow_add, pow_add]
    field_simp
  rw [ht]
  exact int_mul (int_nat_pow q _) (hF i hi)

private theorem scaled_cycle {q n l : ℕ} (hq : 0 < q) (F : PowerSeries ℚ) (v : Fin l → Fin n)
    (hI : ∀ i < n, IsInt (scaledCoeff q i F)) (hpos : 0 < totalShift v) :
    IsInt ((q : ℚ) ^ (totalShift v * (n - totalShift v) + (n - totalShift v).choose 2) *
      coeff (n - totalShift v) (cycleSeries q F v)) := by
  by_cases hn : n = 0
  · subst n
    exact False.elim (by
      cases l with
      | zero => simp [totalShift] at hpos
      | succ l => exact Fin.elim0 (v 0))
  have hN : n - totalShift v < n := by omega
  have hW := weighted_prod (q := q) (K := totalShift v) (n := n - totalShift v) univ
    (fun j => (rescale (((q : ℚ)⁻¹) ^ ((v j).val + 1)) F) ^ ((v j).val + 1)) (fun j hj => by
      apply weighted_pow
      apply weighted_rescale hq
      · exact single_le_sum (f := fun j : Fin l => (v j).val + 1) (fun _ _ => Nat.zero_le _) hj
      · exact fun i hi => hI i (hi.trans_lt hN))
  exact hW _ le_rfl
/-! ## Denominator bounds at primes dividing q -/

private def IntegralAt (q : ℕ) (r : ℚ) : Prop := q.Coprime r.den

private theorem int_integralAt {q : ℕ} {r : ℚ} (h : IsInt r) : IntegralAt q r := by
  obtain ⟨z, rfl⟩ := h
  simp [IntegralAt]

private theorem integralAt_add {q : ℕ} {r s : ℚ}
    (hr : IntegralAt q r) (hs : IntegralAt q s) : IntegralAt q (r + s) :=
  (hr.mul_right hs).of_dvd_right (Rat.add_den_dvd r s)

private theorem integralAt_sub {q : ℕ} {r s : ℚ}
    (hr : IntegralAt q r) (hs : IntegralAt q s) : IntegralAt q (r - s) :=
  (hr.mul_right hs).of_dvd_right (Rat.sub_den_dvd r s)

private theorem integralAt_mul {q : ℕ} {r s : ℚ}
    (hr : IntegralAt q r) (hs : IntegralAt q s) : IntegralAt q (r * s) :=
  (hr.mul_right hs).of_dvd_right (Rat.mul_den_dvd r s)

private theorem integralAt_sum {ι : Type*} {q : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, IntegralAt q (f i)) : IntegralAt q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using int_integralAt (q := q) int_zero
  | insert x s hx ih =>
    rw [sum_insert hx]
    exact integralAt_add (h x (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem den_nat_div_dvd (a b : ℕ) : ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have h : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
    simpa [Rat.divInt_eq_div] using Rat.den_dvd (a : ℤ) (b : ℤ)
  exact_mod_cast h

private theorem integralAt_nat_inv {q b : ℕ} (h : q.Coprime b) : IntegralAt q ((b : ℚ)⁻¹) := by
  rw [IntegralAt, inv_eq_one_div]
  exact h.of_dvd_right (by simpa using den_nat_div_dvd 1 b)

private theorem integralAt_pow_div {q b L : ℕ} (hb : 0 < b)
    (hv : ∀ p : ℕ, p.Prime → p ∣ q → padicValNat p b ≤ L) :
    IntegralAt q ((q : ℚ) ^ L / (b : ℚ)) := by
  unfold IntegralAt
  by_contra hc
  obtain ⟨p, hp, hpq, hpden⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p b
  have ha : a ≤ L := hv p hp hpq
  obtain ⟨d, hd⟩ : p ^ a ∣ b := pow_padicValNat_dvd
  obtain ⟨m, hm⟩ : p ^ a ∣ q ^ L := (pow_dvd_pow p ha).trans (pow_dvd_pow_of_dvd hpq _)
  have hpd : ¬ p ∣ d := by
    rintro ⟨e, he⟩
    have hpow : p ^ (a + 1) ∣ b := ⟨e, by rw [hd, he, pow_succ]; ring⟩
    have hh := (padicValNat_dvd_iff_le hb.ne').mp hpow
    omega
  have hfrac : (q : ℚ) ^ L / (b : ℚ) = (m : ℚ) / (d : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmn : (q : ℚ) ^ L = (p : ℚ) ^ a * m := by exact_mod_cast hm
    have hdn : (b : ℚ) = (p : ℚ) ^ a * d := by exact_mod_cast hd
    rw [hmn, hdn, mul_div_mul_left _ _ (pow_ne_zero _ hp0)]
  rw [hfrac] at hpden
  exact hpd (hpden.trans (den_nat_div_dvd m d))

private theorem val_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, f i ≠ 0) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hne : ∀ i ∈ s, f i ≠ 0 := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert hx, sum_insert hx, padicValNat.mul (h x (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hne),
      ih hne]

private theorem val_lt {p k : ℕ} [Fact p.Prime] (hk : 0 < k) : padicValNat p k < k := by
  have hpow : p ^ padicValNat p k ∣ k.factorial :=
    pow_padicValNat_dvd.trans (Nat.dvd_factorial hk le_rfl)
  have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp hpow
  exact hle.trans_lt (padicValNat_factorial_lt_of_ne_zero p hk.ne')

private theorem cycle_val_lt {p n l : ℕ} [Fact p.Prime] (v : Fin l → Fin n)
    (h : 0 < l) : padicValNat p (cycleDen v) < totalShift v := by
  unfold cycleDen totalShift
  have hprod : ∀ j : Fin l, (v j).val + 1 ≠ 0 := fun _ => Nat.succ_ne_zero _
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (prod_ne_zero_iff.mpr fun j _ => hprod j),
    val_prod _ _ (fun j _ => hprod j), sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hver : ∑ j : Fin l, padicValNat p ((v j).val + 1) ≤ ∑ j : Fin l, (v j).val := by
    exact sum_le_sum fun j _ => Nat.le_of_lt_succ (val_lt (Nat.succ_pos _))
  have hfac := padicValNat_factorial_lt_of_ne_zero p h.ne'
  change _ < (∑ j : Fin l, (v j).val) + l
  omega

private theorem choose_ge_self {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  exact Nat.mul_le_mul_left k (show 2 ≤ k - 1 by omega)

private theorem scaled_large_cycle {q n l : ℕ} (hq : 0 < q) (F : PowerSeries ℚ) (v : Fin l → Fin n)
    (hI : ∀ i < n, IsInt (scaledCoeff q i F)) (hK : 3 ≤ totalShift v) :
    IntegralAt q ((q : ℚ) ^ (n.choose 2 - 1) * cycleContribution q F v) := by
  by_cases hKn : totalShift v ≤ n
  · have hL : 0 < l := by
      by_contra! hl
      have : l = 0 := by omega
      subst l
      simp [totalShift] at hK
    let K := totalShift v
    let m := n - K
    have hn : n = K + m := by dsimp [m, K]; omega
    have he : n.choose 2 - 1 = (K.choose 2 - 1) + (K * m + m.choose 2) := by
      have hk2 : K ≤ K.choose 2 := choose_ge_self hK
      conv_lhs => rw [hn, choose_two_add]
      omega
    obtain ⟨z, hz⟩ := scaled_cycle hq F v hI (by omega)
    have hden : 0 < cycleDen v := by
      unfold cycleDen
      exact Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun j _ => Nat.succ_pos _)
    have hval (p : ℕ) (hp : p.Prime) (_ : p ∣ q) : padicValNat p (cycleDen v) ≤ K.choose 2 - 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hv := cycle_val_lt (p := p) v hL
      change padicValNat p (cycleDen v) < K at hv
      have hk2 : K ≤ K.choose 2 := choose_ge_self hK
      omega
    simp only [cycleContribution, if_pos hKn, he]
    rw [pow_add]
    change IntegralAt q ((q : ℚ) ^ (K.choose 2 - 1) * (q : ℚ) ^ (K * m + m.choose 2) *
      (coeff m (cycleSeries q F v) / (cycleDen v : ℚ)))
    rw [show (q : ℚ) ^ (K.choose 2 - 1) * (q : ℚ) ^ (K * m + m.choose 2) *
      (coeff m (cycleSeries q F v) / (cycleDen v : ℚ)) =
        ((q : ℚ) ^ (K.choose 2 - 1) / (cycleDen v : ℚ)) *
          ((q : ℚ) ^ (K * m + m.choose 2) * coeff m (cycleSeries q F v)) by ring]
    exact integralAt_mul (integralAt_pow_div hden hval) (int_integralAt ⟨z, hz⟩)
  · simpa [cycleContribution, hKn] using int_integralAt (q := q) int_zero
/-! ## The two contributions of total shift two -/

private def squaredRescale (q k : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  (rescale (((q : ℚ)⁻¹) ^ k) F) ^ 2

private theorem scaled_square_coeff {q m k : ℕ} {F : PowerSeries ℚ} (hq : 0 < q) (hk : k ≤ 2)
    (a : ℕ → ℤ) (ha : ∀ j ≤ m, scaledCoeff q j F = (a j : ℚ)) :
    (q : ℚ) ^ (2 * m + m.choose 2) * coeff m (squaredRescale q k F) =
      ∑ v ∈ antidiagonal m, (q : ℚ) ^ ((2 - k) * m + v.1 * v.2) * (a v.1 : ℚ) * (a v.2 : ℚ) := by
  rw [squaredRescale, pow_two, coeff_mul, Finset.mul_sum]
  apply sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hsum : i + j = m := mem_antidiagonal.mp hij
  have h0 : 0 < (q : ℚ) := by exact_mod_cast hq
  have h₁ : k * m + (2 - k) * m = 2 * m := by rw [← Nat.add_mul, Nat.add_sub_of_le hk]
  have h₂ : k * i + k * j = k * m := by rw [← Nat.mul_add, hsum]
  have hchoose := choose_two_add i j
  rw [hsum] at hchoose
  have hp : 2 * m + m.choose 2 =
      k * i + k * j + ((2 - k) * m + i * j) + i.choose 2 + j.choose 2 := by omega
  simp only
  rw [← ha i (by omega), ← ha j (by omega)]
  simp only [scaledCoeff, coeff_rescale, ← pow_mul, inv_pow, hp, pow_add]
  field_simp

private theorem two_factor_zero (q : ZMod 2) (i : ℕ) :
    q ^ (i * i) * (1 + q ^ (i + i)) = 0 := by
  by_cases hi : i = 0
  · subst i; simp [show (1 + 1 : ZMod 2) = 0 by decide]
  fin_cases q
  · change (0 : ZMod 2) ^ (i * i) * (1 + 0 ^ (i + i)) = 0
    rw [zero_pow (Nat.mul_ne_zero hi hi), zero_mul]
  · change (1 : ZMod 2) ^ (i * i) * (1 + 1 ^ (i + i)) = 0
    simp [show (1 + 1 : ZMod 2) = 0 by decide]

private theorem even_square_sum (q m : ℕ) (a : ℕ → ℤ) :
    (2 : ℤ) ∣ ∑ v ∈ antidiagonal m,
      (q : ℤ) ^ (v.1 * v.2) * (1 + (q : ℤ) ^ m) * a v.1 * a v.2 := by
  change ((2 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 2]
  push_cast
  let f (v : ℕ × ℕ) : ZMod 2 := (q : ZMod 2) ^ (v.1 * v.2) *
    (1 + (q : ZMod 2) ^ m) * (a v.1 : ZMod 2) * (a v.2 : ZMod 2)
  change ∑ v ∈ antidiagonal m, f v = 0
  refine sum_involution (fun v _ => v.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ _
    have hs : f (i, j).swap = f (i, j) := by simp only [f, Prod.swap_prod_mk, Nat.mul_comm j i]; ring
    rw [hs, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · rintro ⟨i, j⟩ hij hne he
    have hji : j = i := congrArg Prod.fst he
    subst j
    have hm : i + i = m := mem_antidiagonal.mp hij
    exact hne (by simp [f, ← hm, two_factor_zero])
  · rintro ⟨i, j⟩ hij
    apply HasAntidiagonal.mem_antidiagonal.mpr
    change j + i = m
    exact (Nat.add_comm j i).trans (HasAntidiagonal.mem_antidiagonal.mp hij)

private theorem scaled_pair {q m : ℕ} {F : PowerSeries ℚ} (hq : 0 < q)
    (hI : ∀ i < m + 2, IsInt (scaledCoeff q i F)) :
    IsInt ((q : ℚ) ^ (2 * m + m.choose 2) *
      (coeff m (squaredRescale q 2 F) / 2 + coeff m (squaredRescale q 1 F) / 2)) := by
  let a (j : ℕ) := (scaledCoeff q j F).num
  have ha (j : ℕ) (hj : j ≤ m) : scaledCoeff q j F = (a j : ℚ) := by
    obtain ⟨z, hz⟩ := hI j (by omega)
    simp [a, hz]
  have h2 := scaled_square_coeff (k := 2) hq le_rfl a ha
  have h1 := scaled_square_coeff (k := 1) hq (by decide) a ha
  let s : ℤ := ∑ v ∈ antidiagonal m,
    (q : ℤ) ^ (v.1 * v.2) * (1 + (q : ℤ) ^ m) * a v.1 * a v.2
  have hs : (s : ℚ) =
      (q : ℚ) ^ (2 * m + m.choose 2) * coeff m (squaredRescale q 2 F) +
      (q : ℚ) ^ (2 * m + m.choose 2) * coeff m (squaredRescale q 1 F) := by
    rw [h2, h1, ← sum_add_distrib]
    simp only [s, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one]
    apply sum_congr rfl
    intro v hv
    simp only [Nat.sub_self, zero_mul, zero_add, show 2 - 1 = 1 by decide, one_mul, pow_add]
    ring
  obtain ⟨z, hz⟩ : (2 : ℤ) ∣ s := even_square_sum q m a
  refine ⟨z, ?_⟩
  have hs' : (s : ℚ) = 2 * (z : ℚ) := by exact_mod_cast hz
  linarith only [hs, hs']
/-! ## The difference of successive scaled coefficients -/

private def smallCycle {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ) (v : Fin l → Fin n) : ℚ :=
  if totalShift v < 3 then cycleContribution q F v else 0

private def largeCycle {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ) (v : Fin l → Fin n) : ℚ :=
  if 3 ≤ totalShift v then cycleContribution q F v else 0

private theorem cycle_split {n l : ℕ} (q : ℕ) (F : PowerSeries ℚ) (v : Fin l → Fin n) :
    cycleContribution q F v = smallCycle q F v + largeCycle q F v := by
  by_cases h : totalShift v < 3 <;> simp [smallCycle, largeCycle, h, not_lt.mp]

private theorem length_le_shift {n l : ℕ} (v : Fin l → Fin n) : l ≤ totalShift v := by
  have h : (∑ _ : Fin l, (1 : ℕ)) ≤ ∑ j, ((v j).val + 1) := sum_le_sum fun _ _ => by omega
  simpa [totalShift] using h

private theorem sum_small_zero (q m : ℕ) (F : PowerSeries ℚ) :
    (∑ v : Fin 0 → Fin (m + 2), smallCycle q F v) = 0 := by
  apply sum_eq_zero
  intro v hv
  simp [smallCycle, cycleContribution, totalShift, cycleSeries, cycleDen, coeff_one]

private theorem small_const_one (q m : ℕ) (F : PowerSeries ℚ) (j : Fin (m + 2)) :
    smallCycle q F (fun _ : Fin 1 => j) = if j.val = 0 then
      coeff (m + 1) (rescale (q : ℚ)⁻¹ F) else if j.val = 1 then
      coeff m (squaredRescale q 2 F) / 2 else 0 := by
  by_cases h0 : j.val = 0
  · simp [smallCycle, totalShift, cycleContribution, cycleSeries, cycleDen, h0]
  by_cases h1 : j.val = 1
  · simp [smallCycle, totalShift, cycleContribution, cycleSeries, cycleDen, squaredRescale, h1]
  have h3 : ¬ j.val + 1 < 3 := by omega
  simp [smallCycle, totalShift, h0, h1, h3]

private theorem sum_small_one (q m : ℕ) (F : PowerSeries ℚ) :
    (∑ v : Fin 1 → Fin (m + 2), smallCycle q F v) =
      coeff (m + 1) (rescale (q : ℚ)⁻¹ F) + coeff m (squaredRescale q 2 F) / 2 := by
  let e := Equiv.funUnique (Fin 1) (Fin (m + 2))
  have he : (∑ v : Fin 1 → Fin (m + 2), smallCycle q F v) =
      ∑ j : Fin (m + 2), smallCycle q F (fun _ : Fin 1 => j) := by
    apply Fintype.sum_equiv e
    intro v
    congr 1
    exact funext fun i => congrArg v (Subsingleton.elim i (0 : Fin 1))
  rw [he]
  simp_rw [small_const_one]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, if_true, Nat.reduceAdd, zero_ne_one, one_ne_zero, if_false]
  have htail : (∑ i : Fin m, if i.val + 1 + 1 = 0 then
      coeff (m + 1) ((rescale (↑q)⁻¹) F) else if i.val + 1 + 1 = 1 then
      coeff m (squaredRescale q 2 F) / 2 else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [if_neg (by omega), if_neg (by omega)]
  rw [htail, add_zero]

private theorem sum_small_two (q m : ℕ) (F : PowerSeries ℚ) :
    (∑ v : Fin 2 → Fin (m + 2), smallCycle q F v) =
      coeff m (squaredRescale q 1 F) / 2 := by
  classical
  let v0 : Fin 2 → Fin (m + 2) := fun _ => 0
  rw [sum_eq_single v0]
  · simp [v0, smallCycle, cycleContribution, totalShift, cycleDen, cycleSeries, squaredRescale,
      pow_two]
  · intro v _ hv
    by_contra! h
    have hv3 : totalShift v < 3 := by
      by_contra! hh
      exact h (by simp [smallCycle, not_lt.mpr hh])
    have hs : (v 0).val + 1 + ((v 1).val + 1) < 3 := by
      simpa [totalShift, Fin.sum_univ_two] using hv3
    have h0 : v 0 = 0 := Fin.ext (by change _ = 0; omega)
    have h1 : v 1 = 0 := Fin.ext (by change _ = 0; omega)
    exact hv (funext fun i => by fin_cases i <;> assumption)
  · simp

private theorem sum_small (q m : ℕ) (F : PowerSeries ℚ) :
    (∑ l ∈ range (m + 2 + 1), ∑ v : Fin l → Fin (m + 2), smallCycle q F v) =
      coeff (m + 1) (rescale (q : ℚ)⁻¹ F) +
        (coeff m (squaredRescale q 2 F) / 2 + coeff m (squaredRescale q 1 F) / 2) := by
  let f (l : ℕ) := ∑ v : Fin l → Fin (m + 2), smallCycle q F v
  change (∑ l ∈ range (m + 2 + 1), f l) = _
  rw [show m + 2 + 1 = 3 + m by omega, sum_range_add]
  have ht : (∑ k ∈ range m, f (3 + k)) = 0 := by
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro v hv
    have hv3 := length_le_shift v
    exact if_neg (by omega)
  rw [ht, add_zero]
  have hf0 : f 0 = 0 := sum_small_zero q m F
  have hf1 := sum_small_one q m F
  have hf2 := sum_small_two q m F
  change f 1 = _ at hf1
  change f 2 = _ at hf2
  rw [show (∑ l ∈ range 3, f l) = f 0 + f 1 + f 2 by simp [sum_range_succ], hf0, hf1, hf2]
  ring

private def largeSum (q m : ℕ) (F : PowerSeries ℚ) : ℚ :=
  ∑ l ∈ range (m + 2 + 1), ∑ v : Fin l → Fin (m + 2), largeCycle q F v

private theorem transform_split (q m : ℕ) (F : PowerSeries ℚ) :
    coeff (m + 2) (transform q F) = coeff (m + 1) (rescale (q : ℚ)⁻¹ F) +
      (coeff m (squaredRescale q 2 F) / 2 + coeff m (squaredRescale q 1 F) / 2) + largeSum q m F := by
  rw [transform_finite]
  simp_rw [cycle_split q F, sum_add_distrib]
  rw [sum_small]
  rfl

private theorem scaled_step_integralAt {q m : ℕ} {F : PowerSeries ℚ} (hq : 0 < q)
    (hF : SourceEquation q F) (hI : ∀ i < m + 2, IsInt (scaledCoeff q i F)) :
    IntegralAt q ((scaledCoeff q (m + 2) F - scaledCoeff q (m + 1) F) / q) := by
  let k := (m + 2).choose 2
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcoeff : coeff (m + 2) F = coeff (m + 2) (transform q F) := congrArg (coeff (m + 2)) hF
  have hc1 : k = (m + 1).choose 2 + (m + 1) := by
    simpa [k] using choose_two_add (m + 1) 1
  have hc2 : k = 2 * m + m.choose 2 + 1 := by
    have hc := choose_two_add m 2
    norm_num at hc
    omega
  have hfirst : (q : ℚ) ^ k * coeff (m + 1) (rescale (q : ℚ)⁻¹ F) =
      scaledCoeff q (m + 1) F := by
    rw [coeff_rescale, hc1, pow_add, inv_pow, scaledCoeff]
    field_simp
  let B := coeff m (squaredRescale q 2 F) / 2 + coeff m (squaredRescale q 1 F) / 2
  have hsplit : (scaledCoeff q (m + 2) F - scaledCoeff q (m + 1) F) / q =
      ((q : ℚ) ^ (k - 1) * B) + ((q : ℚ) ^ (k - 1) * largeSum q m F) := by
    change ((q : ℚ) ^ k * coeff (m + 2) F - _) / q = _
    rw [hcoeff, transform_split]
    change ((q : ℚ) ^ k * (coeff (m + 1) (rescale (q : ℚ)⁻¹ F) + B + largeSum q m F) -
      scaledCoeff q (m + 1) F) / q = _
    rw [mul_add, mul_add, hfirst]
    have hp : (q : ℚ) ^ k = (q : ℚ) ^ (k - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [hp]
    field_simp
    ring
  rw [hsplit]
  apply integralAt_add
  · have hK : k - 1 = 2 * m + m.choose 2 := by omega
    exact hK.symm ▸ int_integralAt (scaled_pair hq hI)
  · simp only [largeSum, Finset.mul_sum]
    apply integralAt_sum
    intro l hl
    apply integralAt_sum
    intro v hv
    by_cases h : 3 ≤ totalShift v
    · simpa only [largeCycle, if_pos h] using scaled_large_cycle hq F v hI h
    · simpa [largeCycle, h] using int_integralAt (q := q) int_zero

private theorem scaled_zero {q : ℕ} {F : PowerSeries ℚ} (hF : SourceEquation q F) :
    scaledCoeff q 0 F = 1 := by
  simp only [scaledCoeff, Nat.choose_zero_succ, pow_zero, one_mul]
  rw [congrArg (coeff 0) hF, coeff_exp_subst (source_zero q F)]
  simp

private theorem scaled_one {q : ℕ} {F : PowerSeries ℚ} (hF : SourceEquation q F) :
    scaledCoeff q 1 F = 1 := by
  have h0 : coeff 0 F = 1 := by simpa [scaledCoeff] using scaled_zero hF
  have h1 : coeff 1 F = coeff 1 (sourceExponent q F) := by
    rw [congrArg (coeff 1) hF, coeff_exp_subst (source_zero q F)]
    simp [sum_range_succ, coeff_one]
  unfold scaledCoeff
  rw [h1, coeff_source]
  simp [sum_range_succ, coeff_seriesTerm, coeff_rescale, h0]
/-! ## Reduction modulo a prime of rational coefficients -/

private def rationalLocal (p : ℕ) : Subring ℚ where
  carrier := {r | IntegralAt p r}
  zero_mem' := int_integralAt int_zero
  one_mem' := int_integralAt (int_nat 1)
  add_mem' := integralAt_add
  mul_mem' := integralAt_mul
  neg_mem' := by
    intro x hx
    change IntegralAt p (-x)
    simpa [IntegralAt] using hx

private def reduceFrac (p : ℕ) [Fact p.Prime] (x : rationalLocal p) : ZMod p :=
  (((x : ℚ).num : ℤ) : ZMod p) / (((x : ℚ).den : ℕ) : ZMod p)

private theorem unit_den {p : ℕ} (hp : p.Prime) (x : rationalLocal p) :
    ((x : ℚ).den : ZMod p) ≠ 0 := by
  have hx : IntegralAt p (x : ℚ) := x.property
  exact fun he => (hp.coprime_iff_not_dvd.mp hx) ((ZMod.natCast_eq_zero_iff _ _).mp he)

private theorem rational_fraction (x : ℚ) : x = (x.num : ℚ) / (x.den : ℚ) := by
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using (Rat.num_divInt_den x).symm

private theorem reduceFrac_eq {p : ℕ} [Fact p.Prime] (x : rationalLocal p) (a : ℤ) (b : ℕ)
    (hb : (b : ZMod p) ≠ 0) (h : (x : ℚ) = (a : ℚ) / b) :
    reduceFrac p x = (a : ZMod p) / b := by
  have hb0 : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 by rintro rfl; exact hb (by simp))
  have hd0 : ((x : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (x : ℚ).den_nz
  have heq := (rational_fraction (x : ℚ)).symm.trans h
  have hz : (x : ℚ).num * (b : ℤ) = a * ((x : ℚ).den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hd0 hb0).mp heq
  unfold reduceFrac
  refine (div_eq_div_iff (unit_den Fact.out x) hb).mpr ?_
  simpa using congrArg (fun z : ℤ => (z : ZMod p)) hz

private def reduceMod (p : ℕ) [Fact p.Prime] : rationalLocal p →+* ZMod p where
  toFun := reduceFrac p
  map_zero' := by
    have h := reduceFrac_eq (p := p) (0 : rationalLocal p) 0 1 (by simp) (by simp)
    simpa using h
  map_one' := by
    have h := reduceFrac_eq (p := p) (1 : rationalLocal p) 1 1 (by simp) (by simp)
    simpa using h
  map_add' x y := by
    have hx := unit_den Fact.out x
    have hy := unit_den Fact.out y
    let a := (x : ℚ).num * ((y : ℚ).den : ℤ) + (y : ℚ).num * ((x : ℚ).den : ℤ)
    let b := (x : ℚ).den * (y : ℚ).den
    have hb : (b : ZMod p) ≠ 0 := by simp [b, hx, hy]
    have he : ((x + y : rationalLocal p) : ℚ) = (a : ℚ) / b := by
      change (x : ℚ) + (y : ℚ) = _
      nth_rw 1 [rational_fraction (x : ℚ)]
      nth_rw 1 [rational_fraction (y : ℚ)]
      simp only [a, b, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [div_add_div]
      · ring
      · exact_mod_cast (x : ℚ).den_nz
      · exact_mod_cast (y : ℚ).den_nz
    rw [reduceFrac_eq _ _ _ hb he]
    simp only [a, b, reduceFrac, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hx, hy]
  map_mul' x y := by
    have hx := unit_den Fact.out x
    have hy := unit_den Fact.out y
    let a := (x : ℚ).num * (y : ℚ).num
    let b := (x : ℚ).den * (y : ℚ).den
    have hb : (b : ZMod p) ≠ 0 := by simp [b, hx, hy]
    have he : ((x * y : rationalLocal p) : ℚ) = (a : ℚ) / b := by
      change (x : ℚ) * (y : ℚ) = _
      nth_rw 1 [rational_fraction (x : ℚ)]
      nth_rw 1 [rational_fraction (y : ℚ)]
      simp only [a, b, Int.cast_mul, Nat.cast_mul, div_mul_div_comm]
    rw [reduceFrac_eq _ _ _ hb he]
    simp [a, b, reduceFrac, div_mul_div_comm]

private theorem den_int_div_dvd (a : ℤ) (b : ℕ) : ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have h : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
    simpa [Rat.divInt_eq_div] using Rat.den_dvd a (b : ℤ)
  exact_mod_cast h

private theorem integralAt_of_reduce_eq_zero {p : ℕ} [Fact p.Prime] {x : rationalLocal p}
    (hx : reduceMod p x = 0) : IntegralAt p ((x : ℚ) / p) := by
  have hp : p.Prime := Fact.out
  change reduceFrac p x = 0 at hx
  unfold reduceFrac at hx
  have hnum : ((x : ℚ).num : ZMod p) = 0 :=
    (div_eq_zero_iff.mp hx).resolve_right (unit_den hp x)
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hEq : (x : ℚ) / p = (a : ℚ) / ((x : ℚ).den : ℚ) := by
    nth_rw 1 [rational_fraction (x : ℚ)]
    rw [ha]
    push_cast
    field_simp
  rw [hEq]
  exact (show p.Coprime (x : ℚ).den from x.property).of_dvd_right (den_int_div_dvd _ _)

private theorem local_subtype_map {p : ℕ} (G : PowerSeries ℚ) (hG : ∀ i, IntegralAt p (coeff i G)) :
    (G.toSubring (rationalLocal p) hG).map (rationalLocal p).subtype = G := by
  exact map_toSubring G (rationalLocal p) hG

private theorem frobenius_expand {p : ℕ} [Fact p.Prime] (G : PowerSeries (ZMod p)) :
    G ^ p = expand p (Fact.out : Nat.Prime p).ne_zero G := by
  have hf : frobenius (ZMod p) p = RingHom.id _ := by
    ext x
    exact ZMod.pow_card x
  simpa [PowerSeries.expand, PowerSeries.map, hf] using
    (MvPowerSeries.map_frobenius_expand (R := ZMod p) p (Fact.out : Nat.Prime p).ne_zero (f := G)).symm
/-! ## The coefficientwise Dwork criterion -/

private theorem frobenius_error {p : ℕ} [Fact p.Prime] (G : PowerSeries ℚ)
    (hG : ∀ i, IntegralAt p (coeff i G)) (n : ℕ) :
    IntegralAt p (coeff n (G ^ p - expand p (Fact.out : Nat.Prime p).ne_zero G) / p) := by
  let L := G.toSubring (rationalLocal p) hG
  let E := L ^ p - expand p (Fact.out : Nat.Prime p).ne_zero L
  have hred : E.map (reduceMod p) = 0 := by
    simp only [E, map_sub, map_pow, map_expand, frobenius_expand, sub_self]
  have hQ : E.map (rationalLocal p).subtype = G ^ p - expand p (Fact.out : Nat.Prime p).ne_zero G := by
    simp only [E, map_sub, map_pow, map_expand, show L.map (rationalLocal p).subtype = G from local_subtype_map G hG]
  rw [← hQ, coeff_map]
  apply integralAt_of_reduce_eq_zero
  simpa [coeff_map] using congrArg (coeff n) hred

private def expAt (E : PowerSeries ℚ) : PowerSeries ℚ := (exp ℚ).subst E

private theorem expAt_const {E : PowerSeries ℚ} (hE : constantCoeff E = 0) :
    constantCoeff (expAt E) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, expAt, coeff_exp_subst hE]
  simp

private theorem expAt_deriv {E : PowerSeries ℚ} (hE : constantCoeff E = 0) :
    derivative ℚ (expAt E) = expAt E * derivative ℚ E := by
  rw [expAt, derivative_subst (HasSubst.of_constantCoeff_zero hE), derivative_exp]

private theorem same_solution {Y Z D : PowerSeries ℚ} (hc : constantCoeff Y = constantCoeff Z)
    (hY : derivative ℚ Y = Y * D) (hZ : derivative ℚ Z = Z * D) : Y = Z := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ m =>
      have hY' := congrArg (coeff m) hY
      have hZ' := congrArg (coeff m) hZ
      rw [coeff_derivative] at hY' hZ'
      have he := coeff_mul_congr (n := m) (fun i hi => ih i (by omega)) (fun _ _ => rfl : ∀ i ≤ m, coeff i D = coeff i D)
      exact mul_right_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0) (hY'.trans (he.trans hZ'.symm))

private theorem expAt_add {U V : PowerSeries ℚ} (hU : constantCoeff U = 0) (hV : constantCoeff V = 0) :
    expAt (U + V) = expAt U * expAt V := by
  have hUV : constantCoeff (U + V) = 0 := by simp [hU, hV]
  apply same_solution (D := derivative ℚ (U + V))
  · simp [expAt_const hUV, expAt_const hU, expAt_const hV]
  · exact expAt_deriv hUV
  · rw [Derivation.leibniz, map_add, expAt_deriv hU, expAt_deriv hV]
    simp only [smul_eq_mul]
    ring

private theorem expAt_nsmul {U : PowerSeries ℚ} (hU : constantCoeff U = 0) (k : ℕ) :
    expAt (k • U) = (expAt U) ^ k := by
  induction k with
  | zero => simp [expAt, subst_zero_eq_C_constantCoeff]
  | succ k ih =>
    have hk : constantCoeff (k • U) = 0 := by simp [hU]
    rw [succ_nsmul, expAt_add hk hU, ih, pow_succ]

private theorem coeff_intAt_mul {p n : ℕ} {A B : PowerSeries ℚ}
    (hA : ∀ i ≤ n, IntegralAt p (coeff i A)) (hB : ∀ i ≤ n, IntegralAt p (coeff i B)) :
    IntegralAt p (coeff n (A * B)) := by
  rw [coeff_mul]
  apply integralAt_sum
  rintro ⟨i, j⟩ hij
  have he := HasAntidiagonal.mem_antidiagonal.mp hij
  exact integralAt_mul (hA i (by omega)) (hB j (by omega))

private theorem coeff_intAt_pow {p n : ℕ} {A : PowerSeries ℚ}
    (hA : ∀ i ≤ n, IntegralAt p (coeff i A)) (l : ℕ) :
    IntegralAt p (coeff n (A ^ l)) := by
  induction l generalizing n with
  | zero =>
    by_cases h : n = 0
    · subst n; simpa using int_integralAt (q := p) (int_nat 1)
    · simpa [coeff_one, h] using int_integralAt (q := p) int_zero
  | succ l ih =>
    rw [pow_succ]
    exact coeff_intAt_mul (fun i hi => ih (fun j hj => hA j (hj.trans hi))) hA

private theorem small_exp_integral {p n : ℕ} [Fact p.Prime] {D : PowerSeries ℚ}
    (hD0 : constantCoeff D = 0) (hD : ∀ i ≤ n, IntegralAt p (coeff i D / p)) :
    ∀ i ≤ n, IntegralAt p (coeff i (expAt D - 1) / p) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let L := mk fun i => coeff i D / (p : ℚ)
  have hL : C (p : ℚ) * L = D := by
    ext i
    simp only [coeff_C_mul, L, coeff_mk]
    field_simp
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    simp only [coeff_zero_eq_constantCoeff, map_sub, map_one, expAt_const hD0, sub_self, zero_div]
    exact int_integralAt int_zero
  rw [map_sub, coeff_one, if_neg hi0, sub_zero, expAt, coeff_exp_subst hD0, Finset.sum_div]
  apply integralAt_sum
  intro l hl
  by_cases hl0 : l = 0
  · subst l
    simpa [coeff_one, hi0] using int_integralAt (q := p) int_zero
  have hlval (r : ℕ) (hr : r.Prime) (hrp : r ∣ p) : padicValNat r l.factorial ≤ l - 1 := by
    have h := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
    subst r
    have := padicValNat_factorial_lt_of_ne_zero p hl0
    omega
  have hlpow : (p : ℚ) ^ l = (p : ℚ) ^ (l - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]
  have he : (l.factorial : ℚ)⁻¹ * coeff i (D ^ l) / p =
      ((p : ℚ) ^ (l - 1) / l.factorial) * coeff i (L ^ l) := by
    rw [← hL, mul_pow, ← map_pow, coeff_C_mul, hlpow]
    field_simp
  rw [he]
  exact integralAt_mul (integralAt_pow_div (Nat.factorial_pos _) hlval)
    (coeff_intAt_pow (fun j hj => by simpa [L] using hD j (hj.trans hi)) l)

private theorem coeff_mul_at_order {n : ℕ} (U V : PowerSeries ℚ)
    (hU : ∀ i < n, coeff i U = 0) : coeff n (U * V) = coeff n U * coeff 0 V := by
  rw [coeff_mul, sum_eq_single (n, 0)]
  · rintro ⟨i, j⟩ hij hne
    have hij' := HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : i < n := by
      by_contra! h
      apply hne
      congr <;> omega
    simp [hU i hi]
  · simp

private theorem coeff_pow_delta (F G : PowerSeries ℚ) (n k : ℕ)
    (hFG : ∀ i < n, coeff i F = coeff i G)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1) :
    coeff n (F ^ k) - coeff n (G ^ k) = (k : ℚ) * (coeff n F - coeff n G) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← map_sub, pow_succ, pow_succ]
    rw [show F ^ k * F - G ^ k * G = (F ^ k - G ^ k) * F + (F - G) * G ^ k by ring]
    rw [map_add, coeff_mul_at_order, coeff_mul_at_order]
    · simp only [map_sub, coeff_zero_eq_constantCoeff, hF0, map_pow, hG0, one_pow, mul_one]
      rw [ih]
      push_cast
      ring
    · intro i hi
      simp [hFG i hi]
    · intro i hi
      rw [map_sub, coeff_pow_congr k i (fun j hj => hFG j (hj.trans_lt hi)), sub_self]

private theorem expanded_coeff_congr {p n : ℕ} (hp : 1 < p) (hn : 0 < n) {F G : PowerSeries ℚ}
    (hFG : ∀ i < n, coeff i F = coeff i G) {i : ℕ} (hi : i ≤ n) :
    coeff i (expand p (by omega) F) = coeff i (expand p (by omega) G) := by
  simp only [coeff_expand]
  split_ifs with h
  · have hi' : i / p < n := by
      rcases i.eq_zero_or_pos with rfl | hi0
      · simpa using hn
      · exact (Nat.div_lt_self hi0 hp).trans_le hi
    exact hFG _ hi'
  · rfl

private theorem finite_dwork {p n : ℕ} [Fact p.Prime] {E : PowerSeries ℚ}
    (hE : constantCoeff E = 0) (hn : 0 < n)
    (hF : ∀ i < n, IntegralAt p (coeff i (expAt E)))
    (hΔ : ∀ i ≤ n, IntegralAt p (coeff i (p • E - expand p (Fact.out : Nat.Prime p).ne_zero E) / p)) :
    IntegralAt p (coeff n (expAt E)) := by
  have hp : p.Prime := Fact.out
  let F := expAt E
  let G : PowerSeries ℚ := mk fun i => if i < n then coeff i F else 0
  let A := expand p hp.ne_zero E
  let B := p • E - A
  have hA : constantCoeff A = 0 := by simp [A, hE]
  have hB : constantCoeff B = 0 := by simp [B, hA, hE]
  have hFG (i : ℕ) (hi : i < n) : coeff i F = coeff i G := by simp [G, hi]
  have hG (i : ℕ) : IntegralAt p (coeff i G) := by
    by_cases hi : i < n
    · simpa [G, hi, F] using hF i hi
    · simpa [G, hi] using int_integralAt (q := p) int_zero
  have hF0 : constantCoeff F = 1 := expAt_const hE
  have hG0 : constantCoeff G = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hFG 0 hn, coeff_zero_eq_constantCoeff, hF0]
  have hmul : F ^ p = expAt B * expand p hp.ne_zero F := by
    have h := expAt_add hB hA
    have hAB : B + A = p • E := sub_add_cancel _ _
    have hex : expAt A = expand p hp.ne_zero F := by
      symm
      exact expand_subst p hp.ne_zero (HasSubst.of_constantCoeff_zero hE) (exp ℚ)
    rw [hAB, expAt_nsmul hE, hex] at h
    exact h
  have hdiv : IntegralAt p (coeff n (F ^ p - expand p hp.ne_zero F) / p) := by
    rw [hmul, ← sub_one_mul, div_eq_mul_inv, mul_comm, ← coeff_C_mul, ← mul_assoc]
    apply coeff_intAt_mul
    · intro i hi
      rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
      exact small_exp_integral hB hΔ i hi
    · intro i hi
      rw [expanded_coeff_congr hp.one_lt hn hFG hi, coeff_expand]
      split_ifs
      · exact hG _
      · exact int_integralAt int_zero
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiff : coeff n F = coeff n (F ^ p - expand p hp.ne_zero F) / p -
      coeff n (G ^ p - expand p hp.ne_zero G) / p := by
    simp only [map_sub, expanded_coeff_congr hp.one_lt hn hFG le_rfl, G]
    have h := coeff_pow_delta F G n p hFG hF0 hG0
    simp [G] at h
    field_simp
    linarith
  rw [hdiff]
  exact integralAt_sub hdiv (frobenius_error G hG n)
/-! ## The Frobenius congruence for the source exponent -/

private theorem lift_pow {R : Type*} [CommRing R] {p t : ℕ} {x y : R}
    (ht : 0 < t) (h : (p : R) ^ t ∣ x - y) : (p : R) ^ (t + 1) ∣ x ^ p - y ^ p := by
  have hp : (p : R) ∣ x - y := (dvd_pow_self _ ht.ne').trans h
  have hg : (p : R) ∣ ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) := dvd_geom_sum₂_self hp
  rw [← geom_sum₂_mul, pow_succ, mul_comm]
  exact mul_dvd_mul hg h

private theorem lift_multiple {R : Type*} [CommRing R] {p j : ℕ} {x y : R}
    (h : (p : R) ∣ x - y) : (p : R) ^ (padicValNat p j + 1) ∣ x ^ j - y ^ j := by
  have hpow (a : ℕ) : (p : R) ^ (a + 1) ∣ x ^ p ^ a - y ^ p ^ a := by
    induction a with
    | zero => simpa using h
    | succ a ih =>
      rw [pow_succ p a, pow_mul x, pow_mul y]
      exact lift_pow (Nat.succ_pos a) ih
  obtain ⟨k, hk⟩ : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
  calc
    (p : R) ^ (padicValNat p j + 1) ∣ x ^ p ^ padicValNat p j - y ^ p ^ padicValNat p j :=
      hpow (padicValNat p j)
    _ ∣ (x ^ p ^ padicValNat p j) ^ k - (y ^ p ^ padicValNat p j) ^ k :=
      sub_dvd_pow_sub_pow _ _ k
    _ = x ^ j - y ^ j := by rw [← pow_mul, ← pow_mul, ← hk]

private theorem series_dvd_p {p : ℕ} [Fact p.Prime] (G : PowerSeries (rationalLocal p))
    (hG : G.map (reduceMod p) = 0) : (p : PowerSeries (rationalLocal p)) ∣ G := by
  let L : PowerSeries (rationalLocal p) := mk fun i =>
    ⟨((coeff i G : rationalLocal p) : ℚ) / p, integralAt_of_reduce_eq_zero (by
      simpa [coeff_map] using congrArg (coeff i) hG)⟩
  refine ⟨L, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  apply PowerSeries.ext
  intro i
  rw [← map_natCast (C (R := rationalLocal p)) p, coeff_C_mul]
  dsimp only [L]
  rw [coeff_mk]
  apply Subtype.ext
  change ((coeff i G : rationalLocal p) : ℚ) = (p : ℚ) * (((coeff i G : rationalLocal p) : ℚ) / p)
  field_simp

private theorem power_integralAt {p : ℕ} {r : ℚ} (h : IntegralAt p r) (k : ℕ) : IntegralAt p (r ^ k) := by
  induction k with
  | zero => simpa using int_integralAt (q := p) (int_nat 1)
  | succ k ih => simpa only [pow_succ] using integralAt_mul ih h

private theorem rescale_integralAt {p q : ℕ} [Fact p.Prime] {F : PowerSeries ℚ}
    (hq : ¬ p ∣ q) (hF : ∀ i, IntegralAt p (coeff i F)) (k i : ℕ) :
    IntegralAt p (coeff i (rescale (((q : ℚ)⁻¹) ^ k) F)) := by
  rw [coeff_rescale]
  have hq' : IntegralAt p ((q : ℚ)⁻¹) := integralAt_nat_inv ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hq)
  exact integralAt_mul (power_integralAt (power_integralAt hq' k) i) (hF i)

private theorem local_pair_difference {p q j m : ℕ} [Fact p.Prime] {F : PowerSeries ℚ}
    (hq : ¬ p ∣ q) (hj : 0 < j) (hF : ∀ i, IntegralAt p (coeff i F)) :
    IntegralAt p ((coeff m ((rescale (((q : ℚ)⁻¹) ^ (p * j)) F) ^ (p * j)) -
      coeff m (expand p (Fact.out : Nat.Prime p).ne_zero ((rescale (((q : ℚ)⁻¹) ^ j) F) ^ j))) / j / p) := by
  have hp : p.Prime := Fact.out
  let A : rationalLocal p := ⟨(q : ℚ)⁻¹, integralAt_nat_inv (hp.coprime_iff_not_dvd.mpr hq)⟩
  let L := F.toSubring (rationalLocal p) hF
  let U := rescale (A ^ (p * j)) L
  let V := rescale (A ^ j) L
  let D := U ^ p
  let E := expand p hp.ne_zero V
  have huv : U.map (reduceMod p) = V.map (reduceMod p) := by
    simp only [U, V, ← rescale_map, map_pow, pow_mul, ZMod.pow_card]
  have hzero : (D - E).map (reduceMod p) = 0 := by
    simp only [D, E, map_sub, map_pow, map_expand, huv, frobenius_expand, sub_self]
  obtain ⟨W, hW⟩ := lift_multiple (j := j) (series_dvd_p _ hzero)
  let incl := (rationalLocal p).subtype
  have hU : U.map incl = rescale (((q : ℚ)⁻¹) ^ (p * j)) F := by
    simp only [U, ← rescale_map, map_pow, show L.map incl = F from map_toSubring F (rationalLocal p) hF]
    rfl
  have hV : V.map incl = rescale (((q : ℚ)⁻¹) ^ j) F := by
    simp only [V, ← rescale_map, map_pow, show L.map incl = F from map_toSubring F (rationalLocal p) hF]
    rfl
  have hQ := congrArg (PowerSeries.map incl) hW
  simp only [map_sub, map_mul, map_pow, map_natCast, D, E, map_expand, hU, hV] at hQ
  rw [← pow_mul, ← (map_pow (expand p hp.ne_zero) _ j)] at hQ
  have hC := congrArg (coeff m) hQ
  rw [map_sub, ← map_natCast (C (R := ℚ)) p,
    ← (map_pow (C (R := ℚ)) (p : ℚ) (padicValNat p j + 1)), coeff_C_mul, coeff_map] at hC
  change _ = _ * ((coeff m W : rationalLocal p) : ℚ) at hC
  rw [hC, pow_succ]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have heq : (p : ℚ) ^ padicValNat p j * p * ((coeff m W : rationalLocal p) : ℚ) / j / p =
      ((p : ℚ) ^ padicValNat p j / j) * ((coeff m W : rationalLocal p) : ℚ) := by
    field_simp
  rw [heq]
  refine integralAt_mul (integralAt_pow_div hj ?_) (coeff m W).property
  intro r hr hrd
  have := (hp.eq_one_or_self_of_dvd r hrd).resolve_left hr.ne_one
  subst r
  exact le_rfl
private theorem expanded_source_sum {p q n : ℕ} (hp : 0 < p) (F : PowerSeries ℚ) :
    coeff n (expand p hp.ne' (sourceExponent q F)) = ∑ k ∈ range (n + 1),
      if p ∣ k then coeff n (expand p hp.ne' (seriesTerm q (k / p) F)) else 0 := by
  have htr : coeff n (expand p hp.ne' (sourceExponent q F)) =
      ∑ j ∈ range (n / p + 1), coeff n (expand p hp.ne' (seriesTerm q j F)) := by
    by_cases h : p ∣ n
    · simp [coeff_expand, h, coeff_source]
    · simp [coeff_expand, h]
  have hImage : (range (n / p + 1)).image (fun j => p * j) =
      (range (n + 1)).filter (fun k => p ∣ k) := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      have hj' : j ≤ n / p := by simpa using hj
      have hprod : p * j ≤ n := by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hj'
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hprod), dvd_mul_right _ _⟩
    · intro hk
      obtain ⟨hr, hd⟩ := mem_filter.mp hk
      obtain ⟨j, rfl⟩ := hd
      have hprod : p * j ≤ n := Nat.le_of_lt_succ (mem_range.mp hr)
      have hj : j ≤ n / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hprod)
      exact mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  rw [htr, ← sum_filter, ← hImage, sum_image]
  · simp [Nat.mul_div_cancel_left _ hp]
  · intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_left hp h

private theorem expanded_term {p q j n : ℕ} (hp : p ≠ 0) (hj : p * j ≤ n) (F : PowerSeries ℚ) :
    coeff n (expand p hp (seriesTerm q j F)) =
      (j : ℚ)⁻¹ * coeff (n - p * j) (expand p hp ((rescale (((q : ℚ)⁻¹) ^ j) F) ^ j)) := by
  simp only [seriesTerm, map_mul, map_pow, expand_C, expand_X, ← pow_mul, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', if_pos hj]

private theorem source_diff_local {p q n : ℕ} [Fact p.Prime] {F : PowerSeries ℚ}
    (hq : ¬ p ∣ q) (hF : ∀ i, IntegralAt p (coeff i F)) :
    IntegralAt p (coeff n (p • sourceExponent q F - expand p (Fact.out : Nat.Prime p).ne_zero
      (sourceExponent q F)) / p) := by
  have hp : p.Prime := Fact.out
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [map_sub, map_nsmul, nsmul_eq_mul, coeff_source, expanded_source_sum hp.pos,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply integralAt_sum
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  by_cases hk0 : k = 0
  · subst k
    simpa [seriesTerm_zero] using int_integralAt (q := p) int_zero
  by_cases hdiv : p ∣ k
  · obtain ⟨j, rfl⟩ := hdiv
    have hj : 0 < j := by
      have : j ≠ 0 := fun he => hk0 (by simp [he])
      omega
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos, expanded_term hp.ne_zero hkn,
      coeff_seriesTerm, if_pos hkn]
    have hpe : (p : ℚ) * ((p * j : ℕ) : ℚ)⁻¹ = (j : ℚ)⁻¹ := by
      rw [Nat.cast_mul, mul_inv]
      field_simp
    rw [← mul_assoc, hpe]
    simp only [mul_comm ((j : ℚ)⁻¹), ← div_eq_mul_inv]
    simpa only [sub_div] using local_pair_difference (q := q) (m := n - p * j) hq hj hF
  · rw [if_neg hdiv, sub_zero, coeff_seriesTerm, if_pos hkn]
    rw [mul_comm (p : ℚ), mul_div_cancel_right₀ _ hpQ]
    exact integralAt_mul (integralAt_nat_inv (hp.coprime_iff_not_dvd.mpr hdiv))
      (coeff_intAt_pow (fun i _ => rescale_integralAt hq hF k i) k)

private theorem source_diff_prefix {p q n : ℕ} [Fact p.Prime] {F : PowerSeries ℚ}
    (hq : ¬ p ∣ q) (hF : ∀ i < n, IntegralAt p (coeff i F)) {k : ℕ} (hk : k ≤ n) :
    IntegralAt p (coeff k (p • sourceExponent q F - expand p (Fact.out : Nat.Prime p).ne_zero
      (sourceExponent q F)) / p) := by
  let G : PowerSeries ℚ := mk fun i => if i < n then coeff i F else 0
  have hG (i : ℕ) : IntegralAt p (coeff i G) := by
    by_cases hi : i < n
    · simpa [G, hi] using hF i hi
    · simpa [G, hi] using int_integralAt (q := p) int_zero
  have hFG (i : ℕ) (hi : i ≤ n) : coeff i (sourceExponent q F) = coeff i (sourceExponent q G) := by
    apply coeff_source_congr
    intro j hj
    simp [G, hj.trans_le hi]
  have h := source_diff_local (n := k) hq hG
  simp only [map_sub, map_nsmul, coeff_expand]
  simp only [map_sub, map_nsmul, coeff_expand] at h
  rw [hFG k hk, hFG (k / p) ((Nat.div_le_self k p).trans hk)]
  exact h

private theorem coeff_away_from_q {p q : ℕ} [Fact p.Prime] {F : PowerSeries ℚ}
    (hq : ¬ p ∣ q) (hF : SourceEquation q F) (n : ℕ) : IntegralAt p (coeff n F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · have h0 : coeff 0 F = 1 := by simpa [scaledCoeff] using scaled_zero hF
      rw [h0]
      exact int_integralAt (int_nat 1)
    · have hf (i : ℕ) : coeff i F = coeff i (expAt (sourceExponent q F)) := congrArg (coeff i) hF
      rw [hf n]
      apply finite_dwork (source_zero q F) hn
      · intro i hi
        rw [← hf i]
        exact ih i hi
      · intro i hi
        exact source_diff_prefix hq ih hi

/-! ## The global integrality and congruence -/

private theorem int_of_integralAt_all {r : ℚ}
    (h : ∀ p : ℕ, p.Prime → IntegralAt p r) : IsInt r := by
  have hd : r.den = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    exact (hp.coprime_iff_not_dvd.mp (h p hp)) hpd
  exact ⟨r.num, ((Rat.den_eq_one_iff r).mp hd).symm⟩

private theorem int_from_shifted {q : ℕ} (hq : 0 < q) {r : ℚ} (h : IsInt ((r - 1) / q)) :
    ∃ a : ℤ, r = (a : ℚ) ∧ (q : ℤ) ∣ a - 1 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨1 + (q : ℤ) * a, ?_, ⟨a, by ring⟩⟩
  push_cast
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have he := (div_eq_iff hq0).mp ha
  linarith

private theorem integral_congruence {q : ℕ} (hq : 0 < q) {F : PowerSeries ℚ}
    (hF : SourceEquation q F) (n : ℕ) : IsInt ((scaledCoeff q n F - 1) / q) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [scaled_zero hF] using int_zero
    | 1 => simpa [scaled_one hF] using int_zero
    | m + 2 =>
      apply int_of_integralAt_all
      intro p hp
      have : Fact p.Prime := ⟨hp⟩
      by_cases hdiv : p ∣ q
      · have hI (i : ℕ) (hi : i < m + 2) : IsInt (scaledCoeff q i F) := by
          obtain ⟨a, ha, _⟩ := int_from_shifted hq (ih i hi)
          exact ⟨a, ha⟩
        have hs := scaled_step_integralAt hq hF hI
        have ht := int_integralAt (q := q) (ih (m + 1) (by omega))
        have heq : (scaledCoeff q (m + 2) F - 1) / q =
            (scaledCoeff q (m + 2) F - scaledCoeff q (m + 1) F) / q +
              (scaledCoeff q (m + 1) F - 1) / q := by ring
        rw [heq]
        exact (integralAt_add hs ht).of_dvd_left hdiv
      · have hscale : IntegralAt p (scaledCoeff q (m + 2) F) :=
          integralAt_mul (int_integralAt (int_nat_pow q _)) (coeff_away_from_q hdiv hF _)
        rw [div_eq_mul_inv]
        exact integralAt_mul (integralAt_sub hscale (int_integralAt (int_nat 1)))
          (integralAt_nat_inv (hp.coprime_iff_not_dvd.mpr hdiv))
end A176827

theorem OMA.solution : type_of% @OMA.S_oeis_a176827.main := by
  intro q hq
  refine ⟨A176827.source_unique q, ?_⟩
  intro F hF n
  exact A176827.int_from_shifted hq (A176827.integral_congruence hq hF n)
