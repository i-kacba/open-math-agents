import OMAStatements.S_oeis_a400361

-- Problem: A400361: a(n) = A018804(n) - A384628(n).
-- Upstream: formal-conjectures statements/oeis-a400361.lean:0 (declaration OMA.S_oeis_a400361.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)
/-!
The floor quotient sum separates into the ordinary divisor sum and a count of positive remainders.
For fixed positive d and j, the count is a sum of lengths of explicit intervals up to a linear
error. The remainder parametrization gives a summable uniform bound in d and j.

For the ordinary gcd sum, the totient expansion and Möbius inversion leave the weighted divisor
sum, whose two leading terms follow from the Dirichlet hyperbola method. The two Möbius series
at s = 2 are evaluated using the reciprocal zeta identity and its derivative.
-/

open Finset Filter Topology

private theorem sum_Icc_divisors {R : Type*} [AddCommMonoid R]
    (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d (n / d)) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun a _ => ⟨a.2, a.1 / a.2⟩) (fun b _ => ⟨b.1 * b.2, b.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ ha
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha ⊢
    obtain ⟨⟨hn, hN⟩, hd, _⟩ := ha
    obtain ⟨m, rfl⟩ := hd
    have hd' : 0 < d := by
      by_contra! h
      have : d = 0 := by omega
      simp_all
    have hm : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      simp_all
    rw [Nat.mul_div_cancel_left _ hd']
    refine ⟨⟨hd', ?_⟩, hm, (Nat.le_div_iff_mul_le hd').2 (by simpa [mul_comm] using hN)⟩
    exact (Nat.le_mul_of_pos_right d hm).trans hN
  · rintro ⟨d, m⟩ hb
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hb ⊢
    obtain ⟨⟨hd, _⟩, hm, hN⟩ := hb
    have hp : 0 < d * m := Nat.mul_pos hd hm
    exact ⟨⟨hp, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hN⟩,
      dvd_mul_right d m, hp.ne'⟩
  · rintro ⟨n, d⟩ ha
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at ha
    simp only [Sigma.mk.injEq]
    exact ⟨Nat.mul_div_cancel' ha.2.1, HEq.rfl⟩
  · rintro ⟨d, m⟩ hb
    simp only [mem_sigma, mem_Icc] at hb
    simp [Nat.mul_div_cancel_left _ (show 0 < d from hb.1.1)]
  · intros
    rfl

private theorem sum_Icc_id_real (N : ℕ) :
    (∑ m ∈ Icc 1 N, (m : ℝ)) = N * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

private theorem nat_div_error (n a : ℕ) (ha : 0 < a) :
    (n : ℝ) / a - 1 ≤ (n / a : ℕ) := by
  have h : (n : ℝ) < ((n / a : ℕ) : ℝ) * a + a := by
    exact_mod_cast Nat.lt_div_mul_add (a := n) ha
  have h' : 0 < (a : ℝ) := by exact_mod_cast ha
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ h').2
  linarith

private theorem tendsto_reciprocal_nat :
    Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem tendsto_nat_div_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (𝓝 (1 / (d : ℝ))) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => 1 / (d : ℝ) - 1 / (N : ℝ))
    (h := fun _ : ℕ => 1 / (d : ℝ))
  · simpa using tendsto_const_nhds.sub tendsto_reciprocal_nat (b := 0)
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have h := div_le_div_of_nonneg_right (nat_div_error N d hd) hN'.le
    convert h using 1
    field_simp
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have h := div_le_div_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := N) (n := d)) hN'.le
    convert h using 1
    field_simp

private theorem summable_recip_sq_succ :
    Summable (fun d : ℕ => 1 / ((d : ℝ) + 1) ^ 2) := by
  simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun d : ℕ => 1 / (d : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by norm_num))

private theorem endpoints_order (d j m : ℕ) (_hd : 0 < d) (hj : 0 < j) (hm : 0 < m) :
    d * m / (d * j + 1) ≤ (m - 1) / j := by
  let k := d * m / (d * j + 1)
  have hk : k * (d * j + 1) ≤ d * m := Nat.div_mul_le_self _ _
  change k ≤ (m - 1) / j
  rw [Nat.le_div_iff_mul_le hj]
  have : k * j < m := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    have he : k * (d * j + 1) = d * (k * j) + k := by ring
    rw [he] at hk
    have hkk : d * (k * j) + k ≤ d * (k * j) + 0 := hk.trans hh
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hkk)
    exact (not_le_of_gt hm) (by simpa [hk0] using h)
  omega

private theorem nonexact_iff (d j m k : ℕ) (hd : 0 < d) (_hj : 0 < j) (hk : 0 < k) :
    (d * m / k = d * j ∧ ¬k ∣ m) ↔ d * j * k + k > d * m ∧ j * k < m := by
  constructor
  · rintro ⟨hq, hn⟩
    obtain ⟨hlo, hhi⟩ := (Nat.div_eq_iff hk).1 hq
    have hlo' : j * k ≤ m :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using hlo) hd
    refine ⟨by omega, lt_of_le_of_ne hlo' ?_⟩
    intro he
    exact hn ⟨j, by simpa [mul_comm] using he.symm⟩
  · rintro ⟨hhi, hlo⟩
    have hlo' : d * j * k ≤ d * m := by
      simpa [mul_assoc] using Nat.mul_le_mul_left d hlo.le
    refine ⟨(Nat.div_eq_iff hk).2 ⟨hlo', by omega⟩, ?_⟩
    rintro ⟨l, hl⟩
    rw [hl, mul_comm k l] at hlo hhi
    have hlj : j < l := lt_of_not_ge fun h => by
      exact (not_le_of_gt hlo) (Nat.mul_le_mul_right k h)
    have hh := Nat.mul_le_mul_left d (Nat.mul_le_mul_right k hlj)
    have he : d * ((j + 1) * k) = d * j * k + d * k := by ring
    rw [he] at hh
    have hk' : k ≤ d * k := by simpa using Nat.mul_le_mul_right k hd
    omega

private theorem nonexact_mem (N d j m k : ℕ) (hd : 0 < d) (hj : 0 < j)
    (hm : m ∈ Icc 1 (N / d)) :
    (k ∈ Icc 1 N ∧ d * m / k = d * j ∧ ¬k ∣ m) ↔
      k ∈ Ioc (d * m / (d * j + 1)) ((m - 1) / j) := by
  have hm' := (mem_Icc.mp hm).1
  have hmN : m ≤ N := (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)
  simp only [mem_Icc, mem_Ioc]
  have key : k * (d * j + 1) = d * j * k + k := by ring
  constructor
  · rintro ⟨⟨hk, _⟩, he⟩
    obtain ⟨hhi, hlo⟩ := (nonexact_iff d j m k hd hj hk).1 he
    refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 ?_, (Nat.le_div_iff_mul_le hj).2 ?_⟩
    · simpa only [key] using hhi
    · rw [mul_comm]; omega
  · rintro ⟨hlo, hhi⟩
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hlo
    have hkj : k ≤ k * j := by simpa using Nat.mul_le_mul_left k hj
    have hhi' := (Nat.le_div_iff_mul_le hj).1 hhi
    refine ⟨⟨hk, by omega⟩, (nonexact_iff d j m k hd hj hk).2 ⟨?_, ?_⟩⟩
    · simpa only [key] using (Nat.div_lt_iff_lt_mul (by omega)).1 hlo
    · rw [mul_comm]; omega

private theorem nonexact_card_eq (N d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
        (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card =
      ∑ m ∈ Icc 1 (N / d), ((m - 1) / j - d * m / (d * j + 1)) := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter]
  have he : (Icc 1 N).filter (fun k => d * m / k = d * j ∧ ¬k ∣ m) =
      Ioc (d * m / (d * j + 1)) ((m - 1) / j) := by
    ext k
    rw [mem_filter, nonexact_mem N d j m k hd hj hm]
  rw [he, ← card_eq_sum_ones, Nat.card_Ioc]

private theorem nonexact_card_bound (N d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
        (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card ≤
      (N / d / j) * (N / d / (j * d)) := by
  have h := card_le_card_of_injOn (t := (Icc 1 (N / d / j)) ×ˢ (Icc 1 (N / d / (j * d))))
    (fun a : ℕ × ℕ => (a.2, a.1 - j * a.2))
    (s := (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
        (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1))) ?_ ?_
  · simpa [Nat.card_Icc] using h
  · rintro ⟨m, k⟩ ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_Icc] at ha
    obtain ⟨⟨⟨hm, hN⟩, hk, _⟩, hq⟩ := ha
    obtain ⟨hhi, hlo⟩ := (nonexact_iff d j m k hd hj hk).1 hq
    change (k, m - j * k) ∈ (Icc 1 (N / d / j)) ×ˢ (Icc 1 (N / d / (j * d)))
    simp only [mem_product, mem_Icc]
    have hm0 : m = j * k + (m - j * k) := by omega
    have he : d * m = d * j * k + d * (m - j * k) := by nth_rw 1 [hm0]; ring
    have hr : d * (m - j * k) ≤ k := by omega
    refine ⟨⟨hk, (Nat.le_div_iff_mul_le hj).2 (by rw [mul_comm]; omega)⟩,
      by omega, (Nat.le_div_iff_mul_le (Nat.mul_pos hj hd)).2 ?_⟩
    have hh := Nat.mul_le_mul_left j hr
    simpa only [← mul_assoc, mul_comm (j * d)] using hh.trans (hlo.le.trans hN)
  · rintro ⟨m, k⟩ ha ⟨m', k'⟩ hb he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hr⟩ := he
    have mh (a : ℕ) (ha : (a,k) ∈
        (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
          (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1))) : j * k < a := by
      simp only [mem_filter, mem_product, mem_Icc] at ha
      exact ((nonexact_iff d j a k hd hj ha.1.2.1).1 ha.2).2
    have ha' := mh m (by simpa using ha)
    have hb' := mh m' (by simpa using hb)
    congr 1
    omega

/-- Pointwise error in replacing the count of integers in an interval by its length. -/
private theorem endpoint_error (d j m : ℕ) (hd : 0 < d) (hj : 0 < j) (hm : 0 < m) :
    |((((m - 1) / j - d * m / (d * j + 1) : ℕ) : ℝ)) -
      (1 / ((j : ℝ) * ((d : ℝ) * j + 1))) * m| ≤ 2 := by
  rw [Nat.cast_sub (endpoints_order d j m hd hj hm)]
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) * j + 1 := by positivity
  have h1 := nat_div_error (m - 1) j hj
  have h2 := Nat.cast_div_le (α := ℝ) (m := m - 1) (n := j)
  have h3 := nat_div_error (d * m) (d * j + 1) (by omega)
  have h4 := Nat.cast_div_le (α := ℝ) (m := d * m) (n := d * j + 1)
  push_cast [Nat.cast_sub hm] at h1 h2 h3 h4
  have h5 : 0 ≤ 1 / (j : ℝ) := by positivity
  have h6 : 1 / (j : ℝ) ≤ 1 := (div_le_iff₀ hj0).2 (by simpa using hj')
  have he : (1 / ((j : ℝ) * ((d : ℝ) * j + 1))) * m =
      (m : ℝ) / j - (d : ℝ) * m / ((d : ℝ) * j + 1) := by field_simp; ring
  rw [he, abs_le]
  rw [sub_div] at h1 h2
  constructor <;> linarith

private theorem scaled_triangle (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 / (N : ℝ)^2)
      atTop (𝓝 (1 / (2 * (d : ℝ)^2))) := by
  have h := tendsto_nat_div_ratio d hd
  have h' := (h.mul (h.add tendsto_reciprocal_nat)).div_const 2
  have he : (1 / (d : ℝ) * (1 / (d : ℝ) + 0) / 2) = 1 / (2 * (d : ℝ)^2) := by
    ring_nf
  rw [he] at h'
  refine h'.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  change ((N / d : ℕ) : ℝ) / N * (((N / d : ℕ) : ℝ) / N + 1 / (N : ℝ)) / 2 = _
  field_simp

private theorem scaled_nonexact (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    Tendsto (fun N : ℕ =>
      ((((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
        (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card : ℝ) / (N : ℝ)^2)
      atTop (𝓝 (1 / ((j : ℝ) * ((d : ℝ) * j + 1)) / (2 * (d : ℝ)^2))) := by
  let q : ℝ := 1 / ((j : ℝ) * ((d : ℝ) * j + 1))
  let F : ℕ → ℝ := fun N =>
    ((((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
      (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card : ℝ) / (N : ℝ)^2
  let G : ℕ → ℝ := fun N =>
    q * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 / (N : ℝ)^2)
  have hG : Tendsto G atTop (𝓝 (q / (2 * (d : ℝ)^2))) := by
    simpa [G, div_eq_mul_inv] using (scaled_triangle d hd).const_mul q
  have hdiff : Tendsto (fun N => F N - G N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => 2 * (1 / (N : ℝ))) ?_
      (by simpa using tendsto_reciprocal_nat.const_mul 2)
    intro N
    by_cases hN : N = 0
    · subst N
      simp [F, G]
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    have hsum : |(∑ m ∈ Icc 1 (N / d), (((m - 1) / j - d * m / (d * j + 1) : ℕ) -
        q * (m : ℝ)))| ≤ 2 * ((N / d : ℕ) : ℝ) := by
      calc
        _ ≤ ∑ m ∈ Icc 1 (N / d), |((((m - 1) / j - d * m / (d * j + 1) : ℕ) : ℝ)) -
            q * (m : ℝ)| := abs_sum_le_sum_abs ..
        _ ≤ ∑ _m ∈ Icc 1 (N / d), (2 : ℝ) :=
          sum_le_sum fun m hm => endpoint_error d j m hd hj (mem_Icc.mp hm).1
        _ = _ := by simp [Nat.card_Icc, mul_comm]
    rw [sum_sub_distrib, ← mul_sum, sum_Icc_id_real] at hsum
    change ‖F N - G N‖ ≤ _
    simp only [F, G, Real.norm_eq_abs, nonexact_card_eq N d j hd hj, Nat.cast_sum]
    rw [← mul_div_assoc q (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2),
      ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (N : ℝ))]
    calc
      _ ≤ (2 * ((N / d : ℕ) : ℝ)) / (N : ℝ)^2 :=
        div_le_div_of_nonneg_right hsum (sq_nonneg _)
      _ ≤ (2 * (N : ℝ)) / (N : ℝ)^2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_self N d) (by norm_num))
          (sq_nonneg _)
      _ = 2 * (1 / (N : ℝ)) := by field_simp
  change Tendsto F atTop _
  simpa only [sub_add_cancel, zero_add] using hdiff.add hG


private theorem gcd_as_sum_totient (n q : ℕ) (hn : 0 < n) :
    Nat.gcd n q = ∑ d ∈ n.divisors, if d ∣ q then d.totient else 0 := by
  rw [← sum_filter, ← Nat.sum_totient (Nat.gcd n q)]
  congr 1
  ext d
  have hg : Nat.gcd n q ≠ 0 := (Nat.gcd_pos_of_pos_left q hn).ne'
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne', hg]

private theorem dvd_quotient_cancel (d m k : ℕ) (hd : 0 < d)
    (hq : d ∣ d * m / k) : k ∣ d * m ↔ k ∣ m := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h d⟩
  obtain ⟨j, hj⟩ := hq
  have he : k * (d * j) = d * m := by rw [← hj, Nat.mul_div_cancel' h]
  have he' : d * (k * j) = d * m := by nlinarith only [he]
  exact ⟨j, (Nat.eq_of_mul_eq_mul_left hd he').symm⟩

private theorem quotient_filter_sum (N d m k : ℕ) (hd : 0 < d) (hN : d * m ≤ N)
    (hk : 0 < k) :
    (if k ≤ d * m ∧ d ∣ d * m / k ∧ ¬k ∣ m then d.totient else 0) =
      ∑ j ∈ Icc 1 N, if d * m / k = d * j ∧ ¬k ∣ m then d.totient else 0 := by
  have good (j : ℕ) (hj : 0 < j) (h : d * m / k = d * j ∧ ¬k ∣ m) :
      k ≤ d * m ∧ d ∣ d * m / k ∧ ¬k ∣ m := by
    have hp : 0 < d * m / k := h.1.symm ▸ Nat.mul_pos hd hj
    exact ⟨(Nat.div_pos_iff.mp hp).2, ⟨j, h.1⟩, h.2⟩
  split_ifs with h
  · obtain ⟨hkm, ⟨j, hj⟩, hn⟩ := h
    have hpos : 0 < d * m / k := Nat.div_pos hkm hk
    have hj0 : 0 < j := by
      by_contra! h
      have : j = 0 := by omega
      rw [this, mul_zero] at hj
      exact hpos.ne' hj
    have hjN : j ≤ N := (Nat.le_mul_of_pos_left _ hd).trans
      ((hj ▸ Nat.div_le_self (d * m) k).trans hN)
    rw [sum_eq_single_of_mem j (mem_Icc.mpr ⟨hj0, hjN⟩)]
    · simp [hj, hn]
    · intro l _ hne
      have hne' : d * m / k ≠ d * l := by
        rw [hj]
        exact fun h => hne (Nat.eq_of_mul_eq_mul_left hd h).symm
      simp [hne']
  · symm
    refine sum_eq_zero fun j hj => ?_
    exact if_neg fun he => h (good j (mem_Icc.mp hj).1 he)

private theorem gcd_floor_exact_split (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Icc 1 n, Nat.gcd n (n / k)) =
      (∑ k ∈ n.divisors, k) +
        ∑ d ∈ n.divisors, ∑ k ∈ Icc 1 n,
          if d ∣ n / k ∧ ¬k ∣ n / d then d.totient else 0 := by
  have H :
      (∑ k ∈ Icc 1 n with k ∣ n, Nat.gcd n (n / k)) +
        (∑ k ∈ Icc 1 n with ¬k ∣ n, Nat.gcd n (n / k)) =
          ∑ k ∈ Icc 1 n, Nat.gcd n (n / k) := by
    exact sum_filter_add_sum_filter_not ..
  rw [← H]
  congr 1
  · have he : (Icc 1 n).filter (· ∣ n) = n.divisors := by
      ext k
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hn.ne'⟩,
        fun ⟨hk, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hk hn, Nat.le_of_dvd hn hk⟩, hk⟩⟩
    rw [he]
    calc
      _ = ∑ k ∈ n.divisors, n / k := by
        refine sum_congr rfl fun k hk => ?_
        have hd := (Nat.mem_divisors.mp hk).1
        rw [Nat.gcd_eq_right_iff_dvd]
        exact ⟨k, by rw [mul_comm, Nat.mul_div_cancel' hd]⟩
      _ = _ := Nat.sum_div_divisors n id
  · simp_rw [gcd_as_sum_totient n _ hn]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_filter]
    have hdn := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdn hn
    have he := Nat.mul_div_cancel' hdn
    refine sum_congr rfl fun k hk => ?_
    by_cases h : d ∣ n / k
    · have hq : d ∣ d * (n / d) / k := by rwa [he]
      have hiff := dvd_quotient_cancel d (n / d) k hd0 hq
      rw [he] at hiff
      simp [h, hiff]
    · simp [h]

private theorem gcd_floor_summatory (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, Nat.gcd n (n / k)) =
      (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, d) +
        ∑ d ∈ Icc 1 N, ∑ j ∈ Icc 1 N, d.totient *
          (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
            (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card := by
  have hsplit : ∀ n ∈ Icc 1 N, (∑ k ∈ Icc 1 n, Nat.gcd n (n / k)) =
      (∑ k ∈ n.divisors, k) +
        ∑ d ∈ n.divisors, ∑ k ∈ Icc 1 (d * (n / d)),
          if d ∣ (d * (n / d)) / k ∧ ¬k ∣ n / d then d.totient else 0 := by
    intro n hn
    rw [gcd_floor_exact_split n (mem_Icc.mp hn).1]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  rw [sum_congr rfl hsplit, sum_add_distrib,
    sum_Icc_divisors N (fun d m => ∑ k ∈ Icc 1 (d * m),
      if d ∣ d * m / k ∧ ¬k ∣ m then d.totient else 0)]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Icc.mp hd).1
  have aux : ∀ m ∈ Icc 1 (N / d),
      (∑ k ∈ Icc 1 (d * m), if d ∣ d * m / k ∧ ¬k ∣ m then d.totient else 0) =
        ∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
          if d * m / k = d * j ∧ ¬k ∣ m then d.totient else 0 := by
    intro m hm
    have hN : d * m ≤ N := by simpa [mul_comm] using
      (Nat.le_div_iff_mul_le hd').1 (mem_Icc.mp hm).2
    calc
      _ = ∑ k ∈ Icc 1 (d * m),
          (if k ≤ d * m ∧ d ∣ d * m / k ∧ ¬k ∣ m then d.totient else 0) := by
        refine sum_congr rfl fun k hk => ?_
        simp [(mem_Icc.mp hk).2]
      _ = ∑ k ∈ Icc 1 N,
          (if k ≤ d * m ∧ d ∣ d * m / k ∧ ¬k ∣ m then d.totient else 0) := by
        refine sum_subset (Icc_subset_Icc_right hN) fun k hk hn => ?_
        simp [mem_Icc, (mem_Icc.mp hk).1] at hn
        simp [show ¬k ≤ d * m by omega]
      _ = _ := sum_congr rfl fun k hk => quotient_filter_sum N d m k hd' hN (mem_Icc.mp hk).1
  rw [sum_congr rfl aux]
  have swap : ∀ m ∈ Icc 1 (N / d),
      (∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 N,
        if d * m / k = d * j ∧ ¬k ∣ m then d.totient else 0) =
        ∑ j ∈ Icc 1 N, ∑ k ∈ Icc 1 N,
          if d * m / k = d * j ∧ ¬k ∣ m then d.totient else 0 :=
    fun _ _ => sum_comm
  rw [sum_congr rfl swap]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [card_eq_sum_ones, mul_sum, sum_filter, sum_product]
  refine sum_congr rfl fun m hm => ?_
  refine sum_congr rfl fun k hk => ?_
  split_ifs <;> simp_all


private theorem sum_range_succ_shift {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ i ∈ range N, f (i + 1)) = ∑ i ∈ Icc 1 N, f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_Icc_succ_top (by omega), ih]

private theorem sigma_sum_limit :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (d : ℝ)) / (N : ℝ)^2)
      atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  let f : ℕ → ℕ → ℝ := fun N i =>
    ((N / (i + 1) : ℕ) : ℝ) * (((N / (i + 1) : ℕ) : ℝ) + 1) / 2 / (N : ℝ)^2
  let g : ℕ → ℝ := fun i => 1 / (2 * ((i : ℝ) + 1)^2)
  have hlim : Tendsto (fun N => ∑' i, f N i) atTop (𝓝 (∑' i, g i)) := by
    refine tendsto_tsum_of_dominated_convergence summable_recip_sq_succ
      (fun i => ?_) (Eventually.of_forall fun N i => ?_)
    · simpa only [f, g, Nat.cast_add, Nat.cast_one] using scaled_triangle (i + 1) (by omega)
    · have hN0 : 0 ≤ (N : ℝ) := by positivity
      let q : ℝ := (N / (i + 1) : ℕ)
      change ‖q * (q + 1) / 2 / (N : ℝ)^2‖ ≤ _
      by_cases h : N / (i + 1) = 0
      · simp [q, h]
        positivity
      · have hq : 1 ≤ q := by
          dsimp [q]
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        have hq0 : 0 ≤ q := by linarith
        have hd0 : 0 < (i : ℝ) + 1 := by positivity
        have hqN : q ≤ (N : ℝ) / ((i : ℝ) + 1) := by
          simpa only [q, Nat.cast_add, Nat.cast_one] using
            (Nat.cast_div_le (α := ℝ) (m := N) (n := i + 1))
        have ht : q * (q + 1) / 2 ≤ ((N : ℝ) / ((i : ℝ) + 1))^2 := by
          calc
            _ ≤ q^2 := by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq)]
            _ ≤ _ := pow_le_pow_left₀ hq0 hqN 2
        rw [Real.norm_of_nonneg (by positivity)]
        refine (div_le_div_of_nonneg_right ht (sq_nonneg _)).trans ?_
        by_cases hN : N = 0
        · subst N
          simp at h
        · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
          field_simp
          rfl
  have hz : (∑' i : ℕ, 1 / ((i : ℝ) + 1)^2) = Real.pi ^ 2 / 6 := by
    have h := hasSum_zeta_two.summable.tsum_eq_zero_add
    calc
      _ = ∑' i : ℕ, 1 / (i : ℝ)^2 := by simpa [Nat.cast_add] using h.symm
      _ = _ := hasSum_zeta_two.tsum_eq
  have hg : (∑' i, g i) = Real.pi ^ 2 / 12 := by
    calc
      _ = ∑' i : ℕ, (1 / 2 : ℝ) * (1 / ((i : ℝ) + 1)^2) := by
        apply tsum_congr
        intro i
        simp [g, div_eq_mul_inv, mul_comm]
      _ = _ := by rw [tsum_mul_left, hz]; ring
  rw [hg] at hlim
  refine hlim.congr fun N => ?_
  calc
    _ = ∑ i ∈ range N, f N i := by
      apply tsum_eq_sum
      intro i hi
      have h : N / (i + 1) = 0 := Nat.div_eq_of_lt (by simpa using hi)
      simp [f, h]
    _ = _ := by
      rw [← sum_div, sum_range_succ_shift N (fun d => ((N / d : ℕ) : ℝ) *
        (((N / d : ℕ) : ℝ) + 1) / 2)]
      simp_rw [← sum_Icc_id_real]
      rw [← sum_Icc_divisors N (fun _ m => (m : ℝ))]
      congr 1
      refine sum_congr rfl fun n hn => ?_
      exact Nat.sum_div_divisors n (fun k : ℕ => (k : ℝ))


private theorem floor_remainder_limit :
    Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, ∑ j ∈ Icc 1 N, (d.totient : ℝ) *
      ((((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
        (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card : ℝ)) / (N : ℝ)^2)
    atTop (𝓝 ((1 / 2 : ℝ) * ∑' d : ℕ, ((d + 1).totient : ℝ) *
      OMA.S_oeis_a400361.dg (d + 1) / ((d : ℝ) + 1)^2)) := by
  let count : ℕ → ℕ → ℕ → ℕ := fun N d j =>
    (((Icc 1 (N / d)) ×ˢ (Icc 1 N)).filter
      (fun a => d * a.1 / a.2 = d * j ∧ ¬a.2 ∣ a.1)).card
  let f : ℕ → ℕ × ℕ → ℝ := fun N a =>
    ((a.1 + 1).totient : ℝ) * ((count N (a.1 + 1) (a.2 + 1) : ℝ) / (N : ℝ)^2)
  let g : ℕ × ℕ → ℝ := fun a =>
    ((a.1 + 1).totient : ℝ) * (1 / (((a.2 : ℝ) + 1) *
      (((a.1 : ℝ) + 1) * ((a.2 : ℝ) + 1) + 1)) / (2 * ((a.1 : ℝ) + 1)^2))
  let b : ℕ × ℕ → ℝ := fun a => (1 / ((a.1 : ℝ) + 1)^2) * (1 / ((a.2 : ℝ) + 1)^2)
  have hsum : Summable b :=
    summable_recip_sq_succ.mul_of_nonneg summable_recip_sq_succ
      (fun _ => by positivity) (fun _ => by positivity)
  have hpoint : ∀ a, Tendsto (f · a) atTop (𝓝 (g a)) := by
    intro a
    simpa only [f, g, count, Nat.cast_add, Nat.cast_one] using
      (scaled_nonexact (a.1 + 1) (a.2 + 1) (by omega) (by omega)).const_mul
        (((a.1 + 1).totient : ℝ))
  have hbound : ∀ N a, ‖f N a‖ ≤ b a := by
    intro N a
    let d : ℕ := a.1 + 1
    let j : ℕ := a.2 + 1
    have hd : 0 < d := by omega
    have hj : 0 < j := by omega
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have he : b a = (1 / (d : ℝ)^2) * (1 / (j : ℝ)^2) := by simp [b, d, j]
    rw [he]
    change ‖(d.totient : ℝ) * ((count N d j : ℝ) / (N : ℝ)^2)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    have hcard : (count N d j : ℝ) ≤ (N : ℝ) / (d * j) * ((N : ℝ) / (d * (j * d))) := by
      calc
        _ ≤ ((N / d / j : ℕ) : ℝ) * ((N / d / (j * d) : ℕ) : ℝ) := by
          exact_mod_cast nonexact_card_bound N d j hd hj
        _ ≤ _ := by
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
          apply mul_le_mul
          · exact_mod_cast (show (↑(N / (d * j)) : ℝ) ≤ (N : ℝ) / ↑(d * j) from Nat.cast_div_le)
          · exact_mod_cast (show (↑(N / (d * (j * d))) : ℝ) ≤ (N : ℝ) / ↑(d * (j * d)) from Nat.cast_div_le)
          · positivity
          · positivity
    have hφ : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    by_cases hN : N = 0
    · subst N
      simp
      positivity
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    calc
      _ ≤ (d : ℝ) * (((N : ℝ) / (d * j) * ((N : ℝ) / (d * (j * d)))) / (N : ℝ)^2) :=
        mul_le_mul hφ (div_le_div_of_nonneg_right hcard (sq_nonneg _)) (by positivity) (by positivity)
      _ = _ := by field_simp
  have hlim := tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound)
  have hg : Summable g := hsum.of_norm_bounded fun a =>
    le_of_tendsto ((hpoint a).norm) (Eventually.of_forall fun N => hbound N a)
  have hg' : (∑' a, g a) = (1 / 2 : ℝ) * ∑' d : ℕ, ((d + 1).totient : ℝ) *
      OMA.S_oeis_a400361.dg (d + 1) / ((d : ℝ) + 1)^2 := by
    rw [hg.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun d => ?_
    calc
      _ = ∑' j : ℕ, (((d + 1).totient : ℝ) / (2 * ((d : ℝ) + 1)^2)) *
          (1 / (((j : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * ((j : ℝ) + 1) + 1))) := by
        refine tsum_congr fun j => ?_
        simp only [g, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by
        rw [tsum_mul_left]
        change ((d + 1).totient : ℝ) / (2 * ((d : ℝ) + 1)^2) * OMA.S_oeis_a400361.dg (d + 1) = _
        field_simp
  rw [hg'] at hlim
  refine hlim.congr fun N => ?_
  have hterm : ∀ a ∉ (range N ×ˢ range N : Finset (ℕ × ℕ)), f N a = 0 := by
    intro a ha
    change ((a.1 + 1).totient : ℝ) * ((count N (a.1 + 1) (a.2 + 1) : ℝ) / (N : ℝ)^2) = 0
    have hcard : count N (a.1 + 1) (a.2 + 1) = 0 := by
      have h := nonexact_card_bound N (a.1 + 1) (a.2 + 1) (by omega) (by omega)
      simp only [mem_product, mem_range, not_and_or] at ha
      apply Nat.eq_zero_of_le_zero
      refine h.trans_eq ?_
      rcases ha with hd | hj
      · simp [Nat.div_eq_of_lt (show N < a.1 + 1 by omega)]
      · have hJ : N / (a.1 + 1) < a.2 + 1 := (Nat.div_le_self _ _).trans_lt (by omega)
        rw [Nat.div_eq_of_lt hJ, Nat.zero_mul]
    simp [hcard]
  rw [tsum_eq_sum hterm, sum_product]
  change (∑ d ∈ range N, ∑ j ∈ range N, ((d + 1).totient : ℝ) *
    ((count N (d + 1) (j + 1) : ℝ) / (N : ℝ)^2)) = _
  simp_rw [← mul_div_assoc, ← sum_div]
  rw [sum_range_succ_shift N (fun d => ∑ j ∈ range N,
    (d.totient : ℝ) * (count N d (j + 1) : ℝ))]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  exact sum_range_succ_shift N (fun j => (d.totient : ℝ) * (count N d j : ℝ))


private theorem gcd_floor_limit :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (Nat.gcd n (n / k) : ℝ)) / (N : ℝ)^2)
      atTop (𝓝 (Real.pi ^ 2 / 12 + (1 / 2 : ℝ) * ∑' d : ℕ, ((d + 1).totient : ℝ) *
        OMA.S_oeis_a400361.dg (d + 1) / ((d : ℝ) + 1)^2)) := by
  refine (sigma_sum_limit.add floor_remainder_limit).congr fun N => ?_
  have h := congrArg (fun x : ℕ => (x : ℝ)) (gcd_floor_summatory N)
  push_cast at h
  rw [← add_div, h]

private theorem weighted_divisor_product (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ) * (n.divisors.card : ℝ)) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), (d : ℝ) * m := by
  rw [← sum_Icc_divisors N (fun d m => (d : ℝ) * m)]
  refine sum_congr rfl fun n hn => ?_
  calc
    _ = ∑ d ∈ n.divisors, (n : ℝ) := by simp [mul_comm]
    _ = _ := by
      refine sum_congr rfl fun d hd => ?_
      exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm

/-- Separate the two halves of the hyperbola at the integer square root. -/
private theorem weighted_divisor_hyperbola (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ) * (n.divisors.card : ℝ)) =
      2 * (∑ d ∈ Icc 1 N.sqrt,
        (d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2)) -
      ((N.sqrt : ℝ) * ((N.sqrt : ℝ) + 1) / 2)^2 := by
  rw [weighted_divisor_product]
  let S := Icc 1 N
  let T := Icc 1 N.sqrt
  let f : ℕ → ℕ → ℝ := fun d m => if d * m ≤ N then (d : ℝ) * m else 0
  have hT : T ⊆ S := Icc_subset_Icc_right (Nat.sqrt_le_self N)
  have hmem : ∀ x ∈ S, x ∈ T ↔ x ≤ N.sqrt := fun x hx => by
    change x ∈ Icc 1 N.sqrt ↔ _
    exact ⟨fun h => (mem_Icc.mp h).2, fun h => mem_Icc.mpr ⟨(mem_Icc.mp hx).1, h⟩⟩
  have fil : S.filter (· ∈ T) = T := by
    ext x
    simpa only [mem_filter] using
      (show x ∈ S ∧ x ∈ T ↔ x ∈ T from ⟨And.right, fun hx => ⟨hT hx, hx⟩⟩)
  have hf : ∀ d ∈ S, (∑ m ∈ Icc 1 (N / d), (d : ℝ) * m) = ∑ m ∈ S, f d m := by
    intro d hd
    rw [← sum_filter]
    apply sum_congr
    · ext m
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      simp only [S, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hm, hmN⟩
        exact ⟨⟨hm, hmN.trans (Nat.div_le_self _ _)⟩, by
          simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).1 hmN⟩
      · rintro ⟨⟨hm, _⟩, hmN⟩
        exact ⟨hm, (Nat.le_div_iff_mul_le hd0).2 (by simpa [mul_comm] using hmN)⟩
    · intros
      rfl
  have hsym (d m : ℕ) : f d m = f m d := by simp [f, mul_comm]
  have hpieces : (∑ d ∈ S, ∑ m ∈ S, f d m) =
      (∑ d ∈ T, ∑ m ∈ S, f d m) + (∑ d ∈ S, ∑ m ∈ T, f d m) -
      (∑ d ∈ T, ∑ m ∈ T, (d : ℝ) * m) := by
    have split (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) : f a b =
        (if a ∈ T then f a b else 0) + (if b ∈ T then f a b else 0) -
          (if a ∈ T then if b ∈ T then (a : ℝ) * b else 0 else 0) := by
      by_cases h1 : a ∈ T <;> by_cases h2 : b ∈ T
      · have h := Nat.mul_le_mul ((hmem a ha).1 h1) ((hmem b hb).1 h2)
        simp [f, h1, h2, h.trans (Nat.sqrt_le N)]
      · simp [h1, h2]
      · simp [h1, h2]
      · have hab : ¬a * b ≤ N := by
          intro hp
          have h := Nat.sqrt_le_sqrt hp
          rcases Nat.le_sqrt_of_eq_mul (a := a * b) (b := a) (c := b) rfl with h' | h'
          · exact h1 ((hmem a ha).2 (h'.trans h))
          · exact h2 ((hmem b hb).2 (h'.trans h))
        simp [f, h1, h2, hab]
    calc
      _ = ∑ a ∈ S, ∑ b ∈ S, ((if a ∈ T then f a b else 0) +
          (if b ∈ T then f a b else 0) -
          (if a ∈ T then if b ∈ T then (a : ℝ) * b else 0 else 0)) := by
        exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => split a b ha hb
      _ = _ := by
        have fold (a : ℕ) (u : ℕ → ℝ) :
            (∑ b ∈ S, if a ∈ T then u b else 0) = if a ∈ T then ∑ b ∈ S, u b else 0 := by
          by_cases ha : a ∈ T <;> simp [ha]
        simp only [sum_sub_distrib, sum_add_distrib]
        simp_rw [fold, ← sum_filter, fil]
  have hsym' : (∑ d ∈ S, ∑ m ∈ T, f d m) = (∑ d ∈ T, ∑ m ∈ S, f d m) := by
    rw [sum_comm]
    exact sum_congr rfl fun d hd => sum_congr rfl fun m hm => hsym m d
  have hRow : (∑ d ∈ T, ∑ m ∈ S, f d m) =
      ∑ d ∈ T, (d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    refine sum_congr rfl fun d hd => ?_
    rw [← hf d (hT hd), ← mul_sum, sum_Icc_id_real]
  have hSquare : (∑ d ∈ T, ∑ m ∈ T, (d : ℝ) * m) =
      ((N.sqrt : ℝ) * ((N.sqrt : ℝ) + 1) / 2)^2 := by
    simp_rw [← mul_sum, ← sum_mul, T, sum_Icc_id_real, pow_two]
  rw [sum_congr rfl hf, hpieces, hsym', hRow, hSquare, two_mul]

private theorem hyperbola_floor_error (N d : ℕ) (hd : 0 < d) :
    |(d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
      (N : ℝ)^2 / (2 * (d : ℝ))| ≤ (N : ℝ) / 2 := by
  let y : ℝ := (N : ℝ) / d
  let q : ℝ := ↑(N / d : ℕ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hy : 0 ≤ y := by positivity
  have hq : 0 ≤ q := by positivity
  have hlo : y - 1 ≤ q := nat_div_error N d hd
  have hhi : q ≤ y := Nat.cast_div_le
  have low : (y - 1) * y ≤ q * (q + 1) :=
    (mul_le_mul_of_nonneg_right hlo hy).trans
      (mul_le_mul_of_nonneg_left (by linarith) hq)
  have high : q * (q + 1) ≤ y * (y + 1) :=
    mul_le_mul hhi (by linarith) (by linarith) hy
  have hy' : (d : ℝ) * y = N := by dsimp [y]; field_simp
  have hy2 : (d : ℝ) * y^2 = (N : ℝ)^2 / d := by dsimp [y]; field_simp
  change |(d : ℝ) * (q * (q + 1) / 2) - (N : ℝ)^2 / (2 * (d : ℝ))| ≤ (N : ℝ) / 2
  have assoc : (N : ℝ)^2 / (2 * (d : ℝ)) = (d : ℝ) * y^2 / 2 := by
    rw [hy2]
    ring
  rw [assoc, abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left low hd'.le, hy']
  · nlinarith only [mul_le_mul_of_nonneg_left high hd'.le, hy']


private theorem tendsto_sqrt_nat : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun a => (eventually_ge_atTop (a^2)).mono fun _ h => Nat.le_sqrt'.2 h

private theorem sqrt_over_nat :
    Tendsto (fun N : ℕ => (N.sqrt : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_reciprocal_nat.comp tendsto_sqrt_nat)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 < (N.sqrt : ℝ) := by
    exact_mod_cast (show 1 ≤ N.sqrt from Nat.le_sqrt'.2 (by simpa using hN))
  have hh : (N.sqrt : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_iff₀ hN' hs).2 (by simpa [pow_two] using hh)

private theorem sqrt_square_ratio :
    Tendsto (fun N : ℕ => (N.sqrt : ℝ)^2 / (N : ℝ)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun N : ℕ => 1 - 2 * ((N.sqrt : ℝ) / (N : ℝ))) (h := fun _ : ℕ => 1)
  · simpa using tendsto_const_nhds.sub (sqrt_over_nat.const_mul 2)
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have h : (N : ℝ) ≤ (N.sqrt : ℝ) * (N.sqrt : ℝ) + N.sqrt + N.sqrt := by
      exact_mod_cast Nat.sqrt_le_add N
    apply (le_div_iff₀ hN').2
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    exact (div_le_one hN').2 (by exact_mod_cast Nat.sqrt_le' N)

private theorem weighted_divisor_limit :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (n : ℝ) * (n.divisors.card : ℝ)) / (N : ℝ)^2 -
      Real.log (N : ℝ) / 2)
      atTop (𝓝 (Real.eulerMascheroniConstant - 1 / 4)) := by
  let w : ℕ → ℝ := fun N => ∑ n ∈ Icc 1 N, (n : ℝ) * (n.divisors.card : ℝ)
  let H : ℕ → ℝ := fun N => (harmonic N.sqrt : ℝ)
  let t : ℕ → ℝ := fun N => ((N.sqrt : ℝ)^2 + (N.sqrt : ℝ)) / 2 / (N : ℝ)
  have hT : Tendsto t atTop (𝓝 (1 / 2)) := by
    have hl := (sqrt_square_ratio.add sqrt_over_nat).div_const 2
    have hl' : Tendsto (fun N : ℕ => ((N.sqrt : ℝ)^2 / (N : ℝ) + (N.sqrt : ℝ) / (N : ℝ)) / 2)
        atTop (𝓝 (1 / 2)) := by simpa using hl
    refine hl'.congr fun N => ?_
    dsimp [t]
    ring
  have hH : Tendsto (fun N => H N - Real.log (N.sqrt : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp tendsto_sqrt_nat
  have hL : Tendsto (fun N : ℕ => Real.log (N.sqrt : ℝ) - Real.log (N : ℝ) / 2)
      atTop (𝓝 0) := by
    have hl := ((Real.continuousAt_log one_ne_zero).tendsto.comp sqrt_square_ratio).div_const 2
    have hl' : Tendsto (fun N : ℕ => Real.log ((N.sqrt : ℝ)^2 / (N : ℝ)) / 2)
        atTop (𝓝 0) := by simpa using hl
    refine hl'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hs : (N.sqrt : ℝ) ≠ 0 := by
      exact_mod_cast (show N.sqrt ≠ 0 from (show 0 < N.sqrt from Nat.le_sqrt'.2 (by simpa using hN)).ne')
    change Real.log ((N.sqrt : ℝ)^2 / (N : ℝ)) / 2 = _
    rw [Real.log_div (pow_ne_zero _ hs) hN', Real.log_pow]
    ring
  have hErr : Tendsto (fun N : ℕ => w N / (N : ℝ)^2 - H N + (t N)^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ sqrt_over_nat
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hEq :
        w N / (N : ℝ)^2 - H N + (t N)^2 =
        (∑ d ∈ Icc 1 N.sqrt, ((d : ℝ) *
          (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
          (N : ℝ)^2 / (2 * (d : ℝ)))) * 2 / (N : ℝ)^2 := by
      dsimp [w, H, t]
      rw [weighted_divisor_hyperbola, sum_sub_distrib, harmonic_eq_sum_Icc]
      push_cast
      have ht :
          (∑ d ∈ Icc 1 N.sqrt, (N : ℝ)^2 / (2 * (d : ℝ))) =
            (N : ℝ)^2 / 2 * ∑ d ∈ Icc 1 N.sqrt, (d : ℝ)⁻¹ := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [ht]
      field_simp; ring
    rw [hEq, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |∑ d ∈ Icc 1 N.sqrt, ((d : ℝ) *
        (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
        (N : ℝ)^2 / (2 * (d : ℝ)))| ≤ (N.sqrt : ℝ) * ((N : ℝ) / 2) := by
      calc
        _ ≤ ∑ d ∈ Icc 1 N.sqrt, |(d : ℝ) *
            (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
            (N : ℝ)^2 / (2 * (d : ℝ))| := abs_sum_le_sum_abs ..
        _ ≤ ∑ _d ∈ Icc 1 N.sqrt, (N : ℝ) / 2 := sum_le_sum fun d hd =>
          hyperbola_floor_error N d (mem_Icc.mp hd).1
        _ = _ := by simp
    calc
      _ ≤ ((N.sqrt : ℝ) * ((N : ℝ) / 2) * 2) / (N : ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by norm_num)) (sq_nonneg _)
      _ = (N.sqrt : ℝ) / (N : ℝ) := by field_simp
  have h := (hErr.add (hH.add hL)).sub (hT.pow 2)
  norm_num at h
  refine h.congr fun N => ?_
  dsimp [w, H]
  ring


open ArithmeticFunction
open scoped Moebius zeta

private theorem count_multiples (n d : ℕ) (hd : 0 < d) :
    ((Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h : ((Icc 1 n).filter (fun k => d ∣ k)) =
      (Icc 1 (n / d)).map ⟨fun k => k * d, fun a b h => Nat.eq_of_mul_eq_mul_right hd h⟩ := by
    ext k
    simp only [mem_filter, mem_Icc, Finset.mem_map]
    constructor
    · rintro ⟨⟨hk, hn⟩, hdvd⟩
      have h' := Nat.mul_div_cancel' hdvd
      exact ⟨k / d, ⟨Nat.div_pos (Nat.le_of_dvd hk hdvd) hd,
        Nat.div_le_div_right hn⟩, by simpa [mul_comm] using h'⟩
    · rintro ⟨m, ⟨hm, hn⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hm hd, (Nat.le_div_iff_mul_le hd).1 hn⟩, dvd_mul_left _ _⟩
  rw [h, card_map, Nat.card_Icc, Nat.add_sub_cancel]

private theorem gcd_ordinary_sum (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Icc 1 n, (Nat.gcd n k : ℝ)) =
      ∑ d ∈ n.divisors, (d.totient : ℝ) * (n / d : ℕ) := by
  simp_rw [gcd_as_sum_totient n _ hn, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, count_multiples n d
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)]
  ring

private theorem gcd_moebius_summatory (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (Nat.gcd n k : ℝ)) =
      ∑ d ∈ Icc 1 N, (μ d : ℝ) * (∑ m ∈ Icc 1 (N / d), (m : ℝ) * (m.divisors.card : ℝ)) := by
  let φ : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩
  let I : ArithmeticFunction ℝ := (ArithmeticFunction.id : ArithmeticFunction ℕ)
  have phi_apply (n : ℕ) : φ n = (n.totient : ℝ) := rfl
  have I_apply (n : ℕ) : I n = (n : ℝ) := by simp [I, natCoe_apply]
  have hφ : φ * (↑ζ : ArithmeticFunction ℝ) = I := by
    ext n
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => φ d * (↑ζ : ArithmeticFunction ℝ) q), I_apply]
    calc
      _ = ∑ d ∈ n.divisors, (d.totient : ℝ) := by
        refine sum_congr rfl fun d hd => ?_
        have hdiv := Nat.mem_divisors.mp hd
        have hq : n / d ≠ 0 := by
          have h := Nat.mul_div_cancel' hdiv.1
          intro he
          rw [he, mul_zero] at h
          exact hdiv.2 h.symm
        simp [phi_apply, natCoe_apply, zeta_apply, hq]
      _ = _ := by exact_mod_cast Nat.sum_totient n
  have hμ : φ = (↑μ : ArithmeticFunction ℝ) * I := by
    rw [← hφ, mul_comm φ, ← mul_assoc, mul_comm (↑μ : ArithmeticFunction ℝ), coe_zeta_mul_coe_moebius, one_mul]
  have hII (n : ℕ) : (I * I) n = (n : ℝ) * (n.divisors.card : ℝ) := by
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => I d * I q)]
    trans ∑ _d ∈ n.divisors, (n : ℝ)
    · refine sum_congr rfl fun d hd => ?_
      rw [I_apply, I_apply]
      exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    · simp [mul_comm]
  have hg (n : ℕ) (hn : 0 < n) :
      (∑ k ∈ Icc 1 n, (Nat.gcd n k : ℝ)) = (φ * I) n := by
    rw [gcd_ordinary_sum n hn, mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => φ d * I q)]
    simp only [phi_apply, I_apply]
  calc
    _ = ∑ n ∈ Icc 1 N, ((↑μ : ArithmeticFunction ℝ) * (I * I)) n := by
      refine sum_congr rfl fun n hn => ?_
      rw [hg n (mem_Icc.mp hn).1, hμ, mul_assoc]
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) *
        ((n / d : ℕ) * ((n / d).divisors.card : ℝ)) := by
      refine sum_congr rfl fun n _ => ?_
      rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d q => (↑μ : ArithmeticFunction ℝ) d * (I * I) q)]
      simp only [intCoe_apply, hII]
    _ = _ := by
      rw [sum_Icc_divisors N (fun d m => (μ d : ℝ) * ((m : ℝ) * (m.divisors.card : ℝ)))]
      simp_rw [mul_sum]

private theorem zeta_moebius_values :
    HasSum (fun d : ℕ => (μ (d + 1) : ℝ) / ((d : ℝ) + 1)^2) (6 / Real.pi^2) ∧
    HasSum (fun d : ℕ => (μ (d + 1) : ℝ) * Real.log ((d : ℝ) + 1) / ((d : ℝ) + 1)^2)
      ((deriv riemannZeta (2 : ℂ)).re / (Real.pi^2 / 6)^2) := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hab : LSeries.abscissaOfAbsConv (fun n : ℕ => (μ n : ℂ)) < (2 : ℂ).re := by
    rw [abscissaOfAbsConv_moebius]
    exact_mod_cast h2
  have hz : riemannZeta (2 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2
  have A : LSeries (fun n : ℕ => (μ n : ℂ)) 2 = 1 / riemannZeta 2 := by
    apply (eq_div_iff hz).2
    rw [mul_comm, ← LSeries_one_eq_riemannZeta h2]
    exact LSeries_one_mul_Lseries_moebius h2
  have B : LSeries (LSeries.logMul (fun n : ℕ => (μ n : ℂ))) 2 = deriv riemannZeta 2 / (riemannZeta 2)^2 := by
    have hD1 := (differentiableAt_riemannZeta (show (2 : ℂ) ≠ 1 by norm_num)).hasDerivAt
    have hD2 := LSeries_hasDerivAt hab
    have he : (fun s : ℂ => (1 : ℂ)) =ᶠ[𝓝 (2 : ℂ)] (fun s => riemannZeta s * LSeries (fun n : ℕ => (μ n : ℂ)) s) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with s hs
      simpa only [LSeries_one_eq_riemannZeta hs] using (LSeries_one_mul_Lseries_moebius hs).symm
    have h := ((hD1.mul hD2).congr_of_eventuallyEq he).deriv
    rw [deriv_const, A] at h
    apply (eq_div_iff (pow_ne_zero _ hz)).2
    field_simp [hz] at h
    linear_combination h
  have termA (n : ℕ) :
      LSeries.term (fun n : ℕ => (μ n : ℂ)) 2 n = (((μ n : ℝ) / (n : ℝ)^2 : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst n
      simp
    rw [LSeries.term_of_ne_zero hn, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    rfl
  have termB (n : ℕ) :
      LSeries.term (LSeries.logMul (fun n : ℕ => (μ n : ℂ))) 2 n =
        (((μ n : ℝ) * Real.log (n : ℝ) / (n : ℝ)^2 : ℝ) : ℂ) := by
    by_cases hn : n = 0
    · subst n
      simp
    rw [LSeries.term_of_ne_zero hn, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    simp only [LSeries.logMul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    rw [Complex.ofReal_log (by positivity)]
    simp only [Complex.ofReal_natCast]
    congr 1
    ring
  have ha := (LSeriesSummable_moebius_iff.mpr h2).LSeriesHasSum
  have hb := (LSeriesSummable_logMul_of_lt_re hab).LSeriesHasSum
  rw [A, riemannZeta_two] at ha
  rw [B, riemannZeta_two] at hb
  change HasSum (LSeries.term (fun n : ℕ => (μ n : ℂ)) 2) _ at ha
  change HasSum (LSeries.term (LSeries.logMul (fun n : ℕ => (μ n : ℂ))) 2) _ at hb
  have ha' := Complex.hasSum_re ha
  have hb' := Complex.hasSum_re hb
  simp only [termA, Complex.ofReal_re] at ha'
  simp only [termB, Complex.ofReal_re] at hb'
  have hza : (1 / ((Real.pi : ℂ)^2 / 6)).re = 6 / Real.pi^2 := by
    rw [show ((Real.pi : ℂ)^2 / 6) = ((Real.pi^2 / 6 : ℝ) : ℂ) by push_cast; rfl]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    ring
  have hzb : (deriv riemannZeta 2 / ((Real.pi : ℂ)^2 / 6)^2).re =
      (deriv riemannZeta 2).re / (Real.pi^2 / 6)^2 := by
    rw [show ((Real.pi : ℂ)^2 / 6)^2 = ((((Real.pi^2 / 6)^2 : ℝ)) : ℂ) by push_cast; rfl]
    exact Complex.div_ofReal_re _ _
  rw [hza] at ha'
  rw [hzb] at hb'
  refine ⟨?_, ?_⟩
  · simpa [Nat.cast_add] using (hasSum_nat_add_iff' 1).2 ha'
  · simpa [Nat.cast_add] using (hasSum_nat_add_iff' 1).2 hb'


private theorem nat_div_square_error (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    0 ≤ 1 / (d : ℝ)^2 - (((N / d : ℕ) : ℝ) / (N : ℝ))^2 ∧
      1 / (d : ℝ)^2 - (((N / d : ℕ) : ℝ) / (N : ℝ))^2 ≤ 2 / ((d : ℝ) * N) := by
  let x : ℝ := ((N / d : ℕ) : ℝ) / (N : ℝ)
  let y : ℝ := 1 / (d : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hx : 0 ≤ x := by positivity
  have hy : 0 ≤ y := by positivity
  have hxy : x ≤ y := by
    dsimp [x, y]
    apply (div_le_iff₀ hN').2
    calc
      _ ≤ (N : ℝ) / d := Nat.cast_div_le
      _ = _ := by ring
  have hdiff : y - x ≤ 1 / (N : ℝ) := by
    apply sub_le_iff_le_add.2
    dsimp [x, y]
    rw [← add_div]
    apply (le_div_iff₀ hN').2
    have he : (1 / (d : ℝ)) * (N : ℝ) = (N : ℝ) / d := by ring
    rw [he]
    linarith [nat_div_error N d hd]
  have hb : y^2 - x^2 ≤ 2 / ((d : ℝ) * N) := by
    calc
      _ = (y - x) * (y + x) := by ring
      _ ≤ (1 / (N : ℝ)) * (2 * y) :=
        mul_le_mul hdiff (by linarith) (by linarith) (by positivity)
      _ = _ := by dsimp [y]; ring
  have hEq : y^2 = 1 / (d : ℝ)^2 := by simp [y]
  rw [← hEq]
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2), hb⟩

private theorem log_divisor_bounds (N d : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    0 ≤ Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ) ∧
    Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ) ≤ 1 + Real.log (d : ℝ) ∧
    Real.log (N : ℝ) ≤ ((N : ℝ) / (d : ℝ)) * (1 + Real.log (d : ℝ)) := by
  let q := N / d
  have hq : 0 < q := Nat.div_pos hdN hd
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hd.trans_le hdN
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N d
  have hA : Real.log (q : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hq' hqN
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hNlo : (N : ℝ) / ((q : ℝ)) ≤ 2 * (d : ℝ) := by
    have h : (N : ℝ) < (q : ℝ) * (d : ℝ) + (d : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add (a := N) hd
    apply (div_le_iff₀ hq').2
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hq1) hd'.le]
  have hD : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have hlog : Real.log (N : ℝ) = Real.log ((N : ℝ) / (d : ℝ)) + Real.log (d : ℝ) := by
    rw [Real.log_div hN'.ne' hd'.ne']; ring
  have hy : 1 ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hd').2 (by simpa only [one_mul] using (show (d : ℝ) ≤ N by exact_mod_cast hdN))
  refine ⟨by linarith, ?_, ?_⟩
  · change Real.log (N : ℝ) - Real.log (q : ℝ) ≤ _
    rw [← Real.log_div hN'.ne' hq'.ne']
    calc
      _ ≤ Real.log (2 * (d : ℝ)) := Real.log_le_log (by positivity) hNlo
      _ = Real.log (2 : ℝ) + Real.log (d : ℝ) := Real.log_mul (by norm_num) hd'.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  · rw [hlog]
    have h := Real.log_le_sub_one_of_pos (div_pos hN' hd')
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hy) hD]

private theorem tendsto_nat_div_atTop (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => N / d) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  exact (eventually_ge_atTop (a * d)).mono fun _ h => (Nat.le_div_iff_mul_le hd).2 h

private theorem square_error_log_tendsto (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((((N / d : ℕ) : ℝ) / (N : ℝ))^2 - 1 / (d : ℝ)^2) * Real.log N / 2)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ => (1 / (d : ℝ)) * (Real.log (N : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul (1 / (d : ℝ))
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hb := nat_div_square_error N d hN hd
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hlogN,
    abs_of_nonpos (show (((N / d : ℕ) : ℝ) / (N : ℝ))^2 - 1 / (d : ℝ)^2 ≤ 0 by linarith [hb.1]),
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ (2 / ((d : ℝ) * N)) * Real.log (N : ℝ) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hb.2]) hlogN) (by norm_num)
    _ = _ := by ring

private theorem logNat_sq_summable :
    Summable (fun i : ℕ => Real.log ((i : ℝ) + 1) / ((i : ℝ) + 1)^2) := by
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (2 : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast (show 1 < (2 : ℂ).re by norm_num)
  have h := (LSeriesSummable_logMul_of_lt_re hab).LSeriesHasSum
  change HasSum (LSeries.term (LSeries.logMul (1 : ℕ → ℂ)) 2) _ at h
  have eq (i : ℕ) : (LSeries.term (LSeries.logMul (1 : ℕ → ℂ)) 2 i).re =
      Real.log (i : ℝ) / (i : ℝ)^2 := by
    by_cases hi : i = 0
    · subst i
      simp
    rw [LSeries.term_of_ne_zero hi, show (2 : ℂ) = (↑(2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast]
    simp only [LSeries.logMul, Pi.one_apply, mul_one]
    have he : Complex.log (i : ℂ) = ((Real.log (i : ℝ)) : ℂ) := by
      simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) i)).symm
    rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  have h' := (Complex.hasSum_re h).summable.congr eq
  simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun i : ℕ => Real.log (i : ℝ) / (i : ℝ)^2) 1).2 h'

private noncomputable def weightedDivisorTotal (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (n : ℝ) * (n.divisors.card : ℝ)

private theorem normalized_weighted_split (N d : ℕ) (hdN : d ≤ N) (hd : 0 < d) :
    weightedDivisorTotal (N / d) / (N : ℝ)^2 - Real.log (N : ℝ) / (2 * (d : ℝ)^2) =
      (((N / d : ℕ) : ℝ) / (N : ℝ))^2 *
        (weightedDivisorTotal (N / d) / ((N / d : ℕ) : ℝ)^2 - Real.log ((N / d : ℕ) : ℝ) / 2) +
      (((N / d : ℕ) : ℝ) / (N : ℝ))^2 * (Real.log ((N / d : ℕ) : ℝ) - Real.log (N : ℝ)) / 2 +
      ((((N / d : ℕ) : ℝ) / (N : ℝ))^2 - 1 / (d : ℝ)^2) * Real.log (N : ℝ) / 2 := by
  have hq : 0 < ((N / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hdN hd
  have hN : 0 < (N : ℝ) := by exact_mod_cast hd.trans_le hdN
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  field_simp; ring


private theorem normalized_weighted_bound (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ q : ℕ, |weightedDivisorTotal q / (q : ℝ)^2 - Real.log (q : ℝ) / 2| ≤ B) :
    |weightedDivisorTotal (N / d) / (N : ℝ)^2 - Real.log (N : ℝ) / (2 * (d : ℝ)^2)| ≤
      (B + 2) * (1 + Real.log (d : ℝ)) / (d : ℝ)^2 := by
  let q := N / d
  let P : ℝ := 1 / (d : ℝ)^2
  let A : ℝ := ((q : ℝ) / (N : ℝ))^2
  let logBound : ℝ := 1 + Real.log (d : ℝ)
  let e : ℝ := weightedDivisorTotal q / (q : ℝ)^2 - Real.log (q : ℝ) / 2
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP : 0 ≤ P := by positivity
  have hA : 0 ≤ A := sq_nonneg _
  have hL : 1 ≤ logBound := by
    have h := Real.log_nonneg (show 1 ≤ (d : ℝ) by exact_mod_cast hd)
    dsimp [logBound]
    linarith
  have hL0 : 0 ≤ logBound := by linarith
  have hLn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hB' : 0 ≤ B * P := mul_nonneg hB hP
  have hPL : 0 ≤ P * logBound := mul_nonneg hP hL0
  change |weightedDivisorTotal q / (N : ℝ)^2 - Real.log (N : ℝ) / (2 * (d : ℝ)^2)| ≤ _
  have target_eq : (B + 2) * (1 + Real.log (d : ℝ)) / (d : ℝ)^2 = (B + 2) * (P * logBound) := by
    dsimp [P,logBound]
    ring
  rw [target_eq]
  by_cases hdN : d ≤ N
  · rw [normalized_weighted_split N d hdN hd]
    change |A * e + A * (Real.log (q : ℝ) - Real.log (N : ℝ)) / 2 +
        (A - P) * Real.log (N : ℝ) / 2| ≤ _
    have hE := nat_div_square_error N d hN hd
    change 0 ≤ P - A ∧ P - A ≤ _ at hE
    obtain ⟨h1, h2, h3⟩ := log_divisor_bounds N d hd hdN
    change 0 ≤ Real.log (N : ℝ) - Real.log (q : ℝ) at h1
    change Real.log (N : ℝ) - Real.log (q : ℝ) ≤ logBound at h2
    change Real.log (N : ℝ) ≤ (N : ℝ) / (d : ℝ) * logBound at h3
    have one : |A * e| ≤ P * B := by
      rw [abs_mul, abs_of_nonneg hA]
      exact mul_le_mul (sub_nonneg.mp hE.1) (hb q) (abs_nonneg _) hP
    have two : |A * (Real.log (q : ℝ) - Real.log (N : ℝ)) / 2| ≤ P * logBound / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hA,
        abs_of_nonpos (show Real.log (q : ℝ) - Real.log (N : ℝ) ≤ 0 by linarith),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (sub_nonneg.mp hE.1) (by linarith) (by linarith) hP) (by norm_num)
    have three : |(A - P) * Real.log (N : ℝ) / 2| ≤ P * logBound := by
      rw [abs_div, abs_mul, abs_of_nonneg hLn, abs_of_nonpos (by linarith [hE.1]),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ (2 / ((d : ℝ) * N)) * ((N : ℝ) / (d : ℝ) * logBound) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul (by linarith [hE.2]) h3 hLn (by positivity)) (by norm_num)
        _ = _ := by dsimp [P]; field_simp
    have base : P * B ≤ B * (P * logBound) := by
      have hh := mul_nonneg hB' (sub_nonneg.mpr hL)
      nlinarith only [hh]
    calc
      _ ≤ |A * e| + |A * (Real.log (q : ℝ) - Real.log (N : ℝ)) / 2| +
          |(A - P) * Real.log (N : ℝ) / 2| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ _ := by nlinarith only [one, two, three, base, hPL]
  · have hq : q = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hdN)
    have hlog : Real.log (N : ℝ) ≤ logBound := by
      have h := Real.log_le_log hN' (show (N : ℝ) ≤ d by exact_mod_cast (show N ≤ d by omega))
      dsimp [logBound]
      linarith
    simp only [hq, weightedDivisorTotal, Icc_eq_empty_of_lt Nat.zero_lt_one, sum_empty, zero_div,
      zero_sub, abs_neg]
    rw [abs_of_nonneg (show 0 ≤ Real.log (N : ℝ) / (2 * (d : ℝ)^2) from div_nonneg hLn (by positivity))]
    calc
      _ = P * Real.log (N : ℝ) / 2 := by dsimp [P]; ring
      _ ≤ P * logBound / 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hP) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hB hPL, hPL]

private theorem normalized_weighted_limit (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => weightedDivisorTotal (N / d) / (N : ℝ)^2 -
      Real.log (N : ℝ) / (2 * (d : ℝ)^2)) atTop
      (𝓝 ((Real.eulerMascheroniConstant - 1 / 4 - Real.log (d : ℝ) / 2) / (d : ℝ)^2)) := by
  have ha := (tendsto_nat_div_ratio d hd).pow 2
  have hb := weighted_divisor_limit.comp (tendsto_nat_div_atTop d hd)
  have hlog : Tendsto (fun N : ℕ => Real.log ((N / d : ℕ) : ℝ) - Real.log (N : ℝ))
      atTop (𝓝 (-Real.log (d : ℝ))) := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have h := (Real.continuousAt_log (show 1 / (d : ℝ) ≠ 0 by positivity)).tendsto.comp
      (tendsto_nat_div_ratio d hd)
    have he : Real.log (1 / (d : ℝ)) = -Real.log (d : ℝ) := by simp [one_div]
    change Tendsto _ atTop (𝓝 (Real.log (1 / (d : ℝ)))) at h
    rw [he] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    have hq : 0 < ((N / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hN hd
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hd.trans_le hN
    exact Real.log_div hq.ne' hN'.ne'
  have H := ((ha.mul hb).add ((ha.mul hlog).div_const 2)).add (square_error_log_tendsto d hd)
  have he : (1 / (d : ℝ)) ^ 2 * (Real.eulerMascheroniConstant - 1 / 4) +
      (1 / (d : ℝ)) ^ 2 * -Real.log (d : ℝ) / 2 + 0 =
      (Real.eulerMascheroniConstant - 1 / 4 - Real.log (d : ℝ) / 2) / (d : ℝ)^2 := by ring
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop d] with N hN
  exact (normalized_weighted_split N d hN hd).symm

private theorem gcd_ordinary_limit :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (Nat.gcd n k : ℝ)) / (N : ℝ)^2 -
      (3 / Real.pi^2) * Real.log (N : ℝ)) atTop
      (𝓝 ((3 / Real.pi^2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant -
        6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi^2))) := by
  have hv : Tendsto (fun q : ℕ => |weightedDivisorTotal q / (q : ℝ)^2 - Real.log (q : ℝ) / 2|) atTop
      (𝓝 |Real.eulerMascheroniConstant - 1 / 4|) := weighted_divisor_limit.abs
  obtain ⟨B, hB⟩ := hv.bddAbove_range
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB (Set.mem_range_self 0))
  let f : ℕ → ℕ → ℝ := fun N i =>
    (μ (i + 1) : ℝ) * (weightedDivisorTotal (N / (i + 1)) / (N : ℝ)^2 -
      Real.log (N : ℝ) / (2 * ((i : ℝ) + 1)^2))
  let g : ℕ → ℝ := fun i =>
    (Real.eulerMascheroniConstant - 1 / 4) * ((μ (i + 1) : ℝ) / ((i : ℝ) + 1)^2) -
      (1 / 2) * ((μ (i + 1) : ℝ) * Real.log ((i : ℝ) + 1) / ((i : ℝ) + 1)^2)
  let b : ℕ → ℝ := fun i => (B + 2) * (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1)^2
  have hsum : Summable b := by
    refine ((summable_recip_sq_succ.add logNat_sq_summable).mul_left (B + 2)).congr fun i => ?_
    dsimp [b]
    ring
  have hpoint (i : ℕ) : Tendsto (f · i) atTop (𝓝 (g i)) := by
    have h := (normalized_weighted_limit (i + 1) (by omega)).const_mul ((μ (i + 1) : ℝ))
    have he : (μ (i + 1) : ℝ) *
        ((Real.eulerMascheroniConstant - 1 / 4 - Real.log ((i : ℝ) + 1) / 2) / ((i : ℝ) + 1)^2) =
        g i := by dsimp [g]; ring
    push_cast at h
    rw [he] at h
    exact h
  have hdom : ∀ᶠ N in atTop, ∀ i, ‖f N i‖ ≤ b i := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN i
    have hμ : |(μ (i + 1) : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := i + 1))
    simp only [f, Real.norm_eq_abs, abs_mul, b]
    apply (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans
    rw [one_mul]
    simpa only [Nat.cast_add, Nat.cast_one] using normalized_weighted_bound N (i + 1) hN
      (by omega) B hB' (fun q => hB (Set.mem_range_self q))
  have H := tendsto_tsum_of_dominated_convergence hsum hpoint hdom
  obtain ⟨hsA, hsB⟩ := zeta_moebius_values
  have hg : (∑' i, g i) = (3 / Real.pi^2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant -
        6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi^2) := by
    have h := ((hsA.mul_left (Real.eulerMascheroniConstant - 1 / 4)).sub (hsB.mul_left (1 / 2))).tsum_eq
    change (∑' i, g i) = _ at h
    rw [h]
    field_simp [Real.pi_ne_zero]; ring
  rw [hg] at H
  refine H.congr fun N => ?_
  let v : ℕ → ℝ := fun i => (μ (i + 1) : ℝ) * weightedDivisorTotal (N / (i + 1)) / (N : ℝ)^2
  have hv0 : ∀ i ∉ range N, v i = 0 := by
    intro i hi
    have hi' : N < i + 1 := by simpa [mem_range] using hi
    simp [v, weightedDivisorTotal, Nat.div_eq_of_lt hi']
  have hf : (∑' i, f N i) = ∑' i, (v i - (Real.log (N : ℝ) / 2) *
      ((μ (i + 1) : ℝ) / ((i : ℝ) + 1)^2)) := by
    refine tsum_congr fun i => ?_
    dsimp [f,v]
    field_simp
  rw [hf, (summable_of_ne_finset_zero hv0).tsum_sub (hsA.summable.mul_left _),
    tsum_mul_left, hsA.tsum_eq, tsum_eq_sum hv0]
  change (∑ i ∈ range N, (μ (i + 1) : ℝ) * weightedDivisorTotal (N / (i + 1)) / (N : ℝ)^2) -
    Real.log (N : ℝ) / 2 * (6 / Real.pi^2) = _
  rw [← sum_div, sum_range_succ_shift N (fun d => (μ d : ℝ) * weightedDivisorTotal (N / d)),
    gcd_moebius_summatory]
  dsimp [weightedDivisorTotal]
  ring


theorem OMA.solution : type_of% @OMA.S_oeis_a400361.main := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact fun he => (pow_ne_zero 2 hN' he).elim)]
  have h := (gcd_ordinary_limit.sub gcd_floor_limit).sub_const OMA.S_oeis_a400361.C
  have hc :
      (3 / Real.pi^2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant -
        6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi^2) -
      (Real.pi ^ 2 / 12 + (1 / 2 : ℝ) * ∑' d : ℕ, ((d + 1).totient : ℝ) *
        OMA.S_oeis_a400361.dg (d + 1) / ((d : ℝ) + 1)^2) = OMA.S_oeis_a400361.C := by
    unfold OMA.S_oeis_a400361.C
    ring
  rw [hc, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [OMA.S_oeis_a400361.a, Int.cast_sum, Int.cast_sub, Int.cast_natCast, sum_sub_distrib]
  field_simp; ring

