import OMAReductions.R_oeis_a190786_R1

/-! A prime-power divisor sum is 1 modulo its base prime. Doubling the
claimed equality would give the incompatible residues 2 and 3. -/

open ArithmeticFunction Finset

private theorem geometric_mod (p k : ℕ) :
    (∑ i ∈ range (k+1), p^i) ≡ 1 [MOD p] := by
  induction k with
  | zero => simp [Nat.ModEq.refl]
  | succ k ih =>
    rw [sum_range_succ]
    have hd : p ∣ p^(k+1) := dvd_pow_self p (by omega)
    simpa only [add_zero] using ih.add (Nat.modEq_zero_iff_dvd.mpr hd)

theorem OMA.solution : OMA.R_oeis_a190786_R1.H1 := by
  intro m hm _ _ hpp hs
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff _).mp hpp
  have hwidth : p^k + 1 = 2*m := by omega
  rw [← hpow, sigma_one_apply_prime_pow hp] at hs
  have lhs : 2 * (∑ i ∈ range (k+1), p^i) ≡ 2 [MOD p] := by
    simpa only [mul_one] using (geometric_mod p k).mul_left 2
  have hbase : p^k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p hk.ne')
  have rhs : 3 * (p^k+1) ≡ 3 [MOD p] := by
    simpa only [zero_add, mul_one] using (hbase.add (Nat.ModEq.refl 1)).mul_left 3
  have equal : 2 * (∑ i ∈ range (k+1), p^i) = 3 * (p^k+1) := by
    rw [hs, hwidth]
    omega
  rw [equal] at lhs
  have h : 2 ≡ 3 [MOD p] := lhs.symm.trans rhs
  exact hp.not_dvd_one ((Nat.modEq_iff_dvd' (by decide : (2 : ℕ) ≤ 3)).mp h)
