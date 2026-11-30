import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2.H2 := by
  intro p e hp hp2 hmod he
  obtain ⟨k, rfl⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hmod]
  have hres : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hmod] <;> norm_num
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by
    norm_num
    omega)
