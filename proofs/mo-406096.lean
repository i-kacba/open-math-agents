import OMAStatements.S_mo_406096

open OMA.S_mo_406096

/-- The first two terms of the abundancy sum already make the
multiplicative factor of each iteration at least one. -/
theorem OMA.solution : type_of% @OMA.S_mo_406096.main := by
  intro p hp k hk
  have hinv : 0 ≤ p⁻¹ := inv_nonneg.mpr hp.le
  have hsum : abundance p 1 ≤ abundance p k := by
    unfold abundance
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun j _ _ => pow_nonneg hinv j)
  have hfirst : abundance p 1 = 1 + p⁻¹ := by
    simp [abundance, Finset.sum_range_succ]
  have hpos : 0 < p + 1 := by positivity
  have hbase : 1 ≤ abundance p k * (p / (p + 1)) := by
    calc
      1 = abundance p 1 * (p / (p + 1)) := by
        rw [hfirst]
        field_simp [hp.ne', hpos.ne']
      _ ≤ abundance p k * (p / (p + 1)) :=
        mul_le_mul_of_nonneg_right hsum (div_nonneg hp.le hpos.le)
  refine ⟨?_, by simp [bound]⟩
  intro a b hab
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hab) (by positivity)
