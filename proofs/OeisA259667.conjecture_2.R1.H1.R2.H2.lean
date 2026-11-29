import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2

namespace OMA.A259667TernaryDigits

private def checked (modulus digits : ℕ) (rs : List ℕ) : Bool :=
  rs.all (fun r => (List.range digits).any (fun i => (4 ^ r % modulus) / 3 ^ i % 3 == 2))

private theorem pow_mod (j period modulus : ℕ) (hper : 4 ^ period ≡ 1 [MOD modulus]) :
    4 ^ j ≡ 4 ^ (j % period) [MOD modulus] := by
  have h := (hper.pow (j / period)).mul_right (4 ^ (j % period))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

private theorem digit_mem (n i : ℕ) (h : n / 3 ^ i % 3 = 2) : 2 ∈ Nat.digits 3 n := by
  have hval : (Nat.digits 3 n).getD i 0 = 2 := (Nat.getD_digits n i (by decide)).trans h
  by_cases hi : i < (Nat.digits 3 n).length
  · rw [List.getD_eq_getElem _ _ hi] at hval
    rw [← hval]
    exact List.getElem_mem hi
  · rw [List.getD_eq_getElem?_getD, getElem?_neg (Nat.digits 3 n) i hi] at hval
    simp at hval

private theorem mod_digit (n i : ℕ) (h : i < 6) :
    (n % 729) / 3 ^ i % 3 = n / 3 ^ i % 3 := by
  interval_cases i <;> norm_num <;> omega


private theorem table : checked 729 6 [27, 39, 48, 85, 91, 112, 117, 118, 156, 162, 163, 174, 175, 190, 202, 225] = true := by
  decide +kernel

theorem solve : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H2 := by
  intro j _ _ h
  obtain ⟨i, hi, hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp table _ h)
  have hmod : 4 ^ j % 729 = 4 ^ (j % 243) % 729 :=
    pow_mod j 243 729 (by decide +kernel)
  apply digit_mem (i := i)
  rw [← mod_digit _ _ (List.mem_range.mp hi), hmod]
  exact beq_iff_eq.mp hd

end OMA.A259667TernaryDigits

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H2 :=
  OMA.A259667TernaryDigits.solve
