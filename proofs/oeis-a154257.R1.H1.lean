import OMAReductions.R_oeis_a154257_R1

namespace OMA.A154257Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n

private theorem block5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 20) : Claim n := by
  interval_cases n
  · exact ⟨3, 2, 2, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 4, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 5, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 5, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 5, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 5, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 7, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 7, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 36) : Claim n := by
  interval_cases n
  · exact ⟨3, 5, 7, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 7, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 8, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 5, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 4, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 8, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block37 (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 52) : Claim n := by
  interval_cases n
  · exact ⟨3, 7, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 5, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 4, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 8, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 7, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block53 (n : ℕ) (hl : 53 ≤ n) (hu : n ≤ 68) : Claim n := by
  interval_cases n
  · exact ⟨11, 8, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 8, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 7, 8, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 10, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 10, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 5, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block69 (n : ℕ) (hl : 69 ≤ n) (hu : n ≤ 84) : Claim n := by
  interval_cases n
  · exact ⟨11, 4, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 8, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 8, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 8, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 8, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block85 (n : ℕ) (hl : 85 ≤ n) (hu : n ≤ 100) : Claim n := by
  interval_cases n
  · exact ⟨17, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 8, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 10, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 8, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 7, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 11, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 11, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 11, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 116) : Claim n := by
  interval_cases n
  · exact ⟨7, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 4, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 10, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 10, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block117 (n : ℕ) (hl : 117 ≤ n) (hu : n ≤ 132) : Claim n := by
  interval_cases n
  · exact ⟨7, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 10, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 11, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨61, 10, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 11, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block133 (n : ℕ) (hl : 133 ≤ n) (hu : n ≤ 148) : Claim n := by
  interval_cases n
  · exact ⟨23, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨47, 11, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 11, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block149 (n : ℕ) (hl : 149 ≤ n) (hu : n ≤ 164) : Claim n := by
  interval_cases n
  · exact ⟨5, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 4, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨67, 4, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 180) : Claim n := by
  interval_cases n
  · exact ⟨71, 5, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨59, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨61, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨67, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨89, 2, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 196) : Claim n := by
  interval_cases n
  · exact ⟨3, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨83, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n ≤ 212) : Claim n := by
  interval_cases n
  · exact ⟨19, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨89, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 7, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨59, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨61, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨67, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block213 (n : ℕ) (hl : 213 ≤ n) (hu : n ≤ 228) : Claim n := by
  interval_cases n
  · exact ⟨103, 8, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨67, 4, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨37, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨73, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨71, 5, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨79, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨59, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨47, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨61, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨83, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block229 (n : ℕ) (hl : 229 ≤ n) (hu : n ≤ 244) : Claim n := by
  interval_cases n
  · exact ⟨127, 7, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 10, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨53, 11, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨67, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨89, 10, 11, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨89, 2, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨167, 7, 10, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 11, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 2, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 13, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 4, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 13, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 13, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block245 (n : ℕ) (hl : 245 ≤ n) (hu : n ≤ 260) : Claim n := by
  interval_cases n
  · exact ⟨7, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 4, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 11, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 11, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 276) : Claim n := by
  interval_cases n
  · exact ⟨7, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 11, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 13, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨103, 8, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨5, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 13, 3, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block277 (n : ℕ) (hl : 277 ≤ n) (hu : n ≤ 292) : Claim n := by
  interval_cases n
  · exact ⟨23, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨13, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 5, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨17, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨19, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨41, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨47, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 7, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨23, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨3, 10, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨59, 11, 12, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

private theorem block293 (n : ℕ) (hl : 293 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  · exact ⟨5, 10, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨53, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨7, 10, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨29, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨43, 8, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨31, 13, 9, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨11, 10, 13, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩
  · exact ⟨59, 13, 6, by decide +kernel, by decide, by decide, by decide, Or.inl (by decide +kernel), by decide +kernel⟩

theorem bounded : OMA.R_oeis_a154257_R1.H1 := by
  intro n hi lo
  obtain h5 | h21 | h37 | h53 | h69 | h85 | h101 | h117 | h133 | h149 | h165 | h181 | h197 | h213 | h229 | h245 | h261 | h277 | h293 :
    (5 ≤ n ∧ n ≤ 20) ∨ (21 ≤ n ∧ n ≤ 36) ∨ (37 ≤ n ∧ n ≤ 52) ∨ (53 ≤ n ∧ n ≤ 68) ∨ (69 ≤ n ∧ n ≤ 84) ∨ (85 ≤ n ∧ n ≤ 100) ∨ (101 ≤ n ∧ n ≤ 116) ∨ (117 ≤ n ∧ n ≤ 132) ∨ (133 ≤ n ∧ n ≤ 148) ∨ (149 ≤ n ∧ n ≤ 164) ∨ (165 ≤ n ∧ n ≤ 180) ∨ (181 ≤ n ∧ n ≤ 196) ∨ (197 ≤ n ∧ n ≤ 212) ∨ (213 ≤ n ∧ n ≤ 228) ∨ (229 ≤ n ∧ n ≤ 244) ∨ (245 ≤ n ∧ n ≤ 260) ∨ (261 ≤ n ∧ n ≤ 276) ∨ (277 ≤ n ∧ n ≤ 292) ∨ (293 ≤ n ∧ n ≤ 300) := by omega
  · exact block5 n h5.1 h5.2
  · exact block21 n h21.1 h21.2
  · exact block37 n h37.1 h37.2
  · exact block53 n h53.1 h53.2
  · exact block69 n h69.1 h69.2
  · exact block85 n h85.1 h85.2
  · exact block101 n h101.1 h101.2
  · exact block117 n h117.1 h117.2
  · exact block133 n h133.1 h133.2
  · exact block149 n h149.1 h149.2
  · exact block165 n h165.1 h165.2
  · exact block181 n h181.1 h181.2
  · exact block197 n h197.1 h197.2
  · exact block213 n h213.1 h213.2
  · exact block229 n h229.1 h229.2
  · exact block245 n h245.1 h245.2
  · exact block261 n h261.1 h261.2
  · exact block277 n h277.1 h277.2
  · exact block293 n h293.1 h293.2

end OMA.A154257Certificate

theorem OMA.solution : OMA.R_oeis_a154257_R1.H1 := OMA.A154257Certificate.bounded
