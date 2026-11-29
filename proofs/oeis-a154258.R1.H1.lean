import OMAReductions.R_oeis_a154258_R1

namespace OMA.A154258Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

-- The certificate records one odd prime and two Fibonacci indices for each n.

private theorem block5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 20) : Claim n := by
  interval_cases n
  · exact ⟨3, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨3, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨5, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨5, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨7, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨7, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨7, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨3, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨11, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨11, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨13, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨13, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨13, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨13, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨17, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨17, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 36) : Claim n := by
  interval_cases n
  · exact ⟨19, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨29, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨29, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨31, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨31, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨31, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨31, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block37 (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 52) : Claim n := by
  interval_cases n
  · exact ⟨31, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨29, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨37, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨37, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨37, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨7, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨41, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨41, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨43, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨43, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨43, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨13, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨47, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨47, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨47, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨43, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block53 (n : ℕ) (hl : 53 ≤ n) (hu : n ≤ 68) : Claim n := by
  interval_cases n
  · exact ⟨47, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨53, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨53, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨53, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨53, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨53, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨59, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨59, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨61, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨61, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨61, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨31, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨61, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨59, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block69 (n : ℕ) (hl : 69 ≤ n) (hu : n ≤ 84) : Claim n := by
  interval_cases n
  · exact ⟨67, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨67, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨67, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨37, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨71, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨71, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨43, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨71, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block85 (n : ℕ) (hl : 85 ≤ n) (hu : n ≤ 100) : Claim n := by
  interval_cases n
  · exact ⟨83, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨83, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨83, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨83, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨83, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨59, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨61, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨83, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨97, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨97, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block101 (n : ℕ) (hl : 101 ≤ n) (hu : n ≤ 116) : Claim n := by
  interval_cases n
  · exact ⟨97, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨67, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨101, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨101, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨107, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨107, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block117 (n : ℕ) (hl : 117 ≤ n) (hu : n ≤ 132) : Claim n := by
  interval_cases n
  · exact ⟨113, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨107, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨89, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 7, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨113, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 8, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨127, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨127, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨127, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨97, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block133 (n : ℕ) (hl : 133 ≤ n) (hu : n ≤ 148) : Claim n := by
  interval_cases n
  · exact ⟨131, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨131, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨131, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨127, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨131, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨103, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨137, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨137, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨109, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨137, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨137, 2, 4, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block149 (n : ℕ) (hl : 149 ≤ n) (hu : n ≤ 164) : Claim n := by
  interval_cases n
  · exact ⟨127, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨5, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨149, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨149, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨151, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨151, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨151, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨11, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨151, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨149, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨157, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨157, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨157, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨127, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨157, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨19, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block165 (n : ℕ) (hl : 165 ≤ n) (hu : n ≤ 180) : Claim n := by
  interval_cases n
  · exact ⟨163, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨163, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨163, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨23, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨163, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨139, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨173, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block181 (n : ℕ) (hl : 181 ≤ n) (hu : n ≤ 196) : Claim n := by
  interval_cases n
  · exact ⟨179, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨179, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨151, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨179, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨101, 11, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨157, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨191, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨191, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨193, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨193, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n ≤ 212) : Claim n := by
  interval_cases n
  · exact ⟨193, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨163, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨59, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨193, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 2, 4, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨193, 7, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨67, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block213 (n : ℕ) (hl : 213 ≤ n) (hu : n ≤ 228) : Claim n := by
  interval_cases n
  · exact ⟨211, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨211, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨211, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨181, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨211, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨73, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨211, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨197, 8, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨167, 10, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨79, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨223, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨223, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨223, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨193, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block229 (n : ℕ) (hl : 229 ≤ n) (hu : n ≤ 244) : Claim n := by
  interval_cases n
  · exact ⟨227, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨227, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨199, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨239, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨239, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨241, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨241, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block245 (n : ℕ) (hl : 245 ≤ n) (hu : n ≤ 260) : Claim n := by
  interval_cases n
  · exact ⟨241, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨211, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨241, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨239, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨227, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨241, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨107, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨251, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨251, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨251, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨251, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨251, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨223, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨257, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨257, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block261 (n : ℕ) (hl : 261 ≤ n) (hu : n ≤ 276) : Claim n := by
  interval_cases n
  · exact ⟨257, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨227, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨257, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨229, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨233, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨269, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨269, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨271, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨271, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨271, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨241, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block277 (n : ℕ) (hl : 277 ≤ n) (hu : n ≤ 292) : Claim n := by
  interval_cases n
  · exact ⟨271, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨269, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨277, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨277, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨277, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨137, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨281, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨281, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 2, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨281, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨277, 7, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨283, 6, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

private theorem block293 (n : ℕ) (hl : 293 ≤ n) (hu : n ≤ 300) : Claim n := by
  interval_cases n
  · exact ⟨271, 8, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨149, 12, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨293, 2, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨293, 3, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨293, 4, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨263, 9, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨293, 5, 2, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨293, 4, 3, by decide +kernel, by decide, by decide, by decide,
      by decide +kernel, by decide +kernel⟩

theorem solve : OMA.R_oeis_a154258_R1.H1 := by
  intro n hn hlo
  by_cases h5 : n ≤ 20
  · exact block5 n (by omega) h5
  by_cases h21 : n ≤ 36
  · exact block21 n (by omega) h21
  by_cases h37 : n ≤ 52
  · exact block37 n (by omega) h37
  by_cases h53 : n ≤ 68
  · exact block53 n (by omega) h53
  by_cases h69 : n ≤ 84
  · exact block69 n (by omega) h69
  by_cases h85 : n ≤ 100
  · exact block85 n (by omega) h85
  by_cases h101 : n ≤ 116
  · exact block101 n (by omega) h101
  by_cases h117 : n ≤ 132
  · exact block117 n (by omega) h117
  by_cases h133 : n ≤ 148
  · exact block133 n (by omega) h133
  by_cases h149 : n ≤ 164
  · exact block149 n (by omega) h149
  by_cases h165 : n ≤ 180
  · exact block165 n (by omega) h165
  by_cases h181 : n ≤ 196
  · exact block181 n (by omega) h181
  by_cases h197 : n ≤ 212
  · exact block197 n (by omega) h197
  by_cases h213 : n ≤ 228
  · exact block213 n (by omega) h213
  by_cases h229 : n ≤ 244
  · exact block229 n (by omega) h229
  by_cases h245 : n ≤ 260
  · exact block245 n (by omega) h245
  by_cases h261 : n ≤ 276
  · exact block261 n (by omega) h261
  by_cases h277 : n ≤ 292
  · exact block277 n (by omega) h277
  exact block293 n (by omega) hn

end OMA.A154258Certificate

theorem OMA.solution : OMA.R_oeis_a154258_R1.H1 :=
  OMA.A154258Certificate.solve
