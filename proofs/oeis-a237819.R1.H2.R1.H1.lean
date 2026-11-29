import OMAReductions.R_oeis_a237819_R1_H2_R1

namespace OMA.A237819Intervals

private def Claim (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n - p)).Prime ∧
    (2 * Nat.sqrt (n - p) + 1).Prime

private theorem interval (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h2q : (2 * q + 1).Prime)
    (hl : p + q ^ 2 ≤ n) (hu : n < p + (q + 1) ^ 2) : Claim n := by
  have hpos : 0 < q ^ 2 := pow_pos hq.pos _
  have hle : q ≤ Nat.sqrt (n - p) := Nat.le_sqrt'.mpr (by omega)
  have hlt : Nat.sqrt (n - p) < q + 1 := Nat.sqrt_lt'.mpr (by omega)
  have hs : Nat.sqrt (n - p) = q := by omega
  exact ⟨p, hp, by omega, by simpa only [hs] using hq, by simpa only [hs] using h2q⟩

-- For fixed p and q, the witness p works throughout the interval where sqrt (n - p) = q.
theorem solve : OMA.R_oeis_a237819_R1_H2_R1.H1 := by
  intro n _ hl hu
  by_cases h0 : n ≤ 1062
  · apply interval n 163 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h1 : n ≤ 1110
  · apply interval n 211 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h2 : n ≤ 1168
  · apply interval n 269 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h3 : n ≤ 1216
  · apply interval n 317 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h4 : n ≤ 1272
  · apply interval n 373 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h5 : n ≤ 1330
  · apply interval n 431 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h6 : n ≤ 1386
  · apply interval n 487 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h7 : n ≤ 1440
  · apply interval n 541 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h8 : n ≤ 1498
  · apply interval n 599 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h9 : n ≤ 1552
  · apply interval n 653 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h10 : n ≤ 1608
  · apply interval n 709 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h11 : n ≤ 1660
  · apply interval n 761 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h12 : n ≤ 1710
  · apply interval n 811 29 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h13 : n ≤ 1792
  · apply interval n 29 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h14 : n ≤ 1872
  · apply interval n 109 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h15 : n ≤ 1954
  · apply interval n 191 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h16 : n ≤ 2034
  · apply interval n 271 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h17 : n ≤ 2116
  · apply interval n 353 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h18 : n ≤ 2196
  · apply interval n 433 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h19 : n ≤ 2272
  · apply interval n 509 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h20 : n ≤ 2350
  · apply interval n 587 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h21 : n ≤ 2424
  · apply interval n 661 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h22 : n ≤ 2506
  · apply interval n 743 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h23 : n ≤ 2586
  · apply interval n 823 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h24 : n ≤ 2650
  · apply interval n 887 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h25 : n ≤ 2730
  · apply interval n 967 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h26 : n ≤ 2812
  · apply interval n 1049 41 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h27 : n ≤ 2918
  · apply interval n 3 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h28 : n ≤ 3024
  · apply interval n 109 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h29 : n ≤ 3126
  · apply interval n 211 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h30 : n ≤ 3232
  · apply interval n 317 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h31 : n ≤ 3336
  · apply interval n 421 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h32 : n ≤ 3438
  · apply interval n 523 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h33 : n ≤ 3534
  · apply interval n 619 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h34 : n ≤ 3634
  · apply interval n 719 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h35 : n ≤ 3738
  · apply interval n 823 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h36 : n ≤ 3844
  · apply interval n 929 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h37 : n ≤ 3948
  · apply interval n 1033 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h38 : n ≤ 4044
  · apply interval n 1129 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h39 : n ≤ 4146
  · apply interval n 1231 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h40 : n ≤ 4242
  · apply interval n 1327 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h41 : n ≤ 4348
  · apply interval n 1433 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h42 : n ≤ 4446
  · apply interval n 1531 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h43 : n ≤ 4552
  · apply interval n 1637 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h44 : n ≤ 4656
  · apply interval n 1741 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h45 : n ≤ 4762
  · apply interval n 1847 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h46 : n ≤ 4866
  · apply interval n 1951 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  by_cases h47 : n ≤ 4968
  · apply interval n 2053 53 (by decide +kernel) (by decide) (by decide) <;>
      norm_num <;> omega
  apply interval n 2153 53 (by decide +kernel) (by decide) (by decide) <;>
    norm_num <;> omega

end OMA.A237819Intervals

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R1.H1 :=
  OMA.A237819Intervals.solve
