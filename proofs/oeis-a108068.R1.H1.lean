import OMAReductions.R_oeis_a108068_R1

open Finset

private theorem factorial_index_lt_seven {n : ℕ} (h : n.factorial ≤ 720) : n < 7 := by
  by_contra! hn
  have hlarge := Nat.factorial_le hn
  norm_num [Nat.factorial] at hlarge
  omega

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108068.a
  have hfilter :
      ((range (720 + 1) ×ˢ range (720 + 1)).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) =
      ((range 7 ×ˢ range 7).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) := by
    ext ⟨m, n⟩
    simp only [mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨_, h⟩
      have hm := Nat.le_mul_of_pos_right m.factorial (Nat.factorial_pos n)
      have hn := Nat.le_mul_of_pos_left n.factorial (Nat.factorial_pos m)
      rw [h] at hm hn
      exact ⟨⟨factorial_index_lt_seven hm, factorial_index_lt_seven hn⟩, h⟩
    · rintro ⟨⟨hm, hn⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  rw [hfilter]
  decide +kernel
