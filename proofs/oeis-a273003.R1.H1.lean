import OMAReductions.R_oeis_a273003_R1

/-- The sixteenth Fibonacci number is 987 and its digits are descending. -/
theorem OMA.solution : OMA.R_oeis_a273003_R1.H1 := by
  change ∃ n : ℕ, Nat.fib n = 987 ∧ OMA.S_oeis_a273003.IsDescendingDigits 987
  refine ⟨16, by decide +kernel, ?_⟩
  unfold OMA.S_oeis_a273003.IsDescendingDigits
  decide +kernel
