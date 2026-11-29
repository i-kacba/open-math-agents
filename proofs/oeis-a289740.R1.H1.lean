import OMAReductions.R_oeis_a289740_R1
import Mathlib

/-- No sum of three sixth powers modulo 31 has residue 15. -/
private theorem mod31_missing : ¬ ∃ a b c : ZMod 31, a^6 + b^6 + c^6 = 15 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a289740_R1.H1 := by
  exact ⟨by decide, 15, mod31_missing⟩
