import OMAReductions.R_OeisA87571_conjecture_R1
import Mathlib.Tactic.NormNum.Prime

private theorem a_ne_zero_of_prime {n p : ℕ} (hp : p.Prime)
    (hm : p ∈ (List.range n).map (OeisA87571.concatNum n)) : OeisA87571.a n ≠ 0 := by
  unfold OeisA87571.a
  split
  · next q h =>
    have hq : q.Prime := of_decide_eq_true (List.find?_some (p := fun x => decide (Nat.Prime x)) h)
    exact hq.ne_zero
  · next h => exact False.elim (List.find?_eq_none.mp h p hm (decide_eq_true hp))

set_option maxRecDepth 2048 in
theorem OMA.solution : OMA.R_OeisA87571_conjecture_R1.H1 := by
  intro M hM
  refine ⟨384, by omega, by decide, by decide, by norm_num, ?_⟩
  exact a_ne_zero_of_prime (p := 384383) (by norm_num)
    (List.mem_map.mpr ⟨1, List.mem_range.mpr (by decide), by decide⟩)
