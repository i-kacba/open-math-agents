import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1

open Finset

private theorem growth (j : ℕ) : (j + 2) * 2 ^ j ≤ 2 * 3 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [Nat.succ_eq_add_one, pow_succ]
    have step : (j + 1 + 2) * 2 ≤ (j + 2) * 3 := by omega
    calc
      (j + 1 + 2) * (2 ^ j * 2) = ((j + 1 + 2) * 2) * 2 ^ j := by ring
      _ ≤ ((j + 2) * 3) * 2 ^ j := Nat.mul_le_mul_right _ step
      _ = ((j + 2) * 2 ^ j) * 3 := by ring
      _ ≤ (2 * 3 ^ j) * 3 := Nat.mul_le_mul_right _ ih
      _ = 2 * (3 ^ j * 3) := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1_H3_R1.H1 := by
  intro B Y hB _
  classical
  let S := (Finset.Ioc B Y).filter Nat.Prime
  let R := 2 * S.card
  refine ⟨R, fun T => ?_⟩
  change (∑ p ∈ S, (2 ^ R * (T / p)) / 3 ^ R) ≤ T / B
  have scale : S.card * 2 ^ R ≤ 3 ^ R := by
    refine Nat.le_of_mul_le_mul_left (c := 2) ?_ (by decide)
    calc
      2 * (S.card * 2 ^ R) = R * 2 ^ R := by simp [R, Nat.mul_assoc]
      _ ≤ (R + 2) * 2 ^ R := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * 3 ^ R := growth R
  refine Nat.le_of_mul_le_mul_right (c := 3 ^ R) ?_ (by positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ S, 2 ^ R * (T / B) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpB : B ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      exact (Nat.div_mul_le_self _ _).trans
        (Nat.mul_le_mul_left _ (Nat.div_le_div_left hpB (by omega)))
    _ = S.card * (2 ^ R * (T / B)) := by simp [nsmul_eq_mul]
    _ = (S.card * 2 ^ R) * (T / B) := by rw [Nat.mul_assoc]
    _ ≤ 3 ^ R * (T / B) := Nat.mul_le_mul_right _ scale
    _ = (T / B) * 3 ^ R := Nat.mul_comm _ _
