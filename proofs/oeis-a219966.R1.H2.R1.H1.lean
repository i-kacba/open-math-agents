import OMAReductions.R_oeis_a219966_R1_H2_R1

namespace OMA.A219966Window

-- Numbers above the square-root bound are prime if coprime to its factorial.
private def divisorProduct : ℕ := 11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000

private theorem factorial_eq : Nat.factorial 70 = divisorProduct := by
  rw [Nat.factorial_eq_factorialBinarySplitting] <;> decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 70 then decide p.Prime else decide (p ≤ 5000 ∧ p.gcd divisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    rw [← factorial_eq] at hgcd
    by_contra hnp
    have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp hgcd
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hlarge : 71 ^ 2 ≤ p.minFac ^ 2 :=
      Nat.pow_le_pow_left (show 71 ≤ p.minFac by omega) 2
    norm_num at hlarge
    omega

private def Claim (n : ℕ) : Prop :=
  ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (q + 6).Prime

private def check (n q : ℕ) : Bool :=
  let p := n - (q + n % 2 * q)
  decide (p + q + (n % 2) * q = n ∧ 2 * q ≤ n) &&
    primeCheck p && primeCheck q && primeCheck (q + 6)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hsum, hq⟩, hp⟩, hqprime⟩, hq6⟩ := h
  exact ⟨_, q, hsum, hq, primeSound hp, primeSound hqprime, primeSound hq6⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records a witness for the corresponding integer in its block.

private theorem block1012 : checkBlock 1012 [
    41, 11, 5, 31, 7, 13, 5, 5, 7, 37, 13, 5, 5, 17, 5, 7,
    7, 5, 11, 5, 11, 7, 13, 7, 5, 23, 5, 13, 7, 5, 11, 5,
    5, 7, 7, 7, 17, 5, 11, 37, 13, 7, 5, 11, 5, 13, 7, 5] = true := by
  decide +kernel

private theorem block1060 : checkBlock 1060 [
    11, 5, 11, 7, 13, 7, 5, 17, 5, 61, 7, 5, 11, 5, 5, 7,
    7, 7, 17, 5, 11, 31, 13, 7, 23, 11, 17, 13, 37, 13, 41, 11,
    5, 31, 7, 13, 5, 5, 5, 61, 7, 5, 5, 5, 7, 7, 13, 5] = true := by
  decide +kernel

private theorem block1108 : checkBlock 1108 [
    5, 11, 7, 7, 61, 5, 5, 11, 7, 7, 31, 5, 11, 17, 5, 7,
    7, 11, 17, 5, 5, 13, 7, 7, 23, 5, 5, 13, 7, 7, 41, 5,
    11, 61, 13, 7, 41, 11, 17, 67, 31, 13, 41, 11, 23, 31, 31, 13] = true := by
  decide +kernel

private theorem block1156 : checkBlock 1156 [
    5, 17, 5, 31, 7, 5, 11, 5, 11, 7, 13, 7, 5, 23, 7, 31,
    103, 5, 11, 11, 5, 7, 7, 13, 17, 5, 11, 37, 13, 7, 5, 17,
    7, 13, 37, 5, 5, 11, 7, 7, 67, 5, 5, 23, 7, 7, 31, 5] = true := by
  decide +kernel

private theorem block1204 : checkBlock 1204 [
    11, 17, 5, 7, 7, 11, 17, 5, 11, 13, 13, 7, 23, 23, 5, 13,
    7, 17, 5, 5, 7, 31, 13, 5, 5, 53, 7, 7, 31, 5, 5, 11,
    5, 7, 7, 5, 11, 5, 5, 7, 7, 7, 17, 5, 11, 13, 13, 7] = true := by
  decide +kernel

private theorem block1252 : checkBlock 1252 [
    23, 11, 5, 13, 7, 13, 41, 5, 11, 37, 13, 7, 5, 17, 7, 37,
    31, 5, 11, 11, 13, 7, 37, 13, 17, 23, 41, 31, 31, 11, 5, 17,
    5, 13, 7, 5, 5, 5, 7, 7, 13, 5, 5, 23, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block1300 : checkBlock 1300 [
    11, 5, 5, 7, 7, 7, 5, 5, 5, 13, 7, 5, 5, 5, 7, 7,
    13, 5, 11, 11, 13, 7, 31, 11, 5, 11, 5, 13, 7, 5, 11, 5,
    5, 7, 7, 7, 17, 5, 11, 31, 13, 7, 23, 11, 17, 13, 67, 13] = true := by
  decide +kernel

private theorem block1348 : checkBlock 1348 [
    41, 11, 23, 31, 31, 13, 47, 17, 37, 37, 31, 31, 41, 17, 41, 31,
    37, 23, 5, 23, 7, 31, 67, 5, 5, 23, 7, 7, 73, 5, 5, 41,
    7, 7, 61, 5, 11, 41, 5, 7, 7, 11, 17, 5, 11, 13, 13, 7] = true := by
  decide +kernel

private theorem block1396 : checkBlock 1396 [
    23, 47, 17, 13, 73, 17, 41, 11, 5, 61, 7, 13, 41, 5, 11, 61,
    13, 7, 5, 17, 7, 67, 37, 5, 11, 11, 13, 7, 97, 13, 17, 23,
    5, 31, 7, 11, 5, 5, 5, 13, 7, 5, 5, 5, 7, 7, 13, 5] = true := by
  decide +kernel

private theorem block1444 : checkBlock 1444 [
    5, 11, 7, 7, 67, 5, 11, 11, 5, 7, 7, 11, 5, 5, 5, 13,
    7, 5, 11, 5, 5, 7, 7, 7, 17, 5, 11, 31, 13, 7, 23, 11,
    5, 13, 7, 13, 41, 5, 11, 37, 13, 7, 5, 17, 5, 31, 7, 5] = true := by
  decide +kernel

private theorem block1492 : checkBlock 1492 [
    5, 5, 5, 7, 7, 5, 5, 5, 7, 7, 13, 5, 5, 11, 7, 7,
    37, 5, 11, 11, 13, 7, 31, 11, 5, 17, 7, 13, 31, 5, 11, 17,
    13, 7, 37, 17, 5, 23, 7, 61, 61, 5, 11, 23, 5, 7, 7, 23] = true := by
  decide +kernel

private theorem block1540 : checkBlock 1540 [
    17, 5, 11, 31, 13, 7, 23, 47, 5, 13, 7, 31, 41, 5, 5, 31,
    7, 7, 5, 5, 7, 31, 13, 5, 5, 11, 7, 7, 37, 5, 11, 11,
    5, 7, 7, 11, 5, 5, 7, 13, 13, 5, 11, 17, 5, 7, 7, 17] = true := by
  decide +kernel

private theorem block1588 : checkBlock 1588 [
    5, 5, 7, 151, 13, 5, 11, 23, 13, 7, 31, 23, 17, 11, 5, 61,
    7, 11, 5, 5, 7, 13, 13, 5, 5, 17, 5, 7, 7, 5, 5, 5,
    7, 7, 13, 5, 5, 23, 5, 7, 7, 5, 11, 5, 5, 7, 7, 7] = true := by
  decide +kernel

private theorem block1636 : checkBlock 1636 [
    17, 5, 11, 13, 13, 7, 5, 11, 7, 13, 37, 5, 11, 11, 13, 7,
    31, 13, 17, 17, 37, 37, 31, 11, 23, 17, 5, 13, 7, 23, 47, 5,
    5, 31, 7, 7, 5, 5, 5, 31, 7, 5, 11, 5, 11, 7, 13, 7] = true := by
  decide +kernel

private theorem block1684 : checkBlock 1684 [
    17, 11, 17, 37, 31, 11, 23, 11, 23, 13, 31, 13, 83, 17, 5, 31,
    7, 17, 5, 5, 5, 61, 7, 5, 11, 5, 11, 7, 13, 7, 5, 11,
    7, 67, 61, 5, 11, 11, 13, 7, 31, 13, 5, 17, 5, 31, 7, 5] = true := by
  decide +kernel

private theorem block1732 : checkBlock 1732 [
    11, 5, 11, 7, 13, 7, 5, 23, 7, 37, 73, 5, 11, 11, 5, 7,
    7, 13, 17, 5, 5, 67, 7, 7, 23, 5, 5, 13, 7, 7, 41, 5,
    5, 73, 7, 7, 47, 5, 11, 31, 13, 7, 41, 11, 17, 97, 31, 13] = true := by
  decide +kernel

private theorem block1780 : checkBlock 1780 [
    47, 11, 5, 31, 7, 13, 53, 5, 5, 61, 7, 7, 5, 5, 5, 31,
    7, 5, 11, 5, 11, 7, 13, 7, 17, 11, 5, 37, 7, 11, 23, 5,
    11, 13, 13, 7, 5, 17, 7, 61, 31, 5, 11, 11, 13, 7, 37, 13] = true := by
  decide +kernel

private theorem block1828 : checkBlock 1828 [
    5, 23, 7, 61, 31, 5, 11, 17, 5, 7, 7, 31, 17, 5, 11, 61,
    13, 7, 23, 23, 17, 13, 61, 31, 5, 11, 7, 61, 67, 5, 11, 41,
    13, 7, 31, 31, 17, 17, 5, 67, 7, 11, 23, 5, 5, 13, 7, 7] = true := by
  decide +kernel

private theorem block1876 : checkBlock 1876 [
    5, 5, 5, 73, 7, 5, 5, 5, 5, 7, 7, 5, 11, 5, 11, 7,
    13, 7, 5, 11, 7, 13, 31, 5, 11, 11, 13, 7, 31, 13, 5, 17,
    7, 31, 31, 5, 5, 17, 7, 7, 37, 5, 5, 23, 7, 7, 61, 5] = true := by
  decide +kernel

private theorem block1924 : checkBlock 1924 [
    11, 23, 13, 7, 61, 11, 17, 131, 31, 13, 61, 11, 5, 53, 5, 13,
    7, 5, 11, 5, 11, 7, 13, 7, 17, 41, 17, 31, 73, 11, 5, 11,
    5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 17, 17, 17, 31, 37, 11] = true := by
  decide +kernel

private theorem block1972 : checkBlock 1972 [
    23, 11, 23, 13, 97, 13, 5, 23, 7, 37, 31, 5, 5, 17, 7, 7,
    37, 5, 11, 101, 5, 7, 7, 11, 17, 5, 5, 13, 7, 7, 5, 5,
    5, 13, 7, 5, 5, 5, 7, 7, 13, 5, 11, 11, 5, 7, 7, 11] = true := by
  decide +kernel

private theorem block2020 : checkBlock 2020 [
    17, 5, 5, 13, 7, 7, 23, 5, 11, 13, 13, 7, 5, 11, 5, 31,
    7, 5, 11, 5, 11, 7, 13, 7, 5, 17, 7, 37, 31, 5, 11, 11,
    13, 7, 37, 13, 17, 23, 5, 31, 7, 11, 23, 5, 11, 13, 13, 7] = true := by
  decide +kernel

private theorem block2068 : checkBlock 2068 [
    5, 41, 7, 37, 61, 5, 5, 11, 7, 7, 61, 5, 11, 41, 13, 7,
    31, 11, 5, 17, 5, 13, 7, 5, 5, 5, 5, 7, 7, 5, 11, 5,
    11, 7, 13, 7, 5, 11, 7, 13, 97, 5, 11, 11, 13, 7, 31, 13] = true := by
  decide +kernel

private theorem block2116 : checkBlock 2116 [
    5, 17, 5, 61, 7, 5, 11, 5, 11, 7, 13, 7, 17, 23, 17, 31,
    103, 11, 5, 11, 5, 13, 7, 5, 11, 5, 5, 7, 7, 7, 5, 5,
    5, 31, 7, 5, 11, 5, 11, 7, 13, 7, 5, 11, 7, 31, 31, 5] = true := by
  decide +kernel

private theorem block2164 : checkBlock 2164 [
    11, 11, 5, 7, 7, 13, 17, 5, 11, 31, 13, 7, 23, 17, 17, 13,
    37, 41, 41, 11, 5, 37, 7, 13, 47, 5, 11, 31, 13, 7, 41, 17,
    17, 67, 37, 23, 47, 11, 23, 31, 61, 13, 53, 23, 5, 61, 7, 37] = true := by
  decide +kernel

private theorem block2212 : checkBlock 2212 [
    5, 5, 7, 31, 13, 5, 5, 41, 7, 7, 61, 5, 11, 11, 5, 7,
    7, 11, 17, 5, 11, 13, 13, 7, 23, 17, 17, 13, 37, 17, 5, 11,
    5, 67, 7, 5, 5, 5, 7, 7, 13, 5, 11, 17, 5, 7, 7, 11] = true := by
  decide +kernel

private theorem block2260 : checkBlock 2260 [
    17, 5, 11, 13, 13, 7, 23, 23, 17, 13, 31, 17, 5, 11, 5, 31,
    7, 5, 5, 5, 7, 7, 13, 5, 11, 17, 5, 7, 7, 11, 17, 5,
    5, 13, 7, 7, 23, 5, 5, 13, 7, 7, 5, 5, 7, 31, 13, 5] = true := by
  decide +kernel

private theorem block2308 : checkBlock 2308 [
    11, 11, 13, 7, 31, 13, 5, 11, 5, 37, 7, 5, 11, 5, 11, 7,
    13, 7, 17, 17, 17, 31, 37, 11, 23, 11, 23, 13, 67, 13, 5, 23,
    7, 37, 31, 5, 5, 17, 5, 7, 7, 5, 11, 5, 5, 7, 7, 7] = true := by
  decide +kernel

private theorem block2356 : checkBlock 2356 [
    5, 5, 7, 13, 13, 5, 5, 11, 7, 7, 73, 5, 11, 11, 13, 7,
    31, 11, 17, 17, 5, 13, 7, 11, 23, 5, 5, 13, 7, 7, 5, 5,
    5, 61, 7, 5, 11, 5, 5, 7, 7, 7, 5, 5, 7, 31, 13, 5] = true := by
  decide +kernel

private theorem block2404 : checkBlock 2404 [
    5, 11, 7, 7, 31, 5, 11, 11, 13, 7, 31, 11, 5, 17, 7, 13,
    31, 5, 5, 17, 7, 7, 37, 5, 5, 23, 7, 7, 61, 5, 11, 23,
    13, 7, 61, 11, 17, 47, 5, 13, 7, 11, 5, 5, 7, 13, 13, 5] = true := by
  decide +kernel

private theorem block2452 : checkBlock 2452 [
    5, 41, 7, 7, 67, 5, 11, 11, 13, 7, 73, 11, 5, 41, 7, 13,
    31, 5, 11, 17, 5, 7, 7, 17, 17, 5, 5, 31, 7, 7, 5, 5,
    7, 13, 13, 5, 11, 11, 13, 7, 103, 13, 17, 11, 23, 37, 31, 11] = true := by
  decide +kernel

private theorem block2500 : checkBlock 2500 [
    23, 17, 61, 13, 31, 23, 47, 17, 5, 31, 7, 17, 53, 5, 11, 37,
    13, 7, 41, 23, 17, 31, 151, 23, 47, 11, 5, 67, 7, 13, 53, 5,
    11, 37, 13, 7, 5, 17, 7, 31, 37, 5, 11, 11, 5, 7, 7, 13] = true := by
  decide +kernel

private theorem block2548 : checkBlock 2548 [
    5, 5, 7, 37, 13, 5, 5, 17, 5, 7, 7, 5, 11, 5, 5, 7,
    7, 7, 17, 5, 11, 13, 13, 7, 23, 11, 17, 13, 37, 13, 47, 11,
    23, 61, 31, 13, 5, 17, 7, 73, 31, 5, 11, 17, 13, 7, 37, 23] = true := by
  decide +kernel

private theorem block2596 : checkBlock 2596 [
    5, 23, 5, 61, 7, 5, 11, 5, 11, 7, 13, 7, 17, 53, 17, 31,
    61, 11, 5, 11, 7, 13, 61, 5, 11, 41, 5, 7, 7, 17, 5, 5,
    7, 103, 13, 5, 11, 41, 13, 7, 97, 23, 5, 11, 7, 31, 103, 5] = true := by
  decide +kernel

private theorem block2644 : checkBlock 2644 [
    11, 47, 13, 7, 31, 53, 17, 17, 5, 31, 7, 11, 23, 5, 11, 13,
    13, 7, 5, 23, 5, 37, 7, 5, 5, 5, 7, 7, 13, 5, 11, 41,
    5, 7, 7, 11, 17, 5, 5, 13, 7, 7, 23, 5, 5, 13, 7, 7] = true := by
  decide +kernel

private theorem block2692 : checkBlock 2692 [
    5, 5, 5, 31, 7, 5, 5, 5, 7, 7, 13, 5, 5, 11, 7, 7,
    31, 5, 11, 11, 5, 7, 7, 11, 5, 5, 5, 13, 7, 5, 11, 5,
    5, 7, 7, 7, 17, 5, 11, 37, 13, 7, 5, 11, 5, 13, 7, 5] = true := by
  decide +kernel

private theorem block2740 : checkBlock 2740 [
    11, 5, 11, 7, 13, 7, 5, 17, 7, 31, 31, 5, 11, 11, 5, 7,
    7, 13, 5, 5, 7, 31, 13, 5, 11, 17, 13, 7, 37, 31, 17, 11,
    5, 31, 7, 11, 23, 5, 11, 13, 13, 7, 5, 17, 7, 37, 37, 5] = true := by
  decide +kernel

private theorem block2788 : checkBlock 2788 [
    11, 11, 13, 7, 61, 13, 5, 23, 5, 67, 7, 5, 11, 5, 5, 7,
    7, 7, 5, 5, 5, 61, 7, 5, 11, 5, 11, 7, 13, 7, 17, 11,
    17, 61, 31, 11, 5, 11, 7, 13, 31, 5, 11, 17, 13, 7, 31, 17] = true := by
  decide +kernel

private theorem block2836 : checkBlock 2836 [
    17, 17, 5, 31, 7, 11, 5, 5, 7, 13, 13, 5, 5, 23, 7, 7,
    61, 5, 11, 11, 5, 7, 7, 11, 17, 5, 5, 13, 7, 7, 5, 5,
    7, 13, 13, 5, 11, 11, 13, 7, 73, 13, 17, 11, 23, 31, 31, 11] = true := by
  decide +kernel

private theorem block2884 : checkBlock 2884 [
    5, 17, 7, 13, 31, 5, 11, 17, 5, 7, 7, 17, 17, 5, 11, 31,
    13, 7, 5, 23, 7, 13, 73, 5, 5, 11, 7, 7, 61, 5, 5, 41,
    7, 7, 31, 5, 11, 17, 5, 7, 7, 11, 17, 5, 11, 13, 13, 7] = true := by
  decide +kernel

private theorem block2932 : checkBlock 2932 [
    5, 23, 7, 13, 103, 5, 11, 11, 13, 7, 151, 13, 5, 47, 7, 73,
    31, 5, 11, 17, 13, 7, 37, 23, 17, 53, 5, 31, 7, 11, 5, 5,
    7, 13, 13, 5, 5, 41, 7, 7, 223, 5, 5, 11, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block2980 : checkBlock 2980 [
    11, 5, 11, 7, 13, 7, 17, 17, 17, 13, 37, 11, 23, 11, 23, 13,
    193, 13, 41, 23, 31, 31, 31, 17, 5, 17, 5, 73, 7, 5, 11, 5,
    11, 7, 13, 7, 5, 23, 7, 31, 67, 5, 11, 11, 5, 7, 7, 13] = true := by
  decide +kernel

private theorem block3028 : checkBlock 3028 [
    5, 5, 7, 31, 13, 5, 11, 17, 13, 7, 37, 41, 17, 11, 5, 37,
    7, 11, 5, 5, 7, 13, 13, 5, 11, 17, 5, 7, 7, 17, 17, 5,
    11, 31, 13, 7, 23, 23, 5, 13, 7, 23, 47, 5, 5, 31, 7, 7] = true := by
  decide +kernel

private theorem block3076 : checkBlock 3076 [
    53, 5, 11, 61, 13, 7, 41, 11, 5, 31, 7, 13, 5, 5, 7, 61,
    13, 5, 5, 17, 7, 7, 31, 5, 11, 11, 13, 7, 37, 11, 17, 23,
    41, 13, 31, 11, 23, 17, 5, 13, 7, 17, 107, 5, 11, 61, 13, 7] = true := by
  decide +kernel

private theorem block3124 : checkBlock 3124 [
    5, 23, 5, 193, 7, 5, 11, 5, 11, 7, 13, 7, 17, 83, 17, 151,
    31, 11, 5, 11, 7, 13, 37, 5, 11, 41, 13, 7, 31, 17, 17, 17,
    37, 37, 37, 11, 23, 41, 41, 13, 97, 23, 47, 23, 5, 73, 7, 17] = true := by
  decide +kernel

private theorem block3172 : checkBlock 3172 [
    5, 5, 5, 67, 7, 5, 11, 5, 11, 7, 13, 7, 17, 11, 5, 73,
    7, 11, 23, 5, 5, 13, 7, 7, 5, 5, 7, 31, 13, 5, 11, 11,
    13, 7, 37, 13, 5, 11, 7, 37, 31, 5, 5, 17, 7, 7, 31, 5] = true := by
  decide +kernel

private theorem block3220 : checkBlock 3220 [
    11, 17, 5, 7, 7, 11, 5, 5, 7, 13, 13, 5, 11, 23, 5, 7,
    7, 17, 17, 5, 11, 37, 13, 7, 23, 41, 17, 13, 31, 23, 41, 11,
    23, 31, 37, 13, 5, 47, 5, 61, 7, 5, 5, 5, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block3268 : checkBlock 3268 [
    11, 5, 11, 7, 13, 7, 17, 11, 5, 13, 7, 11, 23, 5, 11, 13,
    13, 7, 83, 17, 17, 61, 31, 17, 41, 11, 23, 37, 37, 13, 41, 23,
    41, 67, 31, 23, 5, 17, 5, 223, 7, 5, 11, 5, 5, 7, 7, 7] = true := by
  decide +kernel

private theorem block3316 : checkBlock 3316 [
    17, 5, 5, 31, 7, 7, 23, 5, 5, 13, 7, 7, 5, 5, 7, 37,
    13, 5, 5, 11, 5, 7, 7, 5, 11, 5, 11, 7, 13, 7, 17, 17,
    5, 13, 7, 11, 5, 5, 7, 13, 13, 5, 11, 23, 13, 7, 31, 17] = true := by
  decide +kernel

private theorem block3364 : checkBlock 3364 [
    5, 11, 5, 73, 7, 5, 11, 5, 11, 7, 13, 7, 5, 17, 5, 61,
    7, 5, 11, 5, 11, 7, 13, 7, 17, 23, 17, 31, 31, 11, 5, 11,
    5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 17, 17, 17, 31, 37, 11] = true := by
  decide +kernel

private theorem block3412 : checkBlock 3412 [
    5, 11, 7, 13, 73, 5, 5, 23, 7, 7, 31, 5, 11, 17, 13, 7,
    37, 11, 17, 101, 41, 13, 61, 11, 23, 23, 5, 13, 7, 17, 53, 5,
    11, 37, 13, 7, 41, 53, 17, 31, 61, 23, 5, 11, 7, 67, 67, 5] = true := by
  decide +kernel

private theorem block3460 : checkBlock 3460 [
    11, 101, 5, 7, 7, 37, 5, 5, 5, 31, 7, 5, 5, 5, 5, 7,
    7, 5, 11, 5, 11, 7, 13, 7, 17, 11, 17, 13, 31, 11, 23, 11,
    23, 13, 31, 13, 5, 17, 7, 271, 31, 5, 11, 17, 5, 7, 7, 23] = true := by
  decide +kernel

private theorem block3508 : checkBlock 3508 [
    17, 5, 11, 31, 13, 7, 23, 23, 5, 13, 7, 31, 53, 5, 5, 31,
    7, 7, 167, 5, 11, 31, 13, 7, 5, 11, 5, 37, 7, 5, 5, 5,
    7, 7, 13, 5, 5, 17, 5, 7, 7, 5, 11, 5, 5, 7, 7, 7] = true := by
  decide +kernel

private theorem block3556 : checkBlock 3556 [
    17, 5, 11, 13, 13, 7, 5, 11, 5, 13, 7, 5, 11, 5, 11, 7,
    13, 7, 17, 17, 5, 103, 7, 11, 23, 5, 11, 13, 13, 7, 5, 23,
    5, 31, 7, 5, 11, 5, 11, 7, 13, 7, 5, 41, 7, 31, 31, 5] = true := by
  decide +kernel

private theorem block3604 : checkBlock 3604 [
    11, 11, 13, 7, 37, 13, 17, 41, 5, 37, 7, 11, 23, 5, 5, 13,
    7, 7, 5, 5, 7, 67, 13, 5, 5, 11, 7, 7, 61, 5, 11, 11,
    5, 7, 7, 11, 17, 5, 5, 13, 7, 7, 23, 5, 5, 13, 7, 7] = true := by
  decide +kernel

private theorem block3652 : checkBlock 3652 [
    191, 5, 11, 31, 13, 7, 41, 11, 17, 61, 31, 13, 5, 11, 7, 37,
    31, 5, 11, 17, 13, 7, 31, 31, 5, 17, 5, 31, 7, 5, 5, 5,
    7, 7, 13, 5, 11, 23, 13, 7, 61, 11, 17, 11, 5, 13, 7, 11] = true := by
  decide +kernel

private theorem block3700 : checkBlock 3700 [
    23, 5, 5, 13, 7, 7, 5, 5, 7, 151, 13, 5, 11, 11, 5, 7,
    7, 13, 17, 5, 11, 31, 13, 7, 5, 17, 7, 13, 31, 5, 11, 11,
    5, 7, 7, 13, 17, 5, 5, 31, 7, 7, 23, 5, 5, 13, 7, 7] = true := by
  decide +kernel

private theorem block3748 : checkBlock 3748 [
    47, 5, 11, 37, 13, 7, 53, 11, 17, 67, 31, 13, 41, 11, 23, 31,
    31, 13, 5, 17, 7, 73, 31, 5, 5, 17, 5, 7, 7, 5, 11, 5,
    11, 7, 13, 7, 5, 23, 7, 13, 61, 5, 11, 11, 13, 7, 61, 13] = true := by
  decide +kernel

private theorem block3796 : checkBlock 3796 [
    17, 53, 5, 61, 7, 11, 5, 5, 7, 13, 13, 5, 5, 41, 7, 7,
    73, 5, 11, 11, 13, 7, 271, 11, 17, 41, 53, 13, 31, 11, 5, 17,
    5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 5, 23, 7, 31, 73, 5] = true := by
  decide +kernel

private theorem block3844 : checkBlock 3844 [
    11, 11, 13, 7, 151, 13, 17, 41, 5, 37, 7, 11, 5, 5, 5, 13,
    7, 5, 11, 5, 11, 7, 13, 7, 5, 11, 7, 37, 103, 5, 11, 11,
    13, 7, 31, 13, 17, 17, 5, 31, 7, 11, 5, 5, 7, 13, 13, 5] = true := by
  decide +kernel

private theorem block3892 : checkBlock 3892 [
    11, 23, 5, 7, 7, 17, 17, 5, 11, 61, 13, 7, 23, 41, 17, 13,
    31, 23, 47, 11, 5, 31, 7, 13, 5, 5, 7, 61, 13, 5, 5, 17,
    5, 7, 7, 5, 5, 5, 7, 7, 13, 5, 5, 23, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block3940 : checkBlock 3940 [
    11, 5, 11, 7, 13, 7, 17, 47, 5, 13, 7, 11, 5, 5, 7, 13,
    13, 5, 11, 41, 13, 7, 31, 17, 17, 11, 23, 67, 37, 11, 23, 41,
    5, 13, 7, 23, 47, 5, 11, 31, 13, 7, 53, 47, 17, 31, 67, 53] = true := by
  decide +kernel

private theorem block3988 : checkBlock 3988 [
    41, 11, 23, 31, 61, 13, 5, 53, 7, 37, 31, 5, 11, 17, 13, 7,
    37, 31, 5, 107, 5, 31, 7, 5, 5, 5, 7, 7, 13, 5, 5, 83,
    7, 7, 103, 5, 5, 11, 5, 7, 7, 5, 11, 5, 5, 7, 7, 7] = true := by
  decide +kernel

private theorem block4036 : checkBlock 4036 [
    17, 5, 11, 13, 13, 7, 23, 11, 17, 13, 103, 13, 41, 11, 23, 31,
    31, 13, 5, 17, 5, 67, 7, 5, 11, 5, 5, 7, 7, 7, 17, 5,
    11, 31, 13, 7, 23, 11, 17, 13, 73, 13, 5, 11, 7, 31, 31, 5] = true := by
  decide +kernel

private theorem block4084 : checkBlock 4084 [
    5, 17, 7, 7, 31, 5, 11, 17, 13, 7, 37, 11, 5, 23, 5, 13,
    7, 5, 11, 5, 5, 7, 7, 7, 17, 5, 11, 31, 13, 7, 23, 11,
    5, 13, 7, 13, 41, 5, 11, 37, 13, 7, 47, 17, 17, 61, 31, 37] = true := by
  decide +kernel

private theorem block4132 : checkBlock 4132 [
    5, 11, 5, 31, 7, 5, 5, 5, 7, 7, 13, 5, 5, 17, 7, 7,
    37, 5, 11, 11, 13, 7, 61, 11, 17, 23, 5, 13, 7, 11, 5, 5,
    5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 17, 11, 17, 157, 67, 11] = true := by
  decide +kernel

private theorem block4180 : checkBlock 4180 [
    23, 11, 5, 13, 7, 13, 47, 5, 11, 31, 13, 7, 53, 17, 17, 31,
    37, 53, 41, 11, 23, 31, 73, 13, 47, 23, 5, 37, 7, 41, 53, 5,
    11, 37, 13, 7, 5, 53, 7, 31, 61, 5, 5, 11, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block4228 : checkBlock 4228 [
    11, 5, 11, 7, 13, 7, 5, 17, 5, 13, 7, 5, 11, 5, 11, 7,
    13, 7, 5, 23, 5, 61, 7, 5, 11, 5, 11, 7, 13, 7, 5, 41,
    7, 61, 31, 5, 5, 11, 5, 7, 7, 5, 11, 5, 11, 7, 13, 7] = true := by
  decide +kernel

private theorem block4276 : checkBlock 4276 [
    5, 17, 5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 5, 23, 7, 31,
    31, 5, 5, 11, 7, 7, 37, 5, 11, 41, 5, 7, 7, 11, 17, 5,
    11, 13, 13, 7, 23, 41, 17, 13, 73, 17, 47, 11, 23, 31, 61, 13] = true := by
  decide +kernel

private theorem block4324 : checkBlock 4324 [
    41, 41, 37, 37, 31, 23, 41, 17, 5, 31, 7, 23, 47, 5, 11, 61,
    13, 7, 5, 23, 5, 31, 7, 5, 11, 5, 11, 7, 13, 7, 5, 41,
    7, 37, 31, 5, 11, 11, 5, 7, 7, 13, 17, 5, 5, 223, 7, 7] = true := by
  decide +kernel

private theorem block4372 : checkBlock 4372 [
    23, 5, 11, 13, 13, 7, 5, 11, 7, 61, 151, 5, 11, 11, 13, 7,
    31, 13, 17, 17, 53, 61, 31, 11, 5, 17, 7, 13, 37, 5, 5, 23,
    7, 7, 67, 5, 11, 23, 13, 7, 73, 11, 5, 107, 7, 13, 61, 5] = true := by
  decide +kernel

private theorem block4420 : checkBlock 4420 [
    11, 41, 13, 7, 61, 17, 5, 83, 5, 73, 7, 5, 11, 5, 11, 7,
    13, 7, 17, 41, 17, 151, 103, 11, 23, 11, 5, 13, 7, 13, 41, 5,
    5, 31, 7, 7, 5, 5, 7, 31, 13, 5, 5, 11, 7, 7, 103, 5] = true := by
  decide +kernel

private theorem block4468 : checkBlock 4468 [
    5, 11, 7, 7, 31, 5, 11, 17, 13, 7, 31, 11, 17, 17, 31, 13,
    37, 11, 5, 23, 5, 13, 7, 5, 11, 5, 11, 7, 13, 7, 5, 101,
    7, 277, 61, 5, 11, 11, 13, 7, 61, 13, 17, 107, 5, 31, 7, 11] = true := by
  decide +kernel

private theorem block4516 : checkBlock 4516 [
    23, 5, 5, 13, 7, 7, 5, 5, 5, 31, 7, 5, 5, 5, 7, 7,
    13, 5, 11, 11, 13, 7, 31, 11, 17, 11, 23, 13, 31, 11, 23, 17,
    31, 13, 31, 17, 5, 17, 5, 31, 7, 5, 11, 5, 11, 7, 13, 7] = true := by
  decide +kernel

private theorem block4564 : checkBlock 4564 [
    17, 23, 5, 37, 7, 11, 23, 5, 5, 13, 7, 7, 53, 5, 11, 31,
    13, 7, 101, 11, 17, 31, 37, 13, 5, 11, 7, 37, 31, 5, 11, 17,
    5, 7, 7, 41, 17, 5, 5, 61, 7, 7, 23, 5, 5, 13, 7, 7] = true := by
  decide +kernel

private theorem block4612 : checkBlock 4612 [
    131, 5, 11, 61, 13, 7, 101, 11, 17, 37, 31, 13, 41, 11, 5, 67,
    7, 13, 47, 5, 11, 271, 13, 7, 53, 17, 17, 61, 37, 37, 5, 11,
    5, 31, 7, 5, 5, 5, 7, 7, 13, 5, 5, 17, 5, 7, 7, 5] = true := by
  decide +kernel

private theorem block4660 : checkBlock 4660 [
    11, 5, 5, 7, 7, 7, 17, 5, 5, 13, 7, 7, 23, 5, 11, 13,
    13, 7, 5, 11, 7, 67, 31, 5, 5, 11, 7, 7, 31, 5, 11, 17,
    13, 7, 31, 11, 5, 17, 7, 13, 37, 5, 11, 23, 13, 7, 67, 17] = true := by
  decide +kernel

private theorem block4708 : checkBlock 4708 [
    5, 23, 7, 31, 61, 5, 11, 47, 13, 7, 61, 23, 17, 41, 31, 37,
    61, 11, 5, 53, 5, 13, 7, 5, 11, 5, 5, 7, 7, 7, 5, 5,
    7, 31, 13, 5, 11, 11, 13, 7, 97, 13, 17, 11, 23, 31, 31, 11] = true := by
  decide +kernel

private theorem block4756 : checkBlock 4756 [
    5, 17, 7, 13, 31, 5, 11, 17, 5, 7, 7, 17, 17, 5, 11, 61,
    13, 7, 23, 23, 17, 13, 157, 23, 47, 11, 23, 31, 61, 13, 53, 83,
    5, 73, 7, 31, 5, 5, 5, 31, 7, 5, 5, 5, 7, 7, 13, 5] = true := by
  decide +kernel

private theorem block4804 : checkBlock 4804 [
    5, 11, 5, 7, 7, 5, 11, 5, 11, 7, 13, 7, 17, 17, 5, 13,
    7, 11, 5, 5, 7, 13, 13, 5, 11, 23, 13, 7, 31, 17, 17, 11,
    5, 67, 7, 11, 23, 5, 11, 13, 13, 7, 47, 17, 17, 31, 37, 17] = true := by
  decide +kernel

private theorem block4852 : checkBlock 4852 [
    53, 11, 23, 31, 67, 13, 41, 23, 47, 31, 31, 23, 47, 17, 5, 37,
    7, 41, 53, 5, 11, 37, 13, 7, 5, 23, 7, 31, 67, 5, 5, 11,
    7, 7, 73, 5, 11, 53, 13, 7, 31, 11, 5, 17, 7, 13, 37, 5] = true := by
  decide +kernel

private theorem block4900 : checkBlock 4900 [
    11, 131, 13, 7, 73, 17, 17, 23, 5, 61, 7, 11, 23, 5, 5, 13,
    7, 7, 41, 5, 11, 61, 13, 7, 5, 11, 7, 67, 67, 5, 11, 11,
    13, 7, 31, 13, 5, 17, 5, 31, 7, 5, 5, 5, 7, 7, 13, 5] = true := by
  decide +kernel

private theorem block4948 : checkBlock 4948 [
    5, 23, 7, 7, 151, 5, 11, 11, 5, 7, 7, 11, 17, 5, 5, 13,
    7, 7, 23, 5, 11, 13, 13, 7, 5, 11, 5, 151, 7, 5, 5, 5,
    7, 7, 13, 5, 11, 17, 13, 7, 31, 11, 17, 11, 5, 13, 7, 11] = true := by
  decide +kernel

private theorem block4996 : checkBlock 4996 [
    23, 5, 5, 13, 7] = true := by
  decide +kernel

theorem solve : OMA.R_oeis_a219966_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases h3028 : n < 3028
  ·
    by_cases h2020 : n < 2020
    ·
      by_cases h1492 : n < 1492
      ·
        by_cases h1252 : n < 1252
        ·
          by_cases h1108 : n < 1108
          ·
            by_cases h1060 : n < 1060
            ·
              have hc := useBlock block1012 (n - 1012) (by change n - 1012 < 48; omega)
              rwa [show 1012 + (n - 1012) = n by omega] at hc
            ·
              have hc := useBlock block1060 (n - 1060) (by change n - 1060 < 48; omega)
              rwa [show 1060 + (n - 1060) = n by omega] at hc
          ·
            by_cases h1156 : n < 1156
            ·
              have hc := useBlock block1108 (n - 1108) (by change n - 1108 < 48; omega)
              rwa [show 1108 + (n - 1108) = n by omega] at hc
            ·
              by_cases h1204 : n < 1204
              ·
                have hc := useBlock block1156 (n - 1156) (by change n - 1156 < 48; omega)
                rwa [show 1156 + (n - 1156) = n by omega] at hc
              ·
                have hc := useBlock block1204 (n - 1204) (by change n - 1204 < 48; omega)
                rwa [show 1204 + (n - 1204) = n by omega] at hc
        ·
          by_cases h1348 : n < 1348
          ·
            by_cases h1300 : n < 1300
            ·
              have hc := useBlock block1252 (n - 1252) (by change n - 1252 < 48; omega)
              rwa [show 1252 + (n - 1252) = n by omega] at hc
            ·
              have hc := useBlock block1300 (n - 1300) (by change n - 1300 < 48; omega)
              rwa [show 1300 + (n - 1300) = n by omega] at hc
          ·
            by_cases h1396 : n < 1396
            ·
              have hc := useBlock block1348 (n - 1348) (by change n - 1348 < 48; omega)
              rwa [show 1348 + (n - 1348) = n by omega] at hc
            ·
              by_cases h1444 : n < 1444
              ·
                have hc := useBlock block1396 (n - 1396) (by change n - 1396 < 48; omega)
                rwa [show 1396 + (n - 1396) = n by omega] at hc
              ·
                have hc := useBlock block1444 (n - 1444) (by change n - 1444 < 48; omega)
                rwa [show 1444 + (n - 1444) = n by omega] at hc
      ·
        by_cases h1732 : n < 1732
        ·
          by_cases h1588 : n < 1588
          ·
            by_cases h1540 : n < 1540
            ·
              have hc := useBlock block1492 (n - 1492) (by change n - 1492 < 48; omega)
              rwa [show 1492 + (n - 1492) = n by omega] at hc
            ·
              have hc := useBlock block1540 (n - 1540) (by change n - 1540 < 48; omega)
              rwa [show 1540 + (n - 1540) = n by omega] at hc
          ·
            by_cases h1636 : n < 1636
            ·
              have hc := useBlock block1588 (n - 1588) (by change n - 1588 < 48; omega)
              rwa [show 1588 + (n - 1588) = n by omega] at hc
            ·
              by_cases h1684 : n < 1684
              ·
                have hc := useBlock block1636 (n - 1636) (by change n - 1636 < 48; omega)
                rwa [show 1636 + (n - 1636) = n by omega] at hc
              ·
                have hc := useBlock block1684 (n - 1684) (by change n - 1684 < 48; omega)
                rwa [show 1684 + (n - 1684) = n by omega] at hc
        ·
          by_cases h1876 : n < 1876
          ·
            by_cases h1780 : n < 1780
            ·
              have hc := useBlock block1732 (n - 1732) (by change n - 1732 < 48; omega)
              rwa [show 1732 + (n - 1732) = n by omega] at hc
            ·
              by_cases h1828 : n < 1828
              ·
                have hc := useBlock block1780 (n - 1780) (by change n - 1780 < 48; omega)
                rwa [show 1780 + (n - 1780) = n by omega] at hc
              ·
                have hc := useBlock block1828 (n - 1828) (by change n - 1828 < 48; omega)
                rwa [show 1828 + (n - 1828) = n by omega] at hc
          ·
            by_cases h1924 : n < 1924
            ·
              have hc := useBlock block1876 (n - 1876) (by change n - 1876 < 48; omega)
              rwa [show 1876 + (n - 1876) = n by omega] at hc
            ·
              by_cases h1972 : n < 1972
              ·
                have hc := useBlock block1924 (n - 1924) (by change n - 1924 < 48; omega)
                rwa [show 1924 + (n - 1924) = n by omega] at hc
              ·
                have hc := useBlock block1972 (n - 1972) (by change n - 1972 < 48; omega)
                rwa [show 1972 + (n - 1972) = n by omega] at hc
    ·
      by_cases h2500 : n < 2500
      ·
        by_cases h2260 : n < 2260
        ·
          by_cases h2116 : n < 2116
          ·
            by_cases h2068 : n < 2068
            ·
              have hc := useBlock block2020 (n - 2020) (by change n - 2020 < 48; omega)
              rwa [show 2020 + (n - 2020) = n by omega] at hc
            ·
              have hc := useBlock block2068 (n - 2068) (by change n - 2068 < 48; omega)
              rwa [show 2068 + (n - 2068) = n by omega] at hc
          ·
            by_cases h2164 : n < 2164
            ·
              have hc := useBlock block2116 (n - 2116) (by change n - 2116 < 48; omega)
              rwa [show 2116 + (n - 2116) = n by omega] at hc
            ·
              by_cases h2212 : n < 2212
              ·
                have hc := useBlock block2164 (n - 2164) (by change n - 2164 < 48; omega)
                rwa [show 2164 + (n - 2164) = n by omega] at hc
              ·
                have hc := useBlock block2212 (n - 2212) (by change n - 2212 < 48; omega)
                rwa [show 2212 + (n - 2212) = n by omega] at hc
        ·
          by_cases h2356 : n < 2356
          ·
            by_cases h2308 : n < 2308
            ·
              have hc := useBlock block2260 (n - 2260) (by change n - 2260 < 48; omega)
              rwa [show 2260 + (n - 2260) = n by omega] at hc
            ·
              have hc := useBlock block2308 (n - 2308) (by change n - 2308 < 48; omega)
              rwa [show 2308 + (n - 2308) = n by omega] at hc
          ·
            by_cases h2404 : n < 2404
            ·
              have hc := useBlock block2356 (n - 2356) (by change n - 2356 < 48; omega)
              rwa [show 2356 + (n - 2356) = n by omega] at hc
            ·
              by_cases h2452 : n < 2452
              ·
                have hc := useBlock block2404 (n - 2404) (by change n - 2404 < 48; omega)
                rwa [show 2404 + (n - 2404) = n by omega] at hc
              ·
                have hc := useBlock block2452 (n - 2452) (by change n - 2452 < 48; omega)
                rwa [show 2452 + (n - 2452) = n by omega] at hc
      ·
        by_cases h2740 : n < 2740
        ·
          by_cases h2596 : n < 2596
          ·
            by_cases h2548 : n < 2548
            ·
              have hc := useBlock block2500 (n - 2500) (by change n - 2500 < 48; omega)
              rwa [show 2500 + (n - 2500) = n by omega] at hc
            ·
              have hc := useBlock block2548 (n - 2548) (by change n - 2548 < 48; omega)
              rwa [show 2548 + (n - 2548) = n by omega] at hc
          ·
            by_cases h2644 : n < 2644
            ·
              have hc := useBlock block2596 (n - 2596) (by change n - 2596 < 48; omega)
              rwa [show 2596 + (n - 2596) = n by omega] at hc
            ·
              by_cases h2692 : n < 2692
              ·
                have hc := useBlock block2644 (n - 2644) (by change n - 2644 < 48; omega)
                rwa [show 2644 + (n - 2644) = n by omega] at hc
              ·
                have hc := useBlock block2692 (n - 2692) (by change n - 2692 < 48; omega)
                rwa [show 2692 + (n - 2692) = n by omega] at hc
        ·
          by_cases h2884 : n < 2884
          ·
            by_cases h2788 : n < 2788
            ·
              have hc := useBlock block2740 (n - 2740) (by change n - 2740 < 48; omega)
              rwa [show 2740 + (n - 2740) = n by omega] at hc
            ·
              by_cases h2836 : n < 2836
              ·
                have hc := useBlock block2788 (n - 2788) (by change n - 2788 < 48; omega)
                rwa [show 2788 + (n - 2788) = n by omega] at hc
              ·
                have hc := useBlock block2836 (n - 2836) (by change n - 2836 < 48; omega)
                rwa [show 2836 + (n - 2836) = n by omega] at hc
          ·
            by_cases h2932 : n < 2932
            ·
              have hc := useBlock block2884 (n - 2884) (by change n - 2884 < 48; omega)
              rwa [show 2884 + (n - 2884) = n by omega] at hc
            ·
              by_cases h2980 : n < 2980
              ·
                have hc := useBlock block2932 (n - 2932) (by change n - 2932 < 48; omega)
                rwa [show 2932 + (n - 2932) = n by omega] at hc
              ·
                have hc := useBlock block2980 (n - 2980) (by change n - 2980 < 48; omega)
                rwa [show 2980 + (n - 2980) = n by omega] at hc
  ·
    by_cases h4036 : n < 4036
    ·
      by_cases h3508 : n < 3508
      ·
        by_cases h3268 : n < 3268
        ·
          by_cases h3124 : n < 3124
          ·
            by_cases h3076 : n < 3076
            ·
              have hc := useBlock block3028 (n - 3028) (by change n - 3028 < 48; omega)
              rwa [show 3028 + (n - 3028) = n by omega] at hc
            ·
              have hc := useBlock block3076 (n - 3076) (by change n - 3076 < 48; omega)
              rwa [show 3076 + (n - 3076) = n by omega] at hc
          ·
            by_cases h3172 : n < 3172
            ·
              have hc := useBlock block3124 (n - 3124) (by change n - 3124 < 48; omega)
              rwa [show 3124 + (n - 3124) = n by omega] at hc
            ·
              by_cases h3220 : n < 3220
              ·
                have hc := useBlock block3172 (n - 3172) (by change n - 3172 < 48; omega)
                rwa [show 3172 + (n - 3172) = n by omega] at hc
              ·
                have hc := useBlock block3220 (n - 3220) (by change n - 3220 < 48; omega)
                rwa [show 3220 + (n - 3220) = n by omega] at hc
        ·
          by_cases h3364 : n < 3364
          ·
            by_cases h3316 : n < 3316
            ·
              have hc := useBlock block3268 (n - 3268) (by change n - 3268 < 48; omega)
              rwa [show 3268 + (n - 3268) = n by omega] at hc
            ·
              have hc := useBlock block3316 (n - 3316) (by change n - 3316 < 48; omega)
              rwa [show 3316 + (n - 3316) = n by omega] at hc
          ·
            by_cases h3412 : n < 3412
            ·
              have hc := useBlock block3364 (n - 3364) (by change n - 3364 < 48; omega)
              rwa [show 3364 + (n - 3364) = n by omega] at hc
            ·
              by_cases h3460 : n < 3460
              ·
                have hc := useBlock block3412 (n - 3412) (by change n - 3412 < 48; omega)
                rwa [show 3412 + (n - 3412) = n by omega] at hc
              ·
                have hc := useBlock block3460 (n - 3460) (by change n - 3460 < 48; omega)
                rwa [show 3460 + (n - 3460) = n by omega] at hc
      ·
        by_cases h3748 : n < 3748
        ·
          by_cases h3604 : n < 3604
          ·
            by_cases h3556 : n < 3556
            ·
              have hc := useBlock block3508 (n - 3508) (by change n - 3508 < 48; omega)
              rwa [show 3508 + (n - 3508) = n by omega] at hc
            ·
              have hc := useBlock block3556 (n - 3556) (by change n - 3556 < 48; omega)
              rwa [show 3556 + (n - 3556) = n by omega] at hc
          ·
            by_cases h3652 : n < 3652
            ·
              have hc := useBlock block3604 (n - 3604) (by change n - 3604 < 48; omega)
              rwa [show 3604 + (n - 3604) = n by omega] at hc
            ·
              by_cases h3700 : n < 3700
              ·
                have hc := useBlock block3652 (n - 3652) (by change n - 3652 < 48; omega)
                rwa [show 3652 + (n - 3652) = n by omega] at hc
              ·
                have hc := useBlock block3700 (n - 3700) (by change n - 3700 < 48; omega)
                rwa [show 3700 + (n - 3700) = n by omega] at hc
        ·
          by_cases h3892 : n < 3892
          ·
            by_cases h3796 : n < 3796
            ·
              have hc := useBlock block3748 (n - 3748) (by change n - 3748 < 48; omega)
              rwa [show 3748 + (n - 3748) = n by omega] at hc
            ·
              by_cases h3844 : n < 3844
              ·
                have hc := useBlock block3796 (n - 3796) (by change n - 3796 < 48; omega)
                rwa [show 3796 + (n - 3796) = n by omega] at hc
              ·
                have hc := useBlock block3844 (n - 3844) (by change n - 3844 < 48; omega)
                rwa [show 3844 + (n - 3844) = n by omega] at hc
          ·
            by_cases h3940 : n < 3940
            ·
              have hc := useBlock block3892 (n - 3892) (by change n - 3892 < 48; omega)
              rwa [show 3892 + (n - 3892) = n by omega] at hc
            ·
              by_cases h3988 : n < 3988
              ·
                have hc := useBlock block3940 (n - 3940) (by change n - 3940 < 48; omega)
                rwa [show 3940 + (n - 3940) = n by omega] at hc
              ·
                have hc := useBlock block3988 (n - 3988) (by change n - 3988 < 48; omega)
                rwa [show 3988 + (n - 3988) = n by omega] at hc
    ·
      by_cases h4516 : n < 4516
      ·
        by_cases h4276 : n < 4276
        ·
          by_cases h4132 : n < 4132
          ·
            by_cases h4084 : n < 4084
            ·
              have hc := useBlock block4036 (n - 4036) (by change n - 4036 < 48; omega)
              rwa [show 4036 + (n - 4036) = n by omega] at hc
            ·
              have hc := useBlock block4084 (n - 4084) (by change n - 4084 < 48; omega)
              rwa [show 4084 + (n - 4084) = n by omega] at hc
          ·
            by_cases h4180 : n < 4180
            ·
              have hc := useBlock block4132 (n - 4132) (by change n - 4132 < 48; omega)
              rwa [show 4132 + (n - 4132) = n by omega] at hc
            ·
              by_cases h4228 : n < 4228
              ·
                have hc := useBlock block4180 (n - 4180) (by change n - 4180 < 48; omega)
                rwa [show 4180 + (n - 4180) = n by omega] at hc
              ·
                have hc := useBlock block4228 (n - 4228) (by change n - 4228 < 48; omega)
                rwa [show 4228 + (n - 4228) = n by omega] at hc
        ·
          by_cases h4372 : n < 4372
          ·
            by_cases h4324 : n < 4324
            ·
              have hc := useBlock block4276 (n - 4276) (by change n - 4276 < 48; omega)
              rwa [show 4276 + (n - 4276) = n by omega] at hc
            ·
              have hc := useBlock block4324 (n - 4324) (by change n - 4324 < 48; omega)
              rwa [show 4324 + (n - 4324) = n by omega] at hc
          ·
            by_cases h4420 : n < 4420
            ·
              have hc := useBlock block4372 (n - 4372) (by change n - 4372 < 48; omega)
              rwa [show 4372 + (n - 4372) = n by omega] at hc
            ·
              by_cases h4468 : n < 4468
              ·
                have hc := useBlock block4420 (n - 4420) (by change n - 4420 < 48; omega)
                rwa [show 4420 + (n - 4420) = n by omega] at hc
              ·
                have hc := useBlock block4468 (n - 4468) (by change n - 4468 < 48; omega)
                rwa [show 4468 + (n - 4468) = n by omega] at hc
      ·
        by_cases h4756 : n < 4756
        ·
          by_cases h4612 : n < 4612
          ·
            by_cases h4564 : n < 4564
            ·
              have hc := useBlock block4516 (n - 4516) (by change n - 4516 < 48; omega)
              rwa [show 4516 + (n - 4516) = n by omega] at hc
            ·
              have hc := useBlock block4564 (n - 4564) (by change n - 4564 < 48; omega)
              rwa [show 4564 + (n - 4564) = n by omega] at hc
          ·
            by_cases h4660 : n < 4660
            ·
              have hc := useBlock block4612 (n - 4612) (by change n - 4612 < 48; omega)
              rwa [show 4612 + (n - 4612) = n by omega] at hc
            ·
              by_cases h4708 : n < 4708
              ·
                have hc := useBlock block4660 (n - 4660) (by change n - 4660 < 48; omega)
                rwa [show 4660 + (n - 4660) = n by omega] at hc
              ·
                have hc := useBlock block4708 (n - 4708) (by change n - 4708 < 48; omega)
                rwa [show 4708 + (n - 4708) = n by omega] at hc
        ·
          by_cases h4900 : n < 4900
          ·
            by_cases h4804 : n < 4804
            ·
              have hc := useBlock block4756 (n - 4756) (by change n - 4756 < 48; omega)
              rwa [show 4756 + (n - 4756) = n by omega] at hc
            ·
              by_cases h4852 : n < 4852
              ·
                have hc := useBlock block4804 (n - 4804) (by change n - 4804 < 48; omega)
                rwa [show 4804 + (n - 4804) = n by omega] at hc
              ·
                have hc := useBlock block4852 (n - 4852) (by change n - 4852 < 48; omega)
                rwa [show 4852 + (n - 4852) = n by omega] at hc
          ·
            by_cases h4948 : n < 4948
            ·
              have hc := useBlock block4900 (n - 4900) (by change n - 4900 < 48; omega)
              rwa [show 4900 + (n - 4900) = n by omega] at hc
            ·
              by_cases h4996 : n < 4996
              ·
                have hc := useBlock block4948 (n - 4948) (by change n - 4948 < 48; omega)
                rwa [show 4948 + (n - 4948) = n by omega] at hc
              ·
                have hc := useBlock block4996 (n - 4996) (by change n - 4996 < 5; omega)
                rwa [show 4996 + (n - 4996) = n by omega] at hc

end OMA.A219966Window

theorem OMA.solution : OMA.R_oeis_a219966_R1_H2_R1.H1 :=
  OMA.A219966Window.solve
