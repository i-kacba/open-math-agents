import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1

namespace OMA.A227923_3Window

-- Numbers above the square-root bound are prime if coprime to its factorial.
private def divisorProduct : ℕ := 0xf5e2ae0790efed705ee700de7486c69e311de9aebaf06936873db2fd5c2b4ee01186bb28a31dbcc9ea4b104249f09ba4d30384725da0c80f7faa033c4839e726fbdc0ca61a82f398d3d6db1057b0ee441b160c6935191a1b5b8219eabed4409c8866267ca35e3c2105d61360ae7944dbca34e827bc7b8782c79d1dfe7fc8547e6837cc3c1c9294ea526456a956831593588c7d600000000000000000000000000000000000000000000000000000

private theorem factorial_eq : Nat.factorial 219 = divisorProduct := by
  rw [Nat.factorial_eq_factorialBinarySplitting] <;> decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 219 then decide p.Prime else decide (p ≤ 48000 ∧ p.gcd divisorProduct = 1)

private theorem primeSound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hmax, hgcd⟩ := of_decide_eq_true h
    rw [← factorial_eq] at hgcd
    by_contra hnp
    have hmin := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp hgcd
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
    have hlarge : 220 ^ 2 ≤ p.minFac ^ 2 :=
      Nat.pow_le_pow_left (show 220 ≤ p.minFac by omega) 2
    norm_num at hlarge
    omega

private def Claim (n : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧
    (12 * x - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

private def check (n q : ℕ) : Bool :=
  let y := n - q
  decide (0 < q ∧ 0 < y ∧ q + y = n) && primeCheck (6 * q - 1) &&
    primeCheck (12 * q - 1) && primeCheck (6 * y + 1) && primeCheck (6 * y + 5)

private theorem sound {n q : ℕ} (h : check n q = true) : Claim n := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, hy, hsum⟩, hxm⟩, hxp⟩, hyp⟩, hy5⟩ := h
  exact ⟨q, _, hx, hy, hsum, primeSound hxm, primeSound hxp, primeSound hyp, primeSound hy5⟩

private def checkBlock (start : ℕ) (qs : List ℕ) : Bool :=
  (qs.zipIdx start).all (fun (q, n) => check n q)

private theorem useBlock {start : ℕ} {qs : List ℕ} (h : checkBlock start qs = true)
    (i : ℕ) (hi : i < qs.length) : Claim (start + i) := by
  unfold checkBlock at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  exact sound (hrows i hi)

-- Each entry records a witness for the corresponding integer in its block.

private theorem block1002 : checkBlock 1002 [
    1, 2, 252, 4, 5, 135, 1, 2, 9, 4, 5, 40, 7, 14, 9, 30,
    42, 32, 19, 14, 15, 22, 82, 49, 19, 40, 72, 22, 29, 30, 204, 32,
    1, 2, 29, 1, 2, 32, 4, 5, 9, 7, 127, 9, 39, 14, 15, 42] = true := by
  decide +kernel

private theorem block1050 : checkBlock 1050 [
    14, 15, 19, 400, 47, 19, 49, 70, 22, 72, 169, 60, 29, 30, 242, 29,
    30, 60, 32, 82, 107, 70, 39, 40, 172, 39, 40, 70, 42, 1, 2, 74,
    4, 5, 392, 7, 85, 9, 175, 82, 114, 135, 1, 2, 107, 4, 5, 1] = true := by
  decide +kernel

private theorem block1098 : checkBlock 1098 [
    2, 302, 4, 5, 329, 7, 302, 9, 15, 29, 30, 357, 14, 15, 170, 22,
    107, 19, 109, 39, 22, 247, 29, 30, 135, 1, 2, 29, 4, 5, 32, 7,
    39, 9, 99, 42, 127, 39, 14, 15, 1, 1, 2, 4, 4, 5, 7, 7] = true := by
  decide +kernel

private theorem block1146 : checkBlock 1146 [
    9, 9, 70, 247, 72, 14, 1, 2, 32, 4, 5, 19, 7, 22, 9, 39,
    1, 2, 42, 4, 5, 1, 2, 32, 4, 5, 344, 7, 1, 2, 15, 4,
    5, 42, 7, 15, 9, 22, 47, 19, 49, 14, 15, 247, 29, 30, 19, 32] = true := by
  decide +kernel

private theorem block1194 : checkBlock 1194 [
    72, 22, 30, 60, 32, 642, 39, 40, 1, 2, 82, 4, 5, 70, 1, 2,
    9, 4, 5, 40, 7, 14, 9, 184, 127, 82, 19, 14, 15, 22, 322, 74,
    19, 240, 252, 22, 29, 30, 110, 32, 247, 74, 29, 30, 72, 32, 39, 40] = true := by
  decide +kernel

private theorem block1242 : checkBlock 1242 [
    120, 42, 107, 72, 39, 1, 2, 42, 4, 5, 114, 7, 47, 9, 49, 1,
    2, 252, 4, 5, 124, 1, 2, 9, 4, 5, 1, 2, 14, 4, 5, 72,
    1, 2, 9, 4, 5, 1, 2, 14, 1, 2, 1, 2, 5, 4, 1, 2] = true := by
  decide +kernel

private theorem block1290 : checkBlock 1290 [
    7, 4, 5, 1, 2, 14, 4, 5, 15, 1, 2, 9, 4, 5, 42, 7,
    14, 9, 30, 22, 29, 19, 14, 1, 1, 2, 4, 4, 5, 7, 7, 9,
    9, 1, 2, 42, 4, 5, 15, 7, 32, 9, 19, 60, 22, 22, 14, 15] = true := by
  decide +kernel

private theorem block1338 : checkBlock 1338 [
    40, 47, 42, 19, 29, 30, 22, 32, 250, 49, 70, 1, 2, 29, 4, 5,
    32, 7, 110, 9, 60, 47, 47, 39, 1, 2, 42, 4, 5, 19, 7, 47,
    9, 49, 60, 1, 2, 14, 4, 5, 30, 1, 2, 9, 1, 1, 2, 4] = true := by
  decide +kernel

private theorem block1386 : checkBlock 1386 [
    4, 5, 7, 7, 9, 9, 14, 15, 22, 14, 14, 15, 85, 107, 19, 19,
    30, 22, 1, 2, 114, 4, 1, 2, 7, 4, 5, 32, 7, 159, 9, 14,
    15, 47, 39, 14, 15, 42, 1, 2, 19, 4, 5, 22, 7, 49, 9, 30] = true := by
  decide +kernel

private theorem block1434 : checkBlock 1434 [
    172, 32, 29, 14, 1, 2, 127, 4, 5, 40, 7, 22, 9, 1, 2, 1,
    2, 5, 4, 5, 47, 7, 19, 1, 2, 22, 4, 5, 14, 7, 1, 2,
    29, 4, 1, 2, 7, 4, 5, 70, 7, 19, 9, 14, 1, 2, 32, 4] = true := by
  decide +kernel

private theorem block1482 : checkBlock 1482 [
    5, 60, 7, 22, 9, 39, 32, 1, 2, 14, 4, 5, 172, 7, 19, 9,
    42, 22, 152, 120, 1, 2, 242, 4, 5, 19, 7, 32, 9, 74, 49, 110,
    47, 14, 15, 29, 30, 42, 19, 114, 74, 1, 2, 242, 4, 1, 2, 7] = true := by
  decide +kernel

private theorem block1530 : checkBlock 1530 [
    4, 5, 109, 7, 1, 2, 14, 4, 5, 72, 7, 15, 9, 42, 22, 19,
    109, 1, 2, 72, 4, 5, 19, 7, 1, 2, 30, 1, 2, 82, 4, 5,
    9, 7, 42, 9, 40, 14, 15, 47, 14, 15, 19, 1, 2, 19, 4, 5] = true := by
  decide +kernel

private theorem block1578 : checkBlock 1578 [
    1, 2, 47, 4, 5, 30, 7, 29, 9, 15, 32, 152, 127, 14, 1, 2,
    22, 4, 5, 109, 7, 22, 9, 29, 30, 47, 1, 2, 15, 4, 5, 32,
    7, 39, 9, 22, 42, 82, 39, 14, 15, 42, 29, 30, 19, 32, 1, 2] = true := by
  decide +kernel

private theorem block1626 : checkBlock 1626 [
    49, 4, 5, 107, 7, 40, 1, 2, 252, 4, 5, 14, 7, 1, 2, 85,
    4, 5, 72, 7, 15, 9, 1, 2, 19, 4, 5, 15, 7, 32, 9, 19,
    170, 82, 22, 14, 15, 32, 457, 42, 19, 29, 30, 22, 32, 40, 49, 42] = true := by
  decide +kernel

private theorem block1674 : checkBlock 1674 [
    152, 72, 29, 30, 40, 32, 42, 109, 110, 60, 1, 2, 39, 4, 5, 42,
    7, 60, 9, 70, 1, 2, 49, 1, 2, 127, 4, 5, 9, 7, 127, 9,
    184, 14, 1, 2, 14, 4, 1, 2, 7, 4, 5, 70, 7, 72, 9, 14] = true := by
  decide +kernel

private theorem block1722 : checkBlock 1722 [
    15, 1, 2, 14, 4, 5, 32, 7, 19, 9, 39, 22, 267, 39, 14, 15,
    42, 1, 2, 19, 4, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 15,
    32, 72, 14, 14, 15, 322, 22, 19, 19, 70, 22, 22, 70, 1, 2, 47] = true := by
  decide +kernel

private theorem block1770 : checkBlock 1770 [
    4, 5, 1, 2, 32, 4, 5, 39, 1, 2, 9, 4, 1, 2, 7, 4,
    5, 49, 7, 1, 2, 14, 4, 5, 72, 7, 15, 9, 32, 22, 19, 30,
    14, 15, 82, 39, 29, 19, 42, 32, 22, 30, 70, 32, 72, 49, 39, 29] = true := by
  decide +kernel

private theorem block1818 : checkBlock 1818 [
    30, 42, 32, 40, 175, 42, 47, 82, 49, 39, 40, 107, 42, 60, 110, 242,
    127, 47, 70, 49, 72, 267, 74, 60, 99, 72, 267, 74, 124, 70, 1, 2,
    107, 4, 5, 1, 2, 74, 4, 5, 70, 7, 72, 9, 15, 1, 2, 99] = true := by
  decide +kernel

private theorem block1866 : checkBlock 1866 [
    4, 5, 172, 7, 82, 9, 424, 85, 1, 2, 14, 1, 2, 32, 4, 5,
    9, 7, 22, 9, 39, 1, 2, 42, 4, 5, 19, 7, 32, 9, 49, 109,
    22, 47, 14, 15, 29, 30, 42, 19, 30, 60, 1, 2, 172, 4, 1, 2] = true := by
  decide +kernel

private theorem block1914 : checkBlock 1914 [
    7, 4, 5, 70, 7, 72, 9, 14, 15, 47, 72, 14, 15, 184, 42, 22,
    19, 235, 70, 1, 2, 49, 4, 1, 2, 7, 4, 5, 204, 7, 82, 9,
    14, 1, 2, 42, 4, 5, 175, 7, 22, 9, 49, 110, 22, 107, 14, 15] = true := by
  decide +kernel

private theorem block1962 : checkBlock 1962 [
    30, 175, 1, 2, 30, 4, 5, 107, 7, 39, 1, 2, 42, 4, 5, 14,
    1, 2, 9, 4, 5, 47, 7, 14, 9, 114, 1, 2, 19, 4, 5, 22,
    7, 32, 9, 124, 260, 22, 29, 14, 1, 2, 72, 4, 5, 1, 2, 22] = true := by
  decide +kernel

private theorem block2010 : checkBlock 2010 [
    4, 5, 49, 7, 82, 9, 15, 1, 2, 1, 2, 5, 4, 5, 47, 7,
    39, 1, 2, 42, 4, 5, 14, 7, 47, 9, 30, 19, 22, 107, 14, 15,
    110, 42, 267, 19, 30, 1, 2, 72, 4, 5, 120, 7, 732, 9, 30, 39] = true := by
  decide +kernel

private theorem block2058 : checkBlock 2058 [
    1, 2, 14, 4, 5, 1, 2, 19, 4, 5, 22, 1, 2, 9, 4, 1,
    2, 7, 4, 5, 32, 7, 74, 9, 1, 2, 22, 4, 5, 15, 7, 32,
    9, 19, 30, 47, 22, 14, 15, 29, 30, 42, 19, 29, 30, 22, 32, 99] = true := by
  decide +kernel

private theorem block2106 : checkBlock 2106 [
    49, 1, 2, 47, 4, 5, 40, 7, 42, 9, 70, 49, 72, 47, 14, 15,
    60, 42, 1, 2, 110, 4, 5, 72, 7, 74, 9, 107, 72, 29, 30, 14,
    15, 82, 72, 60, 19, 127, 72, 22, 40, 85, 42, 1, 2, 70, 1, 2] = true := by
  decide +kernel

private theorem block2154 : checkBlock 2154 [
    1, 2, 5, 4, 5, 172, 7, 99, 9, 15, 1, 2, 15, 4, 1, 2,
    7, 4, 5, 1, 2, 22, 4, 5, 15, 7, 29, 9, 15, 30, 1, 2,
    14, 4, 5, 22, 7, 19, 1, 2, 1, 2, 5, 4, 1, 2, 7, 4] = true := by
  decide +kernel

private theorem block2202 : checkBlock 2202 [
    5, 40, 7, 14, 9, 14, 15, 42, 19, 14, 15, 22, 42, 22, 19, 240,
    70, 1, 2, 30, 1, 2, 152, 4, 5, 9, 7, 32, 9, 40, 14, 15,
    172, 14, 15, 1, 2, 42, 4, 5, 49, 7, 47, 9, 49, 29, 30, 82] = true := by
  decide +kernel

private theorem block2250 : checkBlock 2250 [
    14, 15, 85, 32, 82, 19, 175, 39, 22, 1317, 39, 40, 99, 42, 357, 29,
    30, 49, 32, 72, 49, 74, 109, 82, 107, 39, 40, 110, 42, 82, 127, 60,
    1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 74, 72, 1, 2, 14, 4] = true := by
  decide +kernel

private theorem block2298 : checkBlock 2298 [
    5, 127, 7, 19, 9, 22, 22, 114, 70, 14, 15, 247, 29, 29, 19, 1,
    1, 2, 4, 4, 1, 2, 7, 4, 5, 30, 7, 32, 9, 14, 1, 2,
    49, 4, 5, 40, 7, 22, 9, 170, 120, 1, 2, 14, 4, 5, 32, 7] = true := by
  decide +kernel

private theorem block2346 : checkBlock 2346 [
    19, 9, 1, 2, 114, 4, 5, 15, 7, 42, 9, 19, 175, 1, 2, 14,
    4, 1, 2, 7, 4, 5, 30, 7, 32, 9, 14, 15, 47, 82, 14, 15,
    40, 32, 22, 19, 70, 70, 22, 47, 39, 29, 1, 2, 32, 4, 5, 172] = true := by
  decide +kernel

private theorem block2394 : checkBlock 2394 [
    7, 82, 9, 39, 40, 72, 42, 14, 1, 2, 1, 2, 5, 4, 5, 22,
    7, 49, 9, 120, 242, 14, 15, 14, 15, 32, 19, 74, 19, 1, 2, 22,
    4, 1, 2, 7, 4, 5, 29, 7, 47, 9, 14, 15, 247, 1, 2, 15] = true := by
  decide +kernel

private theorem block2442 : checkBlock 2442 [
    4, 1, 2, 7, 4, 5, 22, 7, 47, 9, 14, 1, 2, 29, 4, 1,
    2, 7, 4, 5, 1, 2, 1, 2, 5, 4, 5, 47, 7, 15, 1, 2,
    22, 4, 5, 14, 7, 152, 9, 29, 1, 2, 32, 4, 5, 49, 7, 47] = true := by
  decide +kernel

private theorem block2490 : checkBlock 2490 [
    9, 30, 1, 2, 42, 4, 5, 110, 7, 47, 9, 30, 39, 1, 2, 14,
    4, 5, 47, 7, 19, 9, 49, 1, 2, 114, 4, 5, 47, 7, 29, 9,
    70, 32, 22, 99, 14, 15, 47, 107, 39, 19, 30, 42, 22, 72, 110, 74] = true := by
  decide +kernel

private theorem block2538 : checkBlock 2538 [
    47, 152, 49, 29, 30, 72, 1, 2, 85, 4, 5, 47, 7, 39, 9, 72,
    42, 74, 85, 14, 15, 47, 99, 49, 19, 1, 2, 22, 4, 5, 107, 7,
    99, 9, 29, 30, 1, 2, 14, 4, 5, 127, 7, 19, 9, 1, 2, 42] = true := by
  decide +kernel

private theorem block2586 : checkBlock 2586 [
    4, 5, 15, 7, 47, 9, 19, 235, 32, 22, 14, 15, 107, 252, 109, 19,
    29, 30, 22, 32, 135, 169, 1, 2, 172, 4, 1, 2, 1, 2, 5, 4,
    5, 107, 7, 14, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 1, 2] = true := by
  decide +kernel

private theorem block2634 : checkBlock 2634 [
    72, 4, 5, 15, 7, 32, 9, 19, 29, 22, 22, 14, 15, 1, 2, 42,
    4, 5, 30, 7, 1, 2, 49, 4, 5, 812, 7, 15, 9, 32, 42, 19,
    175, 14, 15, 47, 39, 40, 19, 42, 172, 22, 30, 1, 1, 1, 2, 4] = true := by
  decide +kernel

private theorem block2682 : checkBlock 2682 [
    1, 2, 7, 4, 5, 9, 7, 82, 9, 14, 14, 15, 72, 14, 15, 19,
    1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 30, 1, 2, 14, 4, 5,
    107, 7, 19, 9, 40, 22, 22, 40, 14, 15, 47, 47, 29, 19, 30, 32] = true := by
  decide +kernel

private theorem block2730 : checkBlock 2730 [
    22, 85, 110, 120, 127, 82, 39, 1, 2, 42, 4, 5, 1, 2, 47, 4,
    5, 1, 2, 72, 4, 5, 74, 7, 172, 9, 15, 49, 22, 82, 14, 15,
    85, 22, 252, 19, 30, 70, 1, 2, 29, 4, 5, 32, 7, 29, 9, 1] = true := by
  decide +kernel

private theorem block2778 : checkBlock 2778 [
    2, 82, 4, 5, 15, 7, 1, 2, 19, 4, 5, 22, 7, 15, 9, 47,
    1, 2, 29, 4, 5, 32, 7, 60, 9, 127, 107, 22, 30, 14, 15, 42,
    74, 70, 19, 30, 1, 2, 40, 4, 5, 317, 7, 85, 1, 2, 127, 4] = true := by
  decide +kernel

private theorem block2826 : checkBlock 2826 [
    5, 14, 7, 152, 9, 85, 19, 40, 252, 14, 15, 70, 357, 1, 2, 74,
    4, 5, 392, 7, 70, 9, 72, 82, 29, 30, 14, 15, 247, 42, 110, 19,
    82, 252, 22, 40, 49, 42, 242, 72, 99, 29, 1, 2, 32, 4, 5, 60] = true := by
  decide +kernel

private theorem block2874 : checkBlock 2874 [
    7, 82, 9, 39, 40, 317, 42, 14, 15, 70, 302, 47, 19, 1, 2, 22,
    4, 5, 99, 7, 127, 9, 29, 30, 1, 1, 2, 4, 4, 5, 7, 7,
    9, 9, 22, 42, 72, 14, 1, 2, 47, 4, 5, 19, 7, 22, 9, 175] = true := by
  decide +kernel

private theorem block2922 : checkBlock 2922 [
    109, 85, 247, 14, 15, 29, 30, 1, 2, 110, 4, 5, 652, 7, 39, 9,
    1, 2, 29, 4, 5, 15, 7, 47, 9, 19, 110, 82, 22, 14, 15, 42,
    392, 172, 19, 29, 30, 22, 32, 215, 124, 170, 267, 127, 29, 30, 40, 32] = true := by
  decide +kernel

private theorem block2970 : checkBlock 2970 [
    42, 60, 74, 135, 107, 47, 39, 40, 242, 42, 82, 70, 85, 72, 47, 74,
    49, 120, 60, 627, 152, 124, 315, 82, 127, 109, 85, 1, 2, 302, 4, 5,
    74, 7, 107, 9, 109, 70, 1, 2, 14, 4, 5, 85, 7, 19, 9, 120] = true := by
  decide +kernel

private theorem block3018 : checkBlock 3018 [
    22, 82, 109, 14, 1, 2, 127, 4, 5, 99, 7, 22, 9, 120, 135, 135,
    267, 14, 15, 30, 42, 1, 2, 344, 4, 1, 2, 7, 4, 5, 120, 7,
    29, 9, 1, 2, 47, 4, 5, 15, 7, 637, 9, 19, 1, 2, 22, 4] = true := by
  decide +kernel

private theorem block3066 : checkBlock 3066 [
    5, 1, 2, 172, 4, 5, 30, 7, 1, 2, 15, 1, 2, 72, 4, 5,
    9, 7, 42, 9, 175, 1, 2, 47, 4, 5, 19, 7, 582, 9, 30, 169,
    1, 2, 14, 4, 5, 30, 7, 19, 9, 170, 22, 172, 49, 14, 15, 40] = true := by
  decide +kernel

private theorem block3114 : checkBlock 3114 [
    72, 29, 19, 110, 32, 22, 47, 60, 49, 47, 82, 39, 29, 30, 42, 32,
    109, 70, 204, 1, 2, 49, 4, 5, 72, 7, 74, 9, 135, 70, 47, 72,
    14, 15, 72, 107, 74, 19, 110, 1, 2, 82, 4, 5, 72, 7, 74, 9] = true := by
  decide +kernel

private theorem block3162 : checkBlock 3162 [
    30, 235, 32, 99, 14, 15, 82, 1, 2, 19, 4, 5, 22, 7, 110, 9,
    127, 1, 2, 29, 4, 5, 32, 7, 110, 9, 127, 252, 22, 39, 14, 15,
    42, 109, 99, 19, 30, 47, 22, 49, 1, 2, 72, 4, 5, 29, 7, 627] = true := by
  decide +kernel

private theorem block3210 : checkBlock 3210 [
    9, 114, 60, 127, 82, 14, 15, 39, 40, 322, 19, 124, 70, 22, 72, 47,
    74, 49, 60, 842, 29, 30, 1, 2, 82, 4, 5, 1, 1, 1, 2, 4,
    4, 5, 7, 7, 9, 9, 47, 152, 14, 14, 14, 15, 247, 19, 19, 19] = true := by
  decide +kernel

private theorem block3258 : checkBlock 3258 [
    22, 22, 22, 30, 110, 32, 642, 29, 29, 29, 30, 32, 32, 40, 120, 42,
    267, 39, 39, 39, 40, 42, 42, 184, 114, 47, 47, 47, 49, 49, 110, 247,
    204, 60, 114, 242, 1, 2, 60, 4, 5, 847, 7, 70, 9, 72, 152, 74] = true := by
  decide +kernel

private theorem block3306 : checkBlock 3306 [
    70, 14, 15, 72, 72, 74, 19, 82, 637, 22, 85, 450, 82, 82, 82, 85,
    29, 30, 172, 32, 240, 159, 127, 322, 99, 289, 39, 1, 2, 42, 4, 5,
    107, 7, 47, 9, 1, 2, 107, 4, 5, 15, 7, 252, 9, 19, 114, 1] = true := by
  decide +kernel

private theorem block3354 : checkBlock 3354 [
    2, 14, 4, 5, 1, 2, 19, 4, 5, 1, 2, 72, 4, 5, 302, 7,
    29, 9, 15, 32, 22, 82, 14, 15, 85, 22, 39, 19, 30, 42, 22, 184,
    29, 30, 1, 2, 49, 4, 5, 1, 2, 159, 4, 5, 322, 1, 2, 9] = true := by
  decide +kernel

private theorem block3402 : checkBlock 3402 [
    1, 2, 42, 4, 5, 9, 7, 22, 9, 19, 14, 15, 1, 2, 15, 4,
    5, 32, 7, 29, 9, 22, 32, 247, 39, 14, 15, 42, 29, 30, 19, 32,
    42, 22, 49, 39, 40, 47, 39, 40, 29, 30, 82, 32, 114, 49, 47, 317] = true := by
  decide +kernel

private theorem block3450 : checkBlock 3450 [
    49, 99, 39, 40, 302, 42, 99, 70, 1, 1, 2, 4, 4, 5, 7, 7,
    9, 9, 70, 82, 72, 14, 14, 15, 82, 74, 19, 19, 240, 22, 22, 124,
    120, 70, 1, 2, 29, 4, 5, 32, 7, 99, 9, 152, 1, 2, 39, 4] = true := by
  decide +kernel

private theorem block3498 : checkBlock 3498 [
    5, 42, 7, 109, 9, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 30,
    127, 22, 14, 14, 15, 127, 107, 19, 19, 30, 1, 2, 169, 4, 5, 72,
    7, 29, 1, 2, 32, 4, 5, 14, 7, 82, 9, 39, 19, 40, 42, 14] = true := by
  decide +kernel

private theorem block3546 : checkBlock 3546 [
    15, 215, 135, 47, 19, 49, 29, 1, 1, 2, 4, 4, 5, 7, 7, 9,
    9, 32, 1, 2, 14, 1, 2, 702, 4, 5, 9, 7, 22, 9, 74, 14,
    15, 247, 14, 15, 1, 2, 1, 2, 5, 1, 2, 457, 4, 5, 9, 7] = true := by
  decide +kernel

private theorem block3594 : checkBlock 3594 [
    1, 2, 15, 4, 5, 47, 7, 15, 9, 1, 2, 19, 4, 5, 15, 7,
    29, 9, 19, 30, 252, 22, 14, 15, 32, 267, 39, 19, 29, 30, 22, 32,
    40, 74, 42, 127, 47, 29, 30, 40, 1, 2, 70, 1, 2, 247, 4, 5] = true := by
  decide +kernel

private theorem block3642 : checkBlock 3642 [
    9, 7, 1, 2, 60, 4, 5, 47, 7, 15, 9, 60, 152, 19, 70, 14,
    15, 107, 74, 109, 19, 30, 302, 22, 30, 74, 32, 317, 107, 85, 1, 2,
    72, 4, 5, 114, 1, 2, 9, 4, 5, 40, 7, 14, 9, 85, 107, 1] = true := by
  decide +kernel

private theorem block3690 : checkBlock 3690 [
    2, 14, 4, 1, 2, 7, 4, 5, 135, 1, 2, 9, 4, 5, 152, 7,
    14, 9, 72, 32, 22, 19, 14, 1, 1, 2, 4, 4, 1, 2, 7, 4,
    5, 170, 7, 82, 9, 14, 15, 127, 32, 14, 15, 152, 22, 22, 19, 39] = true := by
  decide +kernel

private theorem block3738 : checkBlock 3738 [
    40, 22, 42, 29, 29, 30, 32, 32, 29, 30, 60, 32, 107, 39, 39, 40,
    42, 42, 39, 40, 60, 42, 47, 49, 1, 2, 47, 4, 5, 124, 7, 267,
    9, 135, 60, 60, 1, 2, 15, 4, 5, 322, 7, 110, 9, 22, 72, 72] = true := by
  decide +kernel

private theorem block3786 : checkBlock 3786 [
    74, 1, 2, 72, 4, 5, 19, 7, 82, 9, 215, 85, 1, 2, 14, 4,
    1, 2, 7, 4, 5, 109, 7, 457, 9, 14, 15, 40, 357, 14, 15, 184,
    32, 22, 19, 60, 49, 22, 107, 39, 29, 30, 42, 32, 29, 30, 120, 32] = true := by
  decide +kernel

private theorem block3834 : checkBlock 3834 [
    702, 49, 39, 1, 2, 42, 4, 5, 240, 1, 1, 2, 4, 4, 5, 7,
    7, 9, 9, 260, 252, 19, 14, 14, 15, 357, 74, 19, 19, 175, 22, 22,
    30, 1, 2, 72, 4, 5, 29, 7, 32, 9, 40, 490, 42, 82, 14, 15] = true := by
  decide +kernel

private theorem block3882 : checkBlock 3882 [
    39, 1, 2, 19, 4, 5, 22, 7, 47, 9, 49, 107, 392, 29, 14, 15,
    32, 747, 99, 19, 60, 60, 22, 39, 40, 110, 42, 357, 74, 29, 30, 47,
    32, 49, 74, 74, 82, 242, 159, 39, 40, 235, 42, 82, 60, 1, 1, 2] = true := by
  decide +kernel

private theorem block3930 : checkBlock 3930 [
    4, 4, 5, 7, 1, 2, 9, 4, 1, 1, 2, 4, 4, 5, 7, 7,
    9, 9, 15, 22, 107, 14, 14, 15, 72, 22, 19, 19, 1, 2, 22, 4,
    5, 30, 7, 32, 9, 29, 30, 32, 32, 14, 1, 2, 47, 4, 5, 39] = true := by
  decide +kernel

private theorem block3978 : checkBlock 3978 [
    7, 1, 2, 99, 4, 5, 47, 7, 15, 9, 152, 32, 19, 109, 14, 15,
    152, 152, 39, 1, 2, 42, 4] = true := by
  decide +kernel

theorem solve : OMA.R_OeisA227923_conjecture_3_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases h2490 : n < 2490
  ·
    by_cases h1722 : n < 1722
    ·
      by_cases h1338 : n < 1338
      ·
        by_cases h1146 : n < 1146
        ·
          by_cases h1050 : n < 1050
          ·
            have hc := useBlock block1002 (n - 1002) (by change n - 1002 < 48; omega)
            rwa [show 1002 + (n - 1002) = n by omega] at hc
          ·
            by_cases h1098 : n < 1098
            ·
              have hc := useBlock block1050 (n - 1050) (by change n - 1050 < 48; omega)
              rwa [show 1050 + (n - 1050) = n by omega] at hc
            ·
              have hc := useBlock block1098 (n - 1098) (by change n - 1098 < 48; omega)
              rwa [show 1098 + (n - 1098) = n by omega] at hc
        ·
          by_cases h1242 : n < 1242
          ·
            by_cases h1194 : n < 1194
            ·
              have hc := useBlock block1146 (n - 1146) (by change n - 1146 < 48; omega)
              rwa [show 1146 + (n - 1146) = n by omega] at hc
            ·
              have hc := useBlock block1194 (n - 1194) (by change n - 1194 < 48; omega)
              rwa [show 1194 + (n - 1194) = n by omega] at hc
          ·
            by_cases h1290 : n < 1290
            ·
              have hc := useBlock block1242 (n - 1242) (by change n - 1242 < 48; omega)
              rwa [show 1242 + (n - 1242) = n by omega] at hc
            ·
              have hc := useBlock block1290 (n - 1290) (by change n - 1290 < 48; omega)
              rwa [show 1290 + (n - 1290) = n by omega] at hc
      ·
        by_cases h1530 : n < 1530
        ·
          by_cases h1434 : n < 1434
          ·
            by_cases h1386 : n < 1386
            ·
              have hc := useBlock block1338 (n - 1338) (by change n - 1338 < 48; omega)
              rwa [show 1338 + (n - 1338) = n by omega] at hc
            ·
              have hc := useBlock block1386 (n - 1386) (by change n - 1386 < 48; omega)
              rwa [show 1386 + (n - 1386) = n by omega] at hc
          ·
            by_cases h1482 : n < 1482
            ·
              have hc := useBlock block1434 (n - 1434) (by change n - 1434 < 48; omega)
              rwa [show 1434 + (n - 1434) = n by omega] at hc
            ·
              have hc := useBlock block1482 (n - 1482) (by change n - 1482 < 48; omega)
              rwa [show 1482 + (n - 1482) = n by omega] at hc
        ·
          by_cases h1626 : n < 1626
          ·
            by_cases h1578 : n < 1578
            ·
              have hc := useBlock block1530 (n - 1530) (by change n - 1530 < 48; omega)
              rwa [show 1530 + (n - 1530) = n by omega] at hc
            ·
              have hc := useBlock block1578 (n - 1578) (by change n - 1578 < 48; omega)
              rwa [show 1578 + (n - 1578) = n by omega] at hc
          ·
            by_cases h1674 : n < 1674
            ·
              have hc := useBlock block1626 (n - 1626) (by change n - 1626 < 48; omega)
              rwa [show 1626 + (n - 1626) = n by omega] at hc
            ·
              have hc := useBlock block1674 (n - 1674) (by change n - 1674 < 48; omega)
              rwa [show 1674 + (n - 1674) = n by omega] at hc
    ·
      by_cases h2106 : n < 2106
      ·
        by_cases h1914 : n < 1914
        ·
          by_cases h1818 : n < 1818
          ·
            by_cases h1770 : n < 1770
            ·
              have hc := useBlock block1722 (n - 1722) (by change n - 1722 < 48; omega)
              rwa [show 1722 + (n - 1722) = n by omega] at hc
            ·
              have hc := useBlock block1770 (n - 1770) (by change n - 1770 < 48; omega)
              rwa [show 1770 + (n - 1770) = n by omega] at hc
          ·
            by_cases h1866 : n < 1866
            ·
              have hc := useBlock block1818 (n - 1818) (by change n - 1818 < 48; omega)
              rwa [show 1818 + (n - 1818) = n by omega] at hc
            ·
              have hc := useBlock block1866 (n - 1866) (by change n - 1866 < 48; omega)
              rwa [show 1866 + (n - 1866) = n by omega] at hc
        ·
          by_cases h2010 : n < 2010
          ·
            by_cases h1962 : n < 1962
            ·
              have hc := useBlock block1914 (n - 1914) (by change n - 1914 < 48; omega)
              rwa [show 1914 + (n - 1914) = n by omega] at hc
            ·
              have hc := useBlock block1962 (n - 1962) (by change n - 1962 < 48; omega)
              rwa [show 1962 + (n - 1962) = n by omega] at hc
          ·
            by_cases h2058 : n < 2058
            ·
              have hc := useBlock block2010 (n - 2010) (by change n - 2010 < 48; omega)
              rwa [show 2010 + (n - 2010) = n by omega] at hc
            ·
              have hc := useBlock block2058 (n - 2058) (by change n - 2058 < 48; omega)
              rwa [show 2058 + (n - 2058) = n by omega] at hc
      ·
        by_cases h2298 : n < 2298
        ·
          by_cases h2202 : n < 2202
          ·
            by_cases h2154 : n < 2154
            ·
              have hc := useBlock block2106 (n - 2106) (by change n - 2106 < 48; omega)
              rwa [show 2106 + (n - 2106) = n by omega] at hc
            ·
              have hc := useBlock block2154 (n - 2154) (by change n - 2154 < 48; omega)
              rwa [show 2154 + (n - 2154) = n by omega] at hc
          ·
            by_cases h2250 : n < 2250
            ·
              have hc := useBlock block2202 (n - 2202) (by change n - 2202 < 48; omega)
              rwa [show 2202 + (n - 2202) = n by omega] at hc
            ·
              have hc := useBlock block2250 (n - 2250) (by change n - 2250 < 48; omega)
              rwa [show 2250 + (n - 2250) = n by omega] at hc
        ·
          by_cases h2394 : n < 2394
          ·
            by_cases h2346 : n < 2346
            ·
              have hc := useBlock block2298 (n - 2298) (by change n - 2298 < 48; omega)
              rwa [show 2298 + (n - 2298) = n by omega] at hc
            ·
              have hc := useBlock block2346 (n - 2346) (by change n - 2346 < 48; omega)
              rwa [show 2346 + (n - 2346) = n by omega] at hc
          ·
            by_cases h2442 : n < 2442
            ·
              have hc := useBlock block2394 (n - 2394) (by change n - 2394 < 48; omega)
              rwa [show 2394 + (n - 2394) = n by omega] at hc
            ·
              have hc := useBlock block2442 (n - 2442) (by change n - 2442 < 48; omega)
              rwa [show 2442 + (n - 2442) = n by omega] at hc
  ·
    by_cases h3258 : n < 3258
    ·
      by_cases h2874 : n < 2874
      ·
        by_cases h2682 : n < 2682
        ·
          by_cases h2586 : n < 2586
          ·
            by_cases h2538 : n < 2538
            ·
              have hc := useBlock block2490 (n - 2490) (by change n - 2490 < 48; omega)
              rwa [show 2490 + (n - 2490) = n by omega] at hc
            ·
              have hc := useBlock block2538 (n - 2538) (by change n - 2538 < 48; omega)
              rwa [show 2538 + (n - 2538) = n by omega] at hc
          ·
            by_cases h2634 : n < 2634
            ·
              have hc := useBlock block2586 (n - 2586) (by change n - 2586 < 48; omega)
              rwa [show 2586 + (n - 2586) = n by omega] at hc
            ·
              have hc := useBlock block2634 (n - 2634) (by change n - 2634 < 48; omega)
              rwa [show 2634 + (n - 2634) = n by omega] at hc
        ·
          by_cases h2778 : n < 2778
          ·
            by_cases h2730 : n < 2730
            ·
              have hc := useBlock block2682 (n - 2682) (by change n - 2682 < 48; omega)
              rwa [show 2682 + (n - 2682) = n by omega] at hc
            ·
              have hc := useBlock block2730 (n - 2730) (by change n - 2730 < 48; omega)
              rwa [show 2730 + (n - 2730) = n by omega] at hc
          ·
            by_cases h2826 : n < 2826
            ·
              have hc := useBlock block2778 (n - 2778) (by change n - 2778 < 48; omega)
              rwa [show 2778 + (n - 2778) = n by omega] at hc
            ·
              have hc := useBlock block2826 (n - 2826) (by change n - 2826 < 48; omega)
              rwa [show 2826 + (n - 2826) = n by omega] at hc
      ·
        by_cases h3066 : n < 3066
        ·
          by_cases h2970 : n < 2970
          ·
            by_cases h2922 : n < 2922
            ·
              have hc := useBlock block2874 (n - 2874) (by change n - 2874 < 48; omega)
              rwa [show 2874 + (n - 2874) = n by omega] at hc
            ·
              have hc := useBlock block2922 (n - 2922) (by change n - 2922 < 48; omega)
              rwa [show 2922 + (n - 2922) = n by omega] at hc
          ·
            by_cases h3018 : n < 3018
            ·
              have hc := useBlock block2970 (n - 2970) (by change n - 2970 < 48; omega)
              rwa [show 2970 + (n - 2970) = n by omega] at hc
            ·
              have hc := useBlock block3018 (n - 3018) (by change n - 3018 < 48; omega)
              rwa [show 3018 + (n - 3018) = n by omega] at hc
        ·
          by_cases h3162 : n < 3162
          ·
            by_cases h3114 : n < 3114
            ·
              have hc := useBlock block3066 (n - 3066) (by change n - 3066 < 48; omega)
              rwa [show 3066 + (n - 3066) = n by omega] at hc
            ·
              have hc := useBlock block3114 (n - 3114) (by change n - 3114 < 48; omega)
              rwa [show 3114 + (n - 3114) = n by omega] at hc
          ·
            by_cases h3210 : n < 3210
            ·
              have hc := useBlock block3162 (n - 3162) (by change n - 3162 < 48; omega)
              rwa [show 3162 + (n - 3162) = n by omega] at hc
            ·
              have hc := useBlock block3210 (n - 3210) (by change n - 3210 < 48; omega)
              rwa [show 3210 + (n - 3210) = n by omega] at hc
    ·
      by_cases h3642 : n < 3642
      ·
        by_cases h3450 : n < 3450
        ·
          by_cases h3354 : n < 3354
          ·
            by_cases h3306 : n < 3306
            ·
              have hc := useBlock block3258 (n - 3258) (by change n - 3258 < 48; omega)
              rwa [show 3258 + (n - 3258) = n by omega] at hc
            ·
              have hc := useBlock block3306 (n - 3306) (by change n - 3306 < 48; omega)
              rwa [show 3306 + (n - 3306) = n by omega] at hc
          ·
            by_cases h3402 : n < 3402
            ·
              have hc := useBlock block3354 (n - 3354) (by change n - 3354 < 48; omega)
              rwa [show 3354 + (n - 3354) = n by omega] at hc
            ·
              have hc := useBlock block3402 (n - 3402) (by change n - 3402 < 48; omega)
              rwa [show 3402 + (n - 3402) = n by omega] at hc
        ·
          by_cases h3546 : n < 3546
          ·
            by_cases h3498 : n < 3498
            ·
              have hc := useBlock block3450 (n - 3450) (by change n - 3450 < 48; omega)
              rwa [show 3450 + (n - 3450) = n by omega] at hc
            ·
              have hc := useBlock block3498 (n - 3498) (by change n - 3498 < 48; omega)
              rwa [show 3498 + (n - 3498) = n by omega] at hc
          ·
            by_cases h3594 : n < 3594
            ·
              have hc := useBlock block3546 (n - 3546) (by change n - 3546 < 48; omega)
              rwa [show 3546 + (n - 3546) = n by omega] at hc
            ·
              have hc := useBlock block3594 (n - 3594) (by change n - 3594 < 48; omega)
              rwa [show 3594 + (n - 3594) = n by omega] at hc
      ·
        by_cases h3834 : n < 3834
        ·
          by_cases h3738 : n < 3738
          ·
            by_cases h3690 : n < 3690
            ·
              have hc := useBlock block3642 (n - 3642) (by change n - 3642 < 48; omega)
              rwa [show 3642 + (n - 3642) = n by omega] at hc
            ·
              have hc := useBlock block3690 (n - 3690) (by change n - 3690 < 48; omega)
              rwa [show 3690 + (n - 3690) = n by omega] at hc
          ·
            by_cases h3786 : n < 3786
            ·
              have hc := useBlock block3738 (n - 3738) (by change n - 3738 < 48; omega)
              rwa [show 3738 + (n - 3738) = n by omega] at hc
            ·
              have hc := useBlock block3786 (n - 3786) (by change n - 3786 < 48; omega)
              rwa [show 3786 + (n - 3786) = n by omega] at hc
        ·
          by_cases h3930 : n < 3930
          ·
            by_cases h3882 : n < 3882
            ·
              have hc := useBlock block3834 (n - 3834) (by change n - 3834 < 48; omega)
              rwa [show 3834 + (n - 3834) = n by omega] at hc
            ·
              have hc := useBlock block3882 (n - 3882) (by change n - 3882 < 48; omega)
              rwa [show 3882 + (n - 3882) = n by omega] at hc
          ·
            by_cases h3978 : n < 3978
            ·
              have hc := useBlock block3930 (n - 3930) (by change n - 3930 < 48; omega)
              rwa [show 3930 + (n - 3930) = n by omega] at hc
            ·
              have hc := useBlock block3978 (n - 3978) (by change n - 3978 < 23; omega)
              rwa [show 3978 + (n - 3978) = n by omega] at hc

end OMA.A227923_3Window

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1.H1 :=
  OMA.A227923_3Window.solve
