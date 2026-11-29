import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1
import Mathlib

/-! A small-doubling subset in a bounded-rank progression cannot be both large and free of five collinear points. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1_H1_R1

open EuclideanGeometry Finset
open scoped Pointwise BigOperators Classical

private theorem line_cap (A : Finset ℝ²) (hA : NonCollinearFor 5 (A : Set ℝ²))
    (S : Finset ℝ²) (hS : S ⊆ A) (b v : ℝ²)
    (h : ∀ x ∈ S, ∃ t : ℝ, x = t • v + b) : S.card ≤ 4 := by
  classical
  by_contra! hn
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  exact hA (T : Set ℝ²) (show (T : Set ℝ²) ⊆ A from fun _ hx => hS (hT hx))
    T.finite_toSet (by simpa using hcard) (by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      exact ⟨b, v, fun x hx => h x (hT hx)⟩)

/-- Slice the coefficient box along one axis. Each fiber contains at most four
distinct points, whether or not the box parametrization is injective. -/
private theorem side_bound (A : Finset ℝ²) (hA : NonCollinearFor 5 (A : Set ℝ²))
    {r : ℕ} (L : Fin r → ℕ) (b : ℝ²) (v : Fin r → ℝ²)
    (cov : ∀ p ∈ A, ∃ u : (i : Fin r) → Fin (L i), p = b + ∑ i, (u i : ℝ) • v i)
    (i : Fin r) : A.card * L i ≤ 4 * ∏ j, L j := by
  classical
  by_cases ha : A.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  obtain ⟨p₀, hp₀⟩ := ha
  obtain ⟨u₀, -⟩ := cov p₀ hp₀
  let u (p : ℝ²) : (j : Fin r) → Fin (L j) :=
    if hp : p ∈ A then (cov p hp).choose else u₀
  have hu (p : ℝ²) (hp : p ∈ A) : p = b + ∑ j, (u p j : ℝ) • v j := by
    simpa [u, hp] using (cov p hp).choose_spec
  let π (p : ℝ²) (j : {j : Fin r // j ≠ i}) : Fin (L j) := u p j
  let J := (Finset.univ : Finset (Fin r)).erase i
  have hJ (j : Fin r) : j ∈ J ↔ j ≠ i := by simp [J]
  have hcount := Finset.card_le_mul_card_image_of_maps_to
    (s := A) (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) 4 (by
      intro w _
      apply line_cap A hA _ (Finset.filter_subset _ _)
        (b + ∑ j : {j : Fin r // j ≠ i}, (w j : ℝ) • v j) (v i)
      intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      refine ⟨(u p i : ℝ), ?_⟩
      have he' (j : {j : Fin r // j ≠ i}) : u p j = w j := congrFun he j
      calc
        p = b + ∑ j, (u p j : ℝ) • v j := hu p hp
        _ = b + ((∑ j ∈ J, (u p j : ℝ) • v j) + (u p i : ℝ) • v i) := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        _ = _ := by rw [Finset.sum_subtype J hJ]; simp_rw [he']; abel)
  have hc : A.card ≤ 4 * ∏ j ∈ J, L j := by
    simpa [Fintype.card_pi, Finset.prod_subtype J hJ L] using hcount
  calc
    A.card * L i ≤ (4 * ∏ j ∈ J, L j) * L i := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [Nat.mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- Mixed Balog--Szemerédi--Gowers, in the large-subset small-doubling formulation. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 0 < K ∧ ∀ X Y : Finset ℝ²,
    X.Nonempty → Y.card = X.card → ε * (X.card : ℝ)^3 ≤ (Finset.addEnergy X Y : ℝ) →
    ∃ A ⊆ X, X.card ≤ K * A.card ∧ (A + A).card ≤ K * A.card

/-- The torsion-free Freiman theorem, with separate bounds for rank and volume.
The displayed parametrization only needs to cover the set. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C R : ℕ, ∀ A : Finset ℝ², A.Nonempty →
    (A + A).card ≤ K * A.card → ∃ r ≤ R, ∃ L : Fin r → ℕ,
    (∏ i, L i) ≤ C * A.card ∧ ∃ b : ℝ², ∃ v : Fin r → ℝ²,
    ∀ p ∈ A, ∃ u : (i : Fin r) → Fin (L i),
      p = b + ∑ i, (u i : ℝ) • v i

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro hb hf ε he
  obtain ⟨K, hK, hbs⟩ := hb ε he
  obtain ⟨C, R, hfr⟩ := hf K hK
  let B := 4 * C + 1
  refine ⟨K * B ^ R + 1, ?_⟩
  intro X Y hX hY hx _
  by_contra! hE
  have hpos : 0 < X.card := by omega
  obtain ⟨A, hAX, hlarge, hsmall⟩ := hbs X Y (Finset.card_pos.mp hpos) hY hE
  have ha : 0 < A.card := by by_contra! hz; rw [show A.card = 0 by omega] at hlarge; omega
  obtain ⟨r, hr, L, hvol, b, v, cov⟩ := hfr A (Finset.card_pos.mp ha) hsmall
  have sides (i : Fin r) : L i ≤ B := by
    have hs := side_bound A (hx.subset hAX) L b v cov i
    have h := hs.trans (Nat.mul_le_mul_left 4 hvol)
    rw [← Nat.mul_assoc, Nat.mul_comm (4*C)] at h
    exact (Nat.le_of_mul_le_mul_left h ha).trans (by dsimp [B]; omega)
  have hfit : A.card ≤ ∏ i, L i := by
    let box := (Finset.univ : Finset ((i : Fin r) → Fin (L i))).image
      (fun u => b + ∑ i, (u i : ℝ) • v i)
    have hsub : A ⊆ box := by
      intro p hp
      obtain ⟨u, he⟩ := cov p hp
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, he.symm⟩
    exact (Finset.card_le_card hsub).trans (by
      simpa [Fintype.card_pi] using Finset.card_image_le (s := Finset.univ)
        (f := fun (u : (i : Fin r) → Fin (L i)) => b + ∑ i, (u i : ℝ) • v i))
  have hv : (∏ i, L i) ≤ B^r := by
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (g := fun _ : Fin r => B)
      (fun i _ => sides i))
  have hp : B ^ r ≤ B ^ R := Nat.pow_le_pow_right (by dsimp [B]; omega) hr
  have := hlarge.trans (Nat.mul_le_mul_left K (hfit.trans (hv.trans hp)))
  omega


end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1_H1_R1
