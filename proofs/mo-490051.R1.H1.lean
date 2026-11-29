import OMAReductions.R_mo_490051_R1
import Mathlib

/-! Union with the witness set sends members avoiding `k` injectively to
members containing `k`. Its disjointness condition gives the required
increase of at least one in cardinality. -/

open Finset

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  classical
  intro n F _ _ hUnion hWitness
  obtain ⟨B, hB, k, hk, hDisjoint⟩ := hWitness
  refine ⟨k, ?_⟩
  let S := F.filter fun A => k ∉ A
  let T := F.filter fun A => k ∈ A
  let f (A : Finset (Fin n)) := A ∪ B
  have apart (A : Finset (Fin n)) (hA : A ∈ S) : Disjoint A B :=
    hDisjoint A (mem_filter.mp hA).1 (mem_filter.mp hA).2
  have recover (A : Finset (Fin n)) (hA : A ∈ S) : f A \ B = A := by
    ext x
    simp only [f, mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨Or.inl h, fun hx => (disjoint_left.mp (apart A hA)) h hx⟩⟩
  have inj : Set.InjOn f (S : Set (Finset (Fin n))) := by
    intro A hA C hC heq
    rw [← recover A hA, ← recover C hC, heq]
  have subset : S.image f ⊆ T := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    exact mem_filter.mpr ⟨hUnion A (mem_filter.mp hA).1 B hB, mem_union.mpr (Or.inr hk)⟩
  have positive : 1 ≤ B.card := card_pos.mpr ⟨k, hk⟩
  change (∑ A ∈ S, (A.card + 1)) ≤ ∑ A ∈ T, A.card
  calc
    (∑ A ∈ S, (A.card + 1)) ≤ ∑ A ∈ S, (f A).card := by
      apply sum_le_sum
      intro A hA
      rw [show f A = A ∪ B from rfl, card_union_of_disjoint (apart A hA)]
      omega
    _ = ∑ C ∈ S.image f, C.card := (sum_image inj).symm
    _ ≤ ∑ A ∈ T, A.card := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
