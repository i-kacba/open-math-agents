import OMAStatements.S_mo_424656

open Ordinal Cardinal Set

namespace OMAOrdinalCollapse

open OMA.S_mo_424656

universe u

private theorem hull_mono {a b c : Ordinal.{u}} {prev : ∀ x < a, Ordinal.{u}}
    (h : b ≤ c) {x : Ordinal.{u}} (hx : Hull a b prev x) : Hull a c prev x := by
  induction hx with
  | seed hx => exact .seed (hx.trans_le h)
  | zero => exact .zero
  | big => exact .big
  | add _ _ hy hz => exact .add hy hz
  | power _ hy => exact .power hy
  | earlier hy _ hz => exact .earlier hy hz

private def closureStep (a : Ordinal.{u}) (prev : ∀ x < a, Ordinal.{u})
    (s : Set Ordinal.{u}) : Set Ordinal.{u} :=
  ((s ∪ Set.image2 (· + ·) s s) ∪ ((fun x => ω ^ x) '' s)) ∪
    ((fun x : Set.Iio a => prev x.1 x.2) '' (Subtype.val ⁻¹' s))

private theorem countable_hull {a b : Ordinal.{u}} (prev : ∀ x < a, Ordinal.{u})
    (hb : b < ω₁) : {x | Hull a b prev x}.Countable := by
  let stages : ℕ → Set Ordinal.{u} :=
    Nat.rec (insert 0 (insert ω₁ (Iio b))) (fun _ s => closureStep a prev s)
  have step (n : ℕ) : stages (n + 1) = closureStep a prev (stages n) := rfl
  have mono : Monotone stages := monotone_nat_of_le_succ fun n x hx =>
    Or.inl (Or.inl (Or.inl hx))
  have hstage : ∀ n, (stages n).Countable := by
    intro n
    induction n with
    | zero =>
      have hc : (Iio b).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
        exact Cardinal.lift_le_aleph0.mpr (Cardinal.lt_aleph_one_iff.mp
          (Cardinal.lt_omega_iff_card_lt.mp hb))
      exact (hc.insert _).insert _
    | succ n ih =>
      rw [step]
      exact ((ih.union (ih.image2 ih _)).union (ih.image _)).union
        ((ih.preimage Subtype.val_injective).image _)
  refine (Set.countable_iUnion hstage).mono ?_
  intro x hx
  change Hull a b prev x at hx
  rw [Set.mem_iUnion]
  induction hx with
  | seed hy => exact ⟨0, Or.inr (Or.inr hy)⟩
  | zero => exact ⟨0, Or.inl rfl⟩
  | big => exact ⟨0, Or.inr (Or.inl rfl)⟩
  | add _ _ ihj ihk =>
    obtain ⟨j, hj⟩ := ihj
    obtain ⟨k, hk⟩ := ihk
    refine ⟨max j k + 1, ?_⟩
    rw [step]
    exact Or.inl (Or.inl (Or.inr
      ⟨_, mono (le_max_left j k) hj, _, mono (le_max_right j k) hk, rfl⟩))
  | power _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inl (Or.inr ⟨_, hn, rfl⟩)⟩
  | earlier hy _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, Or.inr ⟨⟨_, hy⟩, hn, rfl⟩⟩

private theorem candidates_nonempty (a : Ordinal.{u}) (prev : ∀ x < a, Ordinal.{u}) :
    (Candidates a prev).Nonempty := by
  let next (b : Ordinal.{u}) : Ordinal.{u} :=
    max b (⨆ x : {x | Hull a b prev x ∧ x < ω₁}, x.1 + 1)
  let stages : ℕ → Ordinal.{u} := Nat.rec 0 (fun _ b => next b)
  have step (n : ℕ) : stages (n + 1) = next (stages n) := rfl
  have mono : Monotone stages := monotone_nat_of_le_succ fun n => le_max_left _ _
  have hstage : ∀ n, stages n < ω₁ := by
    intro n
    induction n with
    | zero => exact Ordinal.omega_pos 1
    | succ n ih =>
      rw [step]
      let : Countable {x | Hull a (stages n) prev x ∧ x < ω₁} :=
        Set.countable_coe_iff.mpr ((countable_hull prev ih).mono fun x hx => hx.1)
      exact max_lt ih (Ordinal.iSup_lt_omega_one fun x =>
        (Cardinal.isSuccLimit_omega 1).add_one_lt x.2.2)
  let bound : Ordinal.{u} := ⨆ n, stages n
  have hbound : bound < ω₁ := Ordinal.iSup_lt_omega_one hstage
  have liftStage {x : Ordinal.{u}} (hx : Hull a bound prev x) :
      ∃ n, Hull a (stages n) prev x := by
    induction hx with
    | seed hx =>
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
      exact ⟨n, .seed hn⟩
    | zero => exact ⟨0, .zero⟩
    | big => exact ⟨0, .big⟩
    | add _ _ ihj ihk =>
      obtain ⟨j, hj⟩ := ihj
      obtain ⟨k, hk⟩ := ihk
      exact ⟨max j k, .add (hull_mono (mono (le_max_left j k)) hj)
        (hull_mono (mono (le_max_right j k)) hk)⟩
    | power _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, .power hn⟩
    | earlier hx _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, .earlier hx hn⟩
  refine ⟨bound, hbound, fun x hx => ⟨?_, Hull.seed⟩⟩
  intro h
  obtain ⟨n, hn⟩ := liftStage h
  let : Countable {x | Hull a (stages n) prev x ∧ x < ω₁} :=
    Set.countable_coe_iff.mpr ((countable_hull prev (hstage n)).mono fun x hx => hx.1)
  have hnext : x + 1 ≤ next (stages n) :=
    (Ordinal.le_iSup (fun y : {y | Hull a (stages n) prev y ∧ y < ω₁} => y.1 + 1)
      ⟨x, hn, hx⟩).trans (le_max_right _ _)
  exact (lt_add_one x).trans_le (hnext.trans (Ordinal.le_iSup stages (n + 1)))

private theorem collapse (a : Ordinal.{u}) : psi a < ω₁ ∧
    Ordinal.typein (α := C a (psi a)) (· < ·) ⟨ω₁, Hull.big⟩ =
      Ordinal.lift.{u+1} (psi a) := by
  let prev : ∀ x < a, Ordinal.{u} := fun x _ => psi x
  have heq : psi a = sInf (Candidates a prev) := by
    unfold psi
    rw [WellFounded.fix_eq]
    rfl
  have hc : psi a ∈ Candidates a prev := heq ▸ csInf_mem (candidates_nonempty a prev)
  refine ⟨hc.1, ?_⟩
  let top : C a (psi a) := ⟨ω₁, Hull.big⟩
  change Ordinal.typein (α := C a (psi a)) (· < ·) top = _
  rw [← Ordinal.type_Iio_lt, ← Ordinal.type_lt_Iio]
  let e : Set.Iio top ≃o Set.Iio (psi a) :=
    { toFun := fun x => ⟨x.1.1, (hc.2 _ x.2).mp x.1.2⟩
      invFun := fun x => ⟨⟨x.1, Hull.seed x.2⟩, x.2.trans hc.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.toRelIsoLT.ordinalType_congr

end OMAOrdinalCollapse

theorem OMA.solution : type_of% @OMA.S_mo_424656.main :=
  OMAOrdinalCollapse.collapse
