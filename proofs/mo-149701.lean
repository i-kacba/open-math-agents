import OMAStatements.S_mo_149701

-- The obstruction equation is the one in the MathOverflow answer at /a/152688.

private theorem exactLift {R A B C V : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (he : Function.Exact f g) (d : V →ₗ[R] B) (hd : g.comp d = 0) :
    ∃ u : V →ₗ[R] A, f.comp u = d := by
  let restricted := d.codRestrict (LinearMap.range f) (fun x =>
    LinearMap.mem_range.mpr ((he (d x)).mp (DFunLike.congr_fun hd x)))
  let e := LinearEquiv.ofInjective f hf
  refine ⟨e.symm.toLinearMap.comp restricted, ?_⟩
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply (restricted x))

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _
    f g k h γ β α hf hfg hk hkh hleft hright
  have left (a : A) : β (f a) = k (γ a) := DFunLike.congr_fun hleft a
  have right (b : B) : h (β b) = α (g b) := DFunLike.congr_fun hright b
  have fg (a : A) : g (f a) = 0 := (hfg (f a)).mpr ⟨a, rfl⟩
  have kh (d : D) : h (k d) = 0 := (hkh (k d)).mpr ⟨d, rfl⟩
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨⟨s, t, hs, ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    have hs_diff : g.comp (s - s₀) = 0 := by
      ext x
      change g (s x - s₀ x) = 0
      rw [map_sub, show g (s x) = x from DFunLike.congr_fun hs x,
        show g (s₀ x) = x from DFunLike.congr_fun hs₀ x, sub_self]
    have ht_diff : h.comp (t - t₀) = 0 := by
      ext x
      change h (t x - t₀ x) = 0
      rw [map_sub, show h (t x) = x from DFunLike.congr_fun ht x,
        show h (t₀ x) = x from DFunLike.congr_fun ht₀ x, sub_self]
    have hσ_diff : h.comp (β.comp s₀ - t₀.comp α) = 0 := by
      ext x
      change h (β (s₀ x) - t₀ (α x)) = 0
      rw [map_sub, right, show g (s₀ x) = x from DFunLike.congr_fun hs₀ x,
        show h (t₀ (α x)) = α x from DFunLike.congr_fun ht₀ (α x), sub_self]
    obtain ⟨u, hu⟩ := exactLift f g hf hfg (s - s₀) hs_diff
    obtain ⟨v, hv⟩ := exactLift k h hk hkh (t - t₀) ht_diff
    obtain ⟨σ, hσ⟩ := exactLift k h hk hkh (β.comp s₀ - t₀.comp α) hσ_diff
    refine ⟨σ, hσ, u, v, ?_⟩
    ext x
    apply hk
    change k (γ (u x) + σ x) = k (v (α x))
    rw [map_add, ← left, show f (u x) = s x - s₀ x from DFunLike.congr_fun hu x,
      map_sub, show k (σ x) = β (s₀ x) - t₀ (α x) from DFunLike.congr_fun hσ x,
      show k (v (α x)) = t (α x) - t₀ (α x) from DFunLike.congr_fun hv (α x),
      show β (s x) = t (α x) from DFunLike.congr_fun hst x]
    abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, obstruction⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := obstruction s₀ t₀ hs₀ ht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · ext x
      change g (s₀ x + f (u x)) = x
      rw [map_add, fg, add_zero]
      exact DFunLike.congr_fun hs₀ x
    · ext x
      change h (t₀ x + k (v x)) = x
      rw [map_add, kh, add_zero]
      exact DFunLike.congr_fun ht₀ x
    · ext x
      change β (s₀ x + f (u x)) = t₀ (α x) + k (v (α x))
      have huvx : k (γ (u x) + σ x) = k (v (α x)) :=
        congrArg (fun d => k d) (DFunLike.congr_fun huv x)
      rw [map_add, show k (σ x) = β (s₀ x) - t₀ (α x) from DFunLike.congr_fun hσ x] at huvx
      rw [map_add, left, ← huvx]
      abel
