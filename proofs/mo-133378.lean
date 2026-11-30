import OMAStatements.S_mo_133378

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N hM hN
  let _ : FiniteDimensional k M := hM
  let _ : FiniteDimensional k N := hN
  let _ : Projective M := inferInstance
  let _ : FiniteDimensional k (M ⟶ N) :=
    (ModuleCat.homLinearEquiv (S := k) (M := M) (N := N)).symm.finiteDimensional
  let _ : FiniteDimensional k (Ext M N 0) :=
    (Ext.linearEquiv₀ (R := k) (X := M) (Y := N)).symm.finiteDimensional
  let b := Module.finBasis k (Ext M N 0)
  refine ⟨Module.finrank k (Ext M N 0), fun _ => 0, b, ?_⟩
  intro U hgen hcomp n
  apply top_unique
  intro x _
  cases n with
  | zero =>
    rw [← b.sum_repr x]
    apply AddSubgroup.sum_mem
    intro i _
    simpa [Ext.mk₀_smul] using
      hcomp 0 0 (Ext.mk₀ (b.repr x i • 𝟙 M)) (b i) (hgen i)
  | succ n =>
    rw [Ext.eq_zero_of_projective x]
    exact (U (n + 1)).zero_mem
