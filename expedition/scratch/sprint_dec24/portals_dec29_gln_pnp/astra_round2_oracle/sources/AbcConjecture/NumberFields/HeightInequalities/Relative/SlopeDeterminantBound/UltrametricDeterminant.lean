import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeDeterminantBound.Statements

namespace AbcNumberFields.Relative

theorem detUltra : DetUltra := by
  intro L _ v s N b hv hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := hv.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have hsign : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, hsign, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end AbcNumberFields.Relative
