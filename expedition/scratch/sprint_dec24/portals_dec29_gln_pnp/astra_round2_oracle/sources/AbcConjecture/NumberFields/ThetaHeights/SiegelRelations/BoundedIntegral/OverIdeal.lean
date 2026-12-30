module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Filter Topology

private lemma exists_point_of_isMaximal (B : Type) [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (M : Ideal B) [M.IsMaximal] :
    ∃ y : B →ₐ[ℂ] ℂ, ∀ b ∈ M, y b = 0 := by
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (B ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M)
      (Ideal.Quotient.mkₐ_surjective ℂ M)
  have := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ M)
  let e : ℂ ≃ₐ[ℂ] B ⧸ M := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), fun b hb => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hb]

private lemma exists_monic_zero (A : Type) [CommRing A] [Nontrivial A] (I : Ideal A) :
    ∃ p : Polynomial A, p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧
      p.eval 0 = 0 := by
  refine ⟨Polynomial.X, Polynomial.monic_X, fun i => ?_, by simp⟩
  rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.natDegree_X]

public theorem boundedIntegralIdealOf_holds : BoundedIntegralIdealOf := by
  intro hSmallSpreadSmallDefect hUnit A _ _ _ _ m s r h C hh hbound
  by_cases hr : r = 0
  · subst hr
    exact exists_monic_zero A _
  set K := FractionRing A
  set x : Fin m → K := fun j => algebraMap A K (s j) / algebraMap A K r with hx
  by_cases hI : Ideal.span (Set.range fun j =>
      (⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin A (Set.range x))) = ⊤
  · exact hUnit A m s r hr hI
  exfalso
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  have : Algebra.FiniteType A (Algebra.adjoin A (Set.range x)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.2 ⟨_, Set.finite_range x, rfl⟩)
  have : Algebra.FiniteType ℂ (Algebra.adjoin A (Set.range x)) :=
    Algebra.FiniteType.trans (S := A) inferInstance this
  obtain ⟨y₀, hy₀⟩ := exists_point_of_isMaximal _ M
  have hK : ∀ a : A, a ≠ 0 → algebraMap A K a ≠ 0 := fun a ha =>
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  set u : K := (algebraMap A K (h * r))⁻¹ with hu
  set T := Algebra.adjoin A (insert u (Set.range x)) with hT
  have hle : Algebra.adjoin A (Set.range x) ≤ T := Algebra.adjoin_mono (Set.subset_insert _ _)
  have : Algebra.FiniteType A T :=
    (Subalgebra.fg_iff_finiteType _).mp
      (Subalgebra.fg_def.2 ⟨_, (Set.finite_range x).insert u, rfl⟩)
  have : Algebra.FiniteType ℂ T := Algebra.FiniteType.trans (S := A) inferInstance this
  let ι : Algebra.adjoin A (Set.range x) →ₐ[ℂ] T :=
    (Subalgebra.inclusion hle).restrictScalars ℂ
  obtain ⟨xs, -, hxs⟩ := hSmallSpreadSmallDefect (Algebra.adjoin A (Set.range x)) T ι
    (Subalgebra.inclusion_injective hle) 1 one_ne_zero y₀
  let xb : Fin m → Algebra.adjoin A (Set.range x) :=
    fun j => ⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hlim : Tendsto (fun n => C * ∑ j, ‖xs n (ι (xb j))‖) atTop (𝓝 0) := by
    have h0 : ∀ j, y₀ (xb j) = 0 := fun j => hy₀ _ (hIM (Ideal.subset_span ⟨j, rfl⟩))
    have := (tendsto_finsetSum (Finset.univ : Finset (Fin m))
      fun j _ => ((hxs (xb j)).norm)).const_mul C
    simpa [h0] using this
  have hge : ∀ n, 1 ≤ C * ∑ j, ‖xs n (ι (xb j))‖ := by
    intro n
    let φ : A →ₐ[ℂ] ℂ := (xs n).comp (IsScalarTower.toAlgHom ℂ A T)
    have hφ : ∀ a, φ a = xs n (algebraMap A T a) := fun a => rfl
    have hunit :
        algebraMap A T (h * r) * ⟨u, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ = 1 := by
      apply Subtype.ext
      simp only [hu, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
      exact mul_inv_cancel₀ (hK _ (mul_ne_zero hh hr))
    have hφhr : φ (h * r) ≠ 0 := by
      intro h0
      have := congrArg (xs n) hunit
      rw [map_mul, ← hφ, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have hφr : φ r ≠ 0 := fun h0 => hφhr (by rw [map_mul, h0, mul_zero])
    have hφh : φ h ≠ 0 := fun h0 => hφhr (by rw [map_mul, h0, zero_mul])
    have hs : ∀ j, φ (s j) = φ r * xs n (ι (xb j)) := by
      intro j
      rw [hφ, hφ, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ι, xb,
        AlgHom.coe_restrictScalars', Subalgebra.coe_inclusion, hx]
      rw [mul_div_cancel₀ _ (hK r hr)]
    have hb := hbound φ hφh
    simp only [hs, norm_mul] at hb
    rw [← Finset.mul_sum, mul_left_comm] at hb
    have hpos : 0 < ‖φ r‖ := norm_pos_iff.mpr hφr
    exact le_of_mul_le_mul_left (by simpa using hb) hpos
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  exact absurd (hge n) (not_le.mpr hn)

end AbcNumberFields.ThetaHeights
