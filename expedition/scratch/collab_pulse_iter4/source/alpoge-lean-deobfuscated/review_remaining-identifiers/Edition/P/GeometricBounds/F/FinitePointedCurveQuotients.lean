/- Reading edition
Uses finiteness over a singly generated subalgebra to show that quotients of pointed curve
algebras by nonzero ideals are finite dimensional.
-/

import P.GeometricBounds.D.DivisorHeightReductionFramework

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2

private lemma finite_quotient_of_aeval_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] (y : R)
    (hy : Algebra.adjoin K {y} = ⊤) (J : Ideal R) (p : Polynomial K) (hp : p ≠ 0)
    (hAevalMem9 : Polynomial.aeval y p ∈ J) : Module.Finite K (R ⧸ J) := by
  set z := Ideal.Quotient.mkₐ K J y
  have hz : IsIntegral K z := by
    refine (IsAlgebraic.isIntegral ⟨p, hp, ?_⟩)
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hAevalMem9
  have htop : Algebra.adjoin K {z} = ⊤ := by
    rw [show ({z} : Set (R ⧸ J)) = Ideal.Quotient.mkₐ K J '' {y} by simp [z], Algebra.adjoin_image, hy,
      Algebra.map_top, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective K J
  have : Module.Finite K (Algebra.adjoin K {z}) := hz.fg_adjoin_singleton |> Module.Finite.iff_fg.mpr
  rw [htop] at this
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := K) (A := R ⧸ J)).toLinearEquiv

private lemma finite_quotient_of_finite_over_adjoin {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y : A) [Module.Finite (Algebra.adjoin K {y}) A] (I : Ideal A) (hI : I ≠ ⊥) : Module.Finite K (A ⧸ I) := by
  set S := Algebra.adjoin K {y}
  set J : Ideal S := I.comap (algebraMap S A)
  have hJNeBot : J ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact Ideal.under_ne_bot_of_integral_mem hx0 hxI (Algebra.IsIntegral.isIntegral x)
  obtain ⟨c, hcMem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJNeBot
  have hcRange : (c : A) ∈ Set.range (Polynomial.aeval (R := K) y) := by
    rw [← AlgHom.coe_range, ← Algebra.adjoin_singleton_eq_range_aeval]
    exact c.2
  obtain ⟨p, hp⟩ := hcRange
  set y' : S := ⟨y, Algebra.self_mem_adjoin_singleton K y⟩
  have hpc : Polynomial.aeval y' p = c := by
    apply Subtype.val_injective
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply S.val y' p).symm
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hpc, map_zero])
  have hy' : Algebra.adjoin K {y'} = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, Set.image_singleton, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Module.Finite K (S ⧸ J) := finite_quotient_of_aeval_mem y' hy' J p hp0 (hpc ▸ hcMem)
  have : I.LiesOver J := ⟨rfl⟩
  exact Module.Finite.trans (S ⧸ J) (A ⧸ I)

theorem finite_quotient_from_cells : FiniteQuotientFromCells := by
  intro cells F _ g A I hA hI
  obtain ⟨-, hValEq, hGapLe⟩ := hA
  have hExact := cells.order_zero_constant_coeff.hMinimalVectors F g A
  obtain ⟨C, hC, -, hAdjoinEq⟩ := hExact.1 hValEq hGapLe
  have hMonicPole : Genus2.IsMonicPole (2 * g + 1) (C.f (2 * g + 1)) :=
    (cells.order_zero_constant_coeff.hReduce F g C hC).2.1 _ (by omega)
  have hmem : C.f (2 * g + 1) ∈ A := hAdjoinEq ▸ Algebra.subset_adjoin ⟨_, rfl⟩
  obtain ⟨hfin, -⟩ := (hExact.2 C hC hAdjoinEq).2.2 (2 * g + 1) ⟨_, hmem⟩ hMonicPole (by omega)
  exact finite_quotient_of_finite_over_adjoin (⟨_, hmem⟩ : A) I hI

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2
