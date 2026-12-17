/- Reading edition
Restricts a valuation along an algebraic extension and descends the adapted valuation basis to
the smaller field. Uses this restriction to obtain the period representation of the chart bounds.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.AdditionalResults.V.ValuationAdaptedBasisProperties
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.AdditionalResults.A.AdaptedValuationTransport

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightBaseChange.W
open IntermediateField Set UniformBounds2 UniformPoints2.W
open BoundContext (Over)
open scoped Classical
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
theorem over_comap_algebraMap {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c =>
  show algebraMap F K (algebraMap k F c) ∈ O from IsScalarTower.algebraMap_apply k F K c ▸ o c
omit [Field k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] in
theorem exists_base_element_valuation_lt_one [Algebra.IsAlgebraic F K] (O : ValuationSubring K) {x : K} (n : x ≠ 0) (h : O.valuation x < 1) : ∃ π ≠ (0 : F), O.valuation (algebraMap F K π) < 1 := by
  by_contra! q
  have all : ∀ c, algebraMap F K c ∈ O := fun c => by
    rcases eq_or_ne c 0 with rfl | c0
    · rw [map_zero]; exact O.zero_mem
    · have := q _ (inv_ne_zero c0)
      rw [map_inv₀, map_inv₀, one_le_inv₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
      exact (O.valuation_le_one_iff _).1 this
  obtain ⟨p, m, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) x⁻¹).isIntegral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K) (x := x⁻¹)).1
    ⟨p.map ((algebraMap F K).codRestrict O all), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
  have : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (hy ▸ y.2)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n)] at this
  exact this.not_gt h
theorem adapted_valuation_basis_comap [Fintype σ] [DecidableEq σ] [Algebra.IsAlgebraic F K] {A : Finset F} {O : ValuationSubring K} (h : HasAdaptedValuationBasis k σ (A.image (algebraMap F K)) O) :
    HasAdaptedValuationBasis k σ A (O.comap (algebraMap F K)) := by
  obtain ⟨m, u, i, d, hu⟩ := h
  obtain ⟨π, z, p⟩ := exists_base_element_valuation_lt_one (F := F) O (d.1.1.ne_zero i) d.2.1
  have : ∀ l, ∃ w, (l ≠ i → w ∈ A) ∧ algebraMap F K w = Function.update u i (algebraMap F K π) l := fun l => by
    rcases eq_or_ne l i with rfl | n
    · exact ⟨π, fun q => absurd rfl q, by rw [Function.update_self]⟩
    · obtain ⟨w, a, b⟩ := Finset.mem_image.1 (hu l n)
      exact ⟨w, fun _ => a, by rw [Function.update_of_ne n, b]⟩
  choose w hValuationLtOne hwMapEqUpdate using this
  have d' := AdaptedBasisBounds.update_transcendence_coordinate d ((map_ne_zero _).2 z) p
  rw [← funext hwMapEqUpdate] at d'
  refine ⟨fun b q => m _ (Finset.mem_image_of_mem _ q), w, i, ⟨.of_comp (IsScalarTower.toAlgHom k F K) (algebraMap F K).injective d'.1,
    (AdaptedValuationTransport.ScaledPrimitiveForm.composeLeft O _).lt_one_iff_lt_one.2 d'.2.1, fun P a b => (AdaptedValuationTransport.ScaledPrimitiveForm.composeLeft O _).eq_one_iff_eq_one.2 ?_⟩, hValuationLtOne⟩
  rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
  exact d'.2.2 P a b
theorem approximable_family_of_finite_extension (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (supportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) (supported_log_derivative_bounds : UniformPoints2.W.LocalApproximationEstimates) : UniformPoints2.W.ApproximableFamilyFiniteExtension := by
  intro k F K _ _ _ _ _ _ _ _ fin n T₀ Ξ T hExists un O o
  obtain ⟨A, β, h, sub, mem, hHeightBound⟩ := hExists _ (over_comap_algebraMap o)
  obtain ⟨D, f, hD⟩ := hHeightBound.shiftDerivation
  have fg : FinitelyGeneratedExtension k K := FinitelyGeneratedExtension.trans f.fg (fg_top F K)
  obtain ⟨D', f', -⟩ := (hDualDerivations k K fg (Fin n) _ f.tb.algebraMap_comp).1
  have cm : ∀ a x, D' a (algebraMap F K x) = algebraMap F K (D a x) := ValuationDescent2.composeLeft (F := k) (IsScalarTower.toAlgHom k F K) f.tb f.dual f'.dual
  have im : ∀ {b}, b ∈ A → algebraMap F K b ∈ A.image (algebraMap F K) := Finset.mem_image_of_mem _
  have up : ∀ {a}, IntegralOverPlaces k A a → IntegralOverPlaces k (A.image (algebraMap F K)) (algebraMap F K a) := fun q O o m => q _ (over_comap_algebraMap o) fun b c => m _ (im c)
  have u1 : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A.image (algebraMap F K), b ∈ O) → O.valuation (algebraMap F K β) = 1 →
      ∀ τ ∈ T₀ ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun O o m e τ t =>
    (AdaptedValuationTransport.ScaledPrimitiveForm.composeLeft O _).eq_one_iff_eq_one.1 (hHeightBound.unit _ (over_comap_algebraMap o) (fun b c => m _ (im c)) ((AdaptedValuationTransport.ScaledPrimitiveForm.composeLeft O _).eq_one_iff_eq_one.2 e) τ t)
  have hDeriv : ∀ i, IntegralOverPlaces k (A.image (algebraMap F K)) (algebraMap F K (h i) * D' i (algebraMap F K β) / algebraMap F K β) := fun i => by
    rw [cm, ← map_mul, ← map_div₀]
    exact up (hD i).1
  refine ⟨A.image (algebraMap F K), algebraMap F K β, algebraMap F K ∘ h, by rw [Finset.coe_image]; exact image_mono sub, Finset.forall_mem_image.2 mem,
    ⟨im hHeightBound.mem.1, (map_ne_zero _).2 hHeightBound.mem.2.1, fun i => im (hHeightBound.mem.2.2 i)⟩, fun O o m e τ t => ?_, D', f', fun i => ⟨hDeriv i, fun a ha => ?_⟩⟩
  · rcases t with t | ⟨i, rfl⟩
    · exact (un O o fun τ t => u1 O o m e τ (.inl t)).2 τ t
    · exact u1 O o m e _ (.inr ⟨i, rfl⟩)
  refine supportFromAdaptedValuations k K fg (Fin n) _ D' f' _ ⟨fun x => ?_⟩ _ fun O pa => ?_
  · exact (f'.tb.isAlgebraic_field.1 x).tower_top_of_subalgebra_le (A := (adjoin k (range (algebraMap F K ∘ h))).toSubalgebra) (B := (adjoin k _).toSubalgebra)
      (adjoin.mono k _ _ (range_subset_iff.2 fun i => im (hHeightBound.mem.2.2 i)))
  have o : Over k O := let ⟨u, i, d, _⟩ := pa.2; (hAdaptedBasisProps k K fg (Fin n) O u i d).1.2
  rcases ((O.valuation_le_one_iff _).2 (pa.1 _ (im hHeightBound.mem.1))).lt_or_eq with e | e
  · refine (O.valuation_le_one_iff _).1 (((hValuationCancellation k K fg (Fin n) _ O (algebraMap F K (h i) • D' i) pa).2 _ ((map_ne_zero _).2 hHeightBound.mem.2.1) e
      (Finset.forall_mem_image.2 fun b c => ?_) (hDeriv i O o pa.1) a).trans ((O.valuation_le_one_iff _).2 (ha O o pa.1)))
    rw [Derivation.smul_apply, smul_eq_mul, cm, ← map_mul]
    exact up ((hD i).2 b fun _ _ m => m b c) O o pa.1
  · obtain ⟨-, D₁, f₁, hOne⟩ := ((supported_log_derivative_bounds k F f.fg (Fin n) h D f T₀ A β hHeightBound).2 _ (adapted_valuation_basis_comap pa)).1 ((AdaptedValuationTransport.ScaledPrimitiveForm.composeLeft O _).eq_one_iff_eq_one.2 e)
    obtain rfl := (hDualDerivations k F f.fg (Fin n) h f.tb).1.unique f f₁
    refine O.mul_mem _ _ (pa.1 _ (im (hHeightBound.mem.2.2 i))) ((un O o fun τ t => u1 O o pa.1 e τ (.inl t)).1 ((D' i).restrictScalars ℤ) ?_ a trivial (ha O o pa.1))
    rintro _ ⟨x, rfl⟩ m
    exact (cm i x).symm ▸ hOne i x trivial m
end UniformPoints2.HeightBaseChange.W
