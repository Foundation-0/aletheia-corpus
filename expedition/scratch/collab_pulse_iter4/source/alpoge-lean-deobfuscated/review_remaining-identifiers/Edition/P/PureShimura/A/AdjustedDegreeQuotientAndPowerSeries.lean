/- Reading edition
Shows group points are Lie automorphisms when coprime integers are invertible, and
combines many inputs to prove quotients of adjusted degree relations and their lifting
from constant terms to power series.
-/

import P.PureShimura.P.PowerSeriesCongruenceLiftAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LargePrimeNormalizationBound
import P.PureShimura.P.PairConsistencyAndFrobeniusCharts
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : WeightedLieData n l} {μ : Fin l → ℤ}
def GroupPointsAreAutomorphisms : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ FiniteGrowthAlgebra.G e.H Λ (⊤ : Subring A), isAutomorphismMatrix e.H.L g
theorem group_points_are_automorphisms (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) : GroupPointsAreAutomorphisms := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp_of_const fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((fact_prime.coprime_iff_not_dvd.2 fun d => l.not_ge (fact_prime.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem group_points_automorphisms_of_adic : forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], TorsionApproximation p A → TriBits.TaggedIndex e.H e.μ A := fun _ _ g _ =>
  (normalized_inputs_for_large_primes g.hH.1).imp_of_const fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ fact_prime l (abs_weight_dot_le_one2 e.toTaggedSlotIndex)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p}
def AdjustedDegreeQuotient : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllLevels e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ levelCongruenceSet D p 3, ∀ κ₂ ∈ levelCongruenceSet D p 3,
  ∀ x₁ x₂ Γ (g : SquareMatrix e.s.N O), IsLiftedFrobeniusMatrix e a φ x G → IsUnit (weightOneMinor e.H e.μ G) → IsUnit g → exponentialTransportMatrix e N a a₁ κ₁ j x x₁ Γ →
    exponentialTransportMatrix e N a a₂ κ₂ j x x₂ (g * Γ) → exponentialTransportMatrix e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem adjusted_degree_quotient (w : boundedFiberWitnesses) (hPt : ChartSectionDensityFacts) (auxInput5 : ChartDerivationBasis) (quarterMin : AdmissibleExtension) (hLt2 : GroupPointsAreAutomorphisms) (hOrderAux : BaseChangeInvariance) (pr : AdjustedImpliesPairConsistency) (hRegularity6 : FrobeniusLiftChartExists2) (st : AdjustedDegreeFactorization) (slotDegree : LiftDifferenceAdjusted) : AdjustedDegreeQuotient := PureShimura2.LatticeModel.forAllLargePrimesEnv.up (
  forAllLargePrimesEnv_mp hLt2 <| forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp pr <| forAllLargePrimesEnv_mp hRegularity6 <| forAllLargePrimesEnv_mp st <| forAllLargePrimesEnv_mp slotDegree <| forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ slotDegree _ st _ hRegularity6 _ pr _ hOrderAux _ hLt2 M hMPos11 a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h hgUnit P₁ P₂ => by
  have k := exists_rat_point_near w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := hRegularity6 M hMPos11 a m O j φ x G (4 * N + 1) (liftData_id_of_local o)
    (pr M hMPos11 a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((hOrderAux _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((hOrderAux _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, b1, b2, first_index_card_le_two_pow_T⟩ :=
    st N M hMPos11 a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, hSecondVolume, ⟨-, -, h₂, a2, F₂⟩, c1, c2, hSecondSpec⟩ :=
    st N M hMPos11 a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((hOrderAux _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, hRhoOneSpec, hRhoTwoSpec⟩ := pairing5 k quarterMin auxInput5 h₁ h₂
  obtain ⟨v, s1, rfl⟩ := hRhoTwoSpec T₂ (i₂.comp w₁) w₂ hSecondVolume.1.2 (by rw [c1, ← b1]; rfl)
  obtain ⟨n', q⟩ := exists_mul_eq_p_pow (abs_weight_dot_le_one2 e.toTaggedSlotIndex) (hLt2 _ fun _ => isUnit_natCast_of_coprime2 k.2.1.2) l₁
  replace F₁ := F₁.pull w hPt auxInput5 r1
  replace F₂ := F₂.pull w hPt auxInput5 r2
  have d1 := map_gauge_product_comp ρ₁ π₁ g₁ n₁ I.e
  have d2 := map_gauge_product_comp ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, hRhoOneSpec] at d2
  obtain ⟨c, hcProp, hcCompat, hcBound⟩ := exists_unit_factor_of_map_eq k hSecondVolume.1 hSecondVolume.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (hgUnit.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (hSecondSpec.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) first_index_card_le_two_pow_T).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (hcCompat.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, hRhoOneSpec] at F₂
  have := ((hOrderAux _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (slotDegree M hMPos11 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c hcProp F₁ F₂)).1 T₂ v
  rw [hcBound, ← r2.comp_j_eq, ← h₂.comp_j_eq, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, b2, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((hOrderAux _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((liftData_id_of_local o).hom_isSaturated ((u.comp u₁).comp hSecondVolume)) hSecondVolume.1.1 this)
def AdjustedDegreePowerSeriesLift : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ForAllLevels e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ levelCongruenceSet D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → IsLiftedFrobeniusMatrix e a φ' x G → IsLiftedFrobeniusMatrix e a' φ' x' G' → IsUnit (weightOneMinor e.H e.μ G) →
    Intertwining2 φ' G G' Γ → isWeightTriangular e.H e.μ Γ → exponentialTransportMatrix e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → exponentialTransportMatrix e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem adjusted_degree_power_series_lift (w : boundedFiberWitnesses) (el : liftingProperty) (auxInput5 : ChartDerivationBasis) (sr : PowerSeriesLiftProperties) (delta5 : DerivationCompatibility2) (preserves_pairing_of_additivity : PowerSeriesDeformationUnique) (complexMatrixEmbedding : LiftAdmissibleAndUnique) (hLt2 : GroupPointsAreAutomorphisms) (hOrderAux : BaseChangeInvariance) (pr : AdjustedImpliesPairConsistency) (hRegularity6 : FrobeniusLiftChartExists2) (st : AdjustedDegreeFactorization)
    (coordForm : QuasiperiodicLiftProperties2) : AdjustedDegreePowerSeriesLift := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight delta5)) <| forAllLargePrimesEnv_mp (forAllLargePrimesEnv_of_loc (forAllLargePrimes_of_weight preserves_pairing_of_additivity)) <| forAllLargePrimesEnv_mp complexMatrixEmbedding <| forAllLargePrimesEnv_mp hLt2 <| forAllLargePrimesEnv_mp hOrderAux <| forAllLargePrimesEnv_mp pr <| forAllLargePrimesEnv_mp hRegularity6 <| forAllLargePrimesEnv_mp st <| forAllLargePrimesEnv_mp coordForm <|
  forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 _ coordForm _ st _ hRegularity6 _ pr _ hOrderAux _ hLt2 _ complexMatrixEmbedding _ preserves_pairing_of_additivity _ delta5 M hMPos11 a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨hFirst, la, f1⟩
    ⟨bLift, lb, f2⟩ h cm bounds_pull P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, fact_prime.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, baseMap, i₀, z, l, nb, u₀, e1, e2⟩ := hRegularity6 M hMPos11 a m O j φ _ _ (4 * N + 1) (liftData_id_of_local o)
    (pr M hMPos11 a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨hFirst, la, uniformization_map f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (weightMinor_map _).symm)
  have Q := ((hOrderAux _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, b1, b2, first_index_card_le_two_pow_T⟩ := st N M hMPos11 a m J φ₀ I l nb a' m' κ k T₀ baseMap z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, hChiSpec, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ fact_prime u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* LatticeModel.FormalCoordinateData 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have hConstantCoeffTau : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have hTauCompPhi : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ fact_prime o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ fact_prime.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (hChiSpec.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (hChiSpec.2.2.1 0))⟩)
  have pm : (p : LatticeModel.FormalCoordinateData 1 T) ∈ Ideal.span (insert (p : LatticeModel.FormalCoordinateData 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : LatticeModel.FormalCoordinateData 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun b1 _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (hConstantCoeffTau _).symm)]
    exact Ideal.mem_of_dvd _ (X_dvd_sub_constantCoeff _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ fact_prime V.pad V.intervalProjection2 _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have hSCompJ : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have hSOnT : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have hSCompPiX : s.comp (π.comp I.x) = τ.comp x := huSpec3 el fact_prime ⟨a.eq_one_of_pow_eq_one_of_reduction, a.torsion_bound_of_projection_inputs⟩ (etale_of_level a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : LatticeModel.FormalCoordinateData 1 T) ▸ sub_mem (s1 _) (x0 r))
    (comp_intEvalHom_eq_of_forall fun r => (congrArg s (F.nb.1.1 r)).trans (hSOnT r))
  have hConstantCoeffCompS : constantCoeff.comp s = v := huSpec3 el fact_prime V.pad V.intervalProjection2 u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (pIdeal p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun hSCompJ c)) fun r => by
      simpa [hSOnT, hConstantCoeffTau] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun b1 _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := exists_mul_eq_p_pow (abs_weight_dot_le_one2 e.toTaggedSlotIndex) (hLt2 _ fun _ => isUnit_natCast_of_coprime2 (exists_rat_point_near w e.toLoc).2.1.2) ln
  obtain ⟨coordData, hCoordSpec, -⟩ := coordForm M hMPos11 a m a' m' N κ V _ _ _ F
  have ok := (((complexMatrixEmbedding _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := preserves_pairing_of_additivity _ _ _ ok T rfl (Fin 1) _ _ (e.selectCoordinateBlock a hFirst) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 (map_ringHom2 (diagEntryForm I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (isUnit_det2 a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨isWeightTriangular_map bounds_pull τ, delta5 _ _ _ ((complexMatrixEmbedding _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok hChiSpec (uniformization_map f1 hTauCompPhi) (uniformization_map f2 hTauCompPhi) (commutesWithCalc_map2 cm hTauCompPhi)⟩
      ⟨isWeightTriangular_map hCoordSpec s, fun d _ => hSCompPiX ▸ gaugeRelation_map w auxInput5 F.fl pa s hFirst bLift d⟩)
    ((congrArg (RingHom.comp · y) hConstantCoeffCompS).trans (b2.trans (RingHom.ext fun r => (hConstantCoeffTau _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) hConstantCoeffCompS).trans (first_index_card_le_two_pow_T.trans (Matrix.ext fun r t => (hConstantCoeffTau _).symm)))
  have := ((hOrderAux _ N a m a' m' κ _ _ _ _ _).2 coordData).1 _ s
  rw [hSCompJ, hSCompPiX, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.comp_j_eq, b1, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((hOrderAux _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using p_dvd_map_of_p_dvd ϑ.symm.toRingHom (isSaturated_mvPowerSeries_map ((liftData_id_of_local o).hom_isSaturated u') _ d)) pa.1 this)
end PureShimura2.FrobeniusChartsAndTransfer
