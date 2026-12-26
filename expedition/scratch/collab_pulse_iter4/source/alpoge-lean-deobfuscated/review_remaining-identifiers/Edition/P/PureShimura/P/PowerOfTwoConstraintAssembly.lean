/- Reading edition
Combines bounded fiber witnesses with permutation expansion and two further hypotheses to
conclude that the power of two constraints hold.
-/

import P.PureShimura.P.PowerSeriesAdicLiftIdeal
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodPrimeWeightPropagation
import P.PureShimura.P.PowerOfTwoConstraintsUniform
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
open Matrix LatticeModel LatticeModel.TriBits
open PureShimura2.IsPrimrecBoundedIndex (FlatConnectionData withinBounds_zero transport_map connection_trans frobenius_congr_mod_p span_le_comap isChartPlace_span_p flat_connection_self EtaleIdentityChart eq_zero_of_mem_all_pow)
open Transfer4 (WeightedLieData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : SquareMatrix n A}
  {Z Z' : Vec2 n A}
open MvPowerSeries
theorem power_of_two_constraints_hold (hFiberWitness : boundedFiberWitnesses) (hOrderAux : PowerSeriesLiftProperties) (orbitInput2 : FrobeniusDeformationUnique) (norm_exp_div_two_mul : GradedFamilyLiftExists) : PowerOfTwoConstraintsHold := fun s => by
  obtain ⟨c1, c0, K⟩ := core_structure_of_uniqueness s.hH.1
  obtain ⟨c2, -, orbitInput2⟩ := orbitInput2 _ _ s.H s.hH.1
  obtain ⟨finiteness_branch_of_auxiliary_results, -, norm_exp_div_two_mul⟩ := norm_exp_div_two_mul s
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok scaleChain ⟨hm, -, -, p1, p2, hTwoPowLeAck⟩ g1 g2 fl fb hStabProjEq fj hFactorEq6 hPolyInput hIterDominates hLevelBound
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have orbitInput2 := orbitInput2 ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, hCubeInputSize, -, hSigmaBound, ⟨-, sσ⟩, -⟩ := hFiberWitness.2 p e
  obtain ⟨primes, hStructure, hPrimeProp, sat⟩ := r.of_boundedStrip
  obtain ⟨-, l1, hPermExp, -⟩ := hOrderAux p 1 _ _ hp hCubeInputSize hSigmaBound
  obtain ⟨⟨Φ, hInnerLow, -⟩, hK0Bound, PB, -, un, -, hRelDegBound, -⟩ := hOrderAux p m _ _ hp hPermExp (l1 _ r.scale2.1)
  obtain ⟨⟨Ψ, hInnerLowQ, -⟩, hK0BoundQ, PQ, -, -, -, hCutBox, -⟩ := hOrderAux p m _ _ hp primes hStructure
  obtain ⟨θ, hThetaMap, hThetaCoords, hThetaCompat⟩ := exists_adic_lift I.ok.1 hPermExp hRelDegBound f
  obtain ⟨F', hFMap, hFCoords, hFCompat⟩ := exists_adic_lift I'.ok.1 primes hCutBox F
  obtain ⟨β, hβ⟩ : ∃ β : FormalCoordinateData m _ →+* FormalCoordinateData m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ hCutBox (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (X_mem_adicIdeal i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, hInnerLowQ.2.2.2], fun i => by simp [hβ, hInnerLowQ.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, hInnerLow.2.2.2, r.scale2.2.1], fun i => by simp [hβ, hInnerLow.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : SquareMatrix e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have guardedPhi : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.guardedPhi i).2, (I'.guardedPhi i).2, hm.2]
  have hFactorEq6 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun hFactorEq6
  have hCommSquare : F'.comp π = β.comp θ := EtaleIdentityChart.ext I.ok.1.intervalProjection2 p_mem_adicIdeal (fun u => by
    simpa [hβ, hFactorEq6] using sub_mem (hFMap (π u)) (map_mem_of_mem_adicIdeal β p_mem_adicIdeal (fun i => by simpa [hβ] using X_mem_adicIdeal i) (hThetaMap u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hThetaCompat, guardedPhi, hFCompat, ← guardedPhi, hFactorEq6, hβ, map_add, map_C, map_X]
  have hThetaComp : θ.comp U.j = C.comp C := (uniqueLift p_mem_adicIdeal (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (hSigmaBound b))
    (x := (C.comp f).comp U.j) fun c => hThetaMap _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, hGSpec, -⟩ := K.exists_unique_uniformization I.ok.1 PB (hK0Bound _ hInnerLow) θ
  obtain ⟨up, T, t1, t2⟩ := K.upper_and_transfer_of_level I.ok.1 PB I.ok.2.2 hGSpec (Nat.lt_succ_self _) hCubeInputSize (j := θ.comp U.j) (by
    rw [hThetaComp]; exact RingHom.ext fun c => (hInnerLow.2.2.2 _).trans (congrArg C (r.scale2.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.exists_unique_uniformization I'.ok.1 PQ (hK0BoundQ _ hInnerLowQ) F'
  obtain ⟨G₂, f2, -⟩ := K.exists_unique_uniformization ok PQ (hK0BoundQ _ hInnerLowQ) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [Intertwining2] using K.uniformization_comparison I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [isGaugeCompatible, derivation_map_one, zero_add, one_mul, mul_one]; simp only [guardedPhi, hTwoPowLeAck]; rfl) (K.uniformization_of_frobenius_lift I.ok.1 V.pad p1) (by simp [Intertwining2, p2]) f1
      (hCommSquare ▸ uniformization_map_comp hGSpec β eβ)
  have finiteness_branch_of_auxiliary_results : Intertwining2 Ψ (T.map β) G₂ (g.map F') := by
    have c := K.uniformization_comparison I'.ok.1 PQ ok (fun i => fl _) fb hStabProjEq f1 f2
    obtain ⟨_, q⟩ := (upper_map up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun hCommSquare _, Intertwining2, Matrix.map_mul, mul_assoc, ← show _ = _ from commutesWithCalc_map t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact eq_of_mul_eq_of_regular (PQ.1.pow _) q c
  subst hFCoords
  have hFAux := map_ringHom2 (mem_group_of_lieGroup g1) F'
  obtain ⟨f', k, ⟨hAdjointPairs, -, G₃, hMulFactLe, hWidthFactor⟩, t⟩ := norm_exp_div_two_mul p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok scaleChain hPolyInput hIterDominates hLevelBound
    (map_ringHom2 hFAux constantCoeff).1 (gateInput_map2 t1 _) (uniformization_map_comp f2 _ (lift_comp_constantCoeff hOrderAux hp hInnerLowQ).symm) (mm T ▸ commutesWithCalc_map finiteness_branch_of_auxiliary_results _ (lift_comp_constantCoeff hOrderAux hp hInnerLowQ).symm)
  obtain ⟨⟨z, κ⟩, ⟨hScaledNOneLe, hANOneLeCap, ⟨hGrowthG, hConstraint, hPowerLower⟩, Y, t', hSecondForm⟩, -⟩ := orbitInput2 _ m _ Φ f' G₃ T k hInnerLow ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (hPrimeProp.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ span_le_comap r.ι h))))) hMulFactLe t1 hAdjointPairs hWidthFactor
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (orbitInput2 _ m _ Ψ _ _ _ _ hInnerLowQ inferInstance (uniformization_map_comp hMulFactLe r.ι r.scale2.2.1) (gateInput_map2 t1 β)
    (map_ringHom2 hAdjointPairs r.ι) ((mm T).symm ▸ commutesWithCalc_map hWidthFactor r.ι r.scale2.2.1)).unique ⟨nonsing_inv hFAux, inv10 (isWeightTriangular_map g2 _) (bounded_det2 hFAux), ⟨_, f2, commutesWithCalc_symm_inv finiteness_branch_of_auxiliary_results (bounded_det2 hFAux)⟩, _, t, by
      rw [inv_map (bounded_det2 hFAux)]; exact nonsing_inv_mul_cancel_left _ _ (bounded_det2 (map_ringHom2 hFAux _))⟩ ⟨map_ringHom2 hScaledNOneLe β, isWeightTriangular_map hANOneLeCap β,
      ⟨_, uniformization_map_comp hConstraint β eβ, commutesWithCalc_map hPowerLower β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ transport_map r.ι (span_le_comap _) t', by rw [mm, ← Matrix.map_mul, hSecondForm]⟩
  obtain ⟨hFstEq, hSndEq⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, hThetaComp]; exact RingHom.ext fun c => by simp,
    hThetaCoords ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.guardedPhi i).2, RingHom.comp_apply, hThetaCompat, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, hCommSquare, ?_⟩
  · rw [← map_natCast C p, AuxiliaryHypothesis.C_dvd_iff_coeff] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun hFstEq u).symm⟩
  · exact ⟨_, congrFun (congrFun ((inv_map (bounded_det2 hScaledNOneLe) β).trans ((congrArg _ hSndEq.symm).trans (nonsing_inv_nonsing_inv _ (bounded_det2 hFAux)))) i) j⟩
end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
