/- Reading edition
Shows chart expansions persist after scaling by a unit of valuation one, and combines
inertia, level and Frobenius inputs to prove the diagonal torsion assembly via inverse
matrices.
-/

import P.PureShimura.G.GaloisFixedPointsAndLocalCharts
import P.PureShimura.W.WeightedQuotientsUnderReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}

theorem exists_chart_of_unit_scale {I τ} (c : IsGoodPoint4 m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', IsGoodPoint4 m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := exists_graded_scaling (hbStep (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : productCoeff T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [eq_sum_homogeneous_parts f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (coeff_torusCoaction_homogeneous f j), map_mul, map_pow, constantCoeff_substJet, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (coeff_torusCoaction_homogeneous f j t x).symm
  refine ⟨θ, integral_point_smul_unit c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.hOneLeZ2 _), substJet_eq_const_add_var _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.hOneLeZ2 _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from ModPFrobenius.P.homogeneous_term_degree d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem diagonal_torsion_from_inverse (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) : DiagonalTorsionFromInverse := by
  intro _ hInitialData hBoundedLift _ _ inj hInjAux tor hecke_bound_of_good_reduction hModelExists hReduction hReductionAux hProgression t1 rec hSmoothBranch hDerivationKernel hResidual hFamilyAux15 S al D c 𝔱 hParameterBound m₀ m0'
  obtain ⟨T, o, m, is⟩ := expTower hInitialData (S.C D)
  obtain ⟨modelWitness, hModelSpec⟩ := hModelExists D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := modelWitness c (hProgression D c 𝔱 hParameterBound).1
  obtain ⟨E, P, hPointSpec⟩ := consequence_of_common_and_shared hIdempotentExists e2 eq_zero_of_posDef_conj D
  obtain ⟨f1, f2⟩ := bounded_coords_of_special_point hReduction hReductionAux is r (hProgression D _ 𝔱 hParameterBound).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ hParameterBound
  refine ⟨(hResidual S al D _ 𝔱 hParameterBound).1, splitData_mono_imp (splitData_and (splitData_and (hDerivationKernel S al D _ 𝔱 hParameterBound m₀ m0') (hSmoothBranch S al D _ 𝔱 3 T o m hParameterBound three_pos dvd_rfl is))
    (valData_to_split (valData_coprime three_pos))) fun l _ lp ⟨⟨d1, d2⟩, hLocalCondition⟩ => splitData_mono_imp (splitData_and (splitData_and (splitData_and (splitData_and d1 (tor D _ 𝔱 (3 * m₀) hParameterBound
      (by positivity))) (splitData_and (hResidual S al D _ 𝔱 hParameterBound).2 (hFamilyAux15 S al D _ 𝔱 3 T o m hParameterBound three_pos dvd_rfl is rfl)))
      (splitData_and (splitData_and R.1.2 R.2) (splitData_and f2 (hecke_bound_of_good_reduction D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l hParameterBound R lp (lp.coprime_iff_not_dvd.1 hLocalCondition.symm) d2))))
      (valData_to_split (valData_and (valData_and (valData_and hModelSpec hPointSpec) (valData_coprime three_pos)) (valData_and f1 (valData_of_large_primes ((hBoundedLift T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨hDown, tr⟩, hDegree, fr⟩, ⟨rc, hWeight⟩, f2, hMinBound⟩, ⟨⟨⟨G, hImage, -, hIndexBound, -⟩, i⟩, hPowerBound⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 hParameterBound).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : IsPrimrecBoundedIndex v (o.pr x) 𝔱 (o.mat δ) := of_dvd6 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have hOneLeZ2 := (valuation_eq_one_at_basepoint G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at hOneLeZ2
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.hOneLeZ2 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := exists_chart_of_unit_scale c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [hOneLeZ2])
  obtain ⟨s, Φ, B, h⟩ := hMinBound δ _ I τ ty' (pr_smul2 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := hInjAux T m v.V p G _ I τ c
  obtain ⟨j, f, hMapCondition, fd, hMapAux, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (hIndexBound rfl).2 j f hMapCondition fd
  have hExponentOne : ∀ {σ}, v.IsInertiaOnAlgebraic σ → BoundedGraphInput v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (hExponentOne F)).imp_right And.left,
    hDown.1, hDegree, ⟨fun σ y' u F n M j a => ?_, k, H, H1, pr_smul2 _ x ▸ (H2 _ c.1).2 hMapAux, fun y un => ?_⟩, fun σ u π F => hWeight σ u π (hExponentOne F)⟩,
    hDown.2, (hIndexBound rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := exists_congr_relating_targets n₀ n
    have M0 := Nat.mul_pos three_pos (pos_of_coprime_prime hp a)
    obtain ⟨g, g1, g2⟩ := exists_gamma_lift_of_congruence is b
    refine ⟨β, b, ?_, (agree_iff_eqv_and_adapted P i hp M0 (action_entry_compatible n)).1 (agree_trans P i (agree_intMatrix_mul_left P i β.1 ((rc _ j (hPowerBound.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (intMatrixToRat_mul β.1 _ ▸ agree_of_congr_mul_pow P i (sameValueAt_symm (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← pr_smul2 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← pr_smul2 s, B.pb.2, ← pr_smul_eq_arithmeticAction g2]
    exact subFamily_refl_of_chart ((hImage _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (hImage z).1 ⟨_, un.choose_spec.1⟩
    rw [← pr_smul2 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (pr_smul2 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.mem_invariants_of_mem_A hMapCondition g b, T.ev_smul_action]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (mem_gamma_iff_congruence is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end PureShimura2.Lattice3.Q
