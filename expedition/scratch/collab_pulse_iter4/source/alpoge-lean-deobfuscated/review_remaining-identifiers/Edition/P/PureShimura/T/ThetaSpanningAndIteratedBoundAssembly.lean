/- Reading edition
Shows that suitable models span all theta sections when the level is a positive multiple
of three, then combines ground relations, transition bounds and other inputs into iterated
final bounds.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.A.ApproximationAndValuationCompactness
import P.PureShimura.G.GoodPrimeEventualityAndCongruenceDegrees

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup Matrix
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (IsBoundedIsogeny Eqv DiagonalTorsion queryKey ratMatrixToComplex)
variable {Fs : ℕ → ℕ} {depth4 : Scheme2}

theorem spans_theta_sections_of_level {D : Datum2} {𝔱 : RationalSubspace D.n} {C : D.ThetaFamilyData} {M : ℕ} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} (hOne7 : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.MonomialRadical ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ AlgNumbers), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] T.R) := by
    intro i
    refine exists_pow_mem_ideal_plus_monomials _ m.χ (fun w hw hwProp => ?_) i
    by_contra hw0
    obtain ⟨c, hc, hcSpec⟩ := exists_monomial_nonvanishing_support hOne7 hM h3 hIs w hw0 fun P hP => hw P hP
    have := hwProp c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hcSpec i hi)) this
  choose N b hb using hns
  have hAevalMem : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), hAevalMem i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem iterated_bound_of_transitions (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound Fs) (exists_bounded_algebraic_lift : PureShimuraBounds2.M.ModelTransitionBounds Fs) : PureShimuraBounds2.M.LimitStructureStatement (PureShimuraBounds2.hxPolar Fs) depth4 := fun _ _ _ _ _ T _ m baseLevel3 project2 z =>
  PureShimuraBounds2.M.large_primes_mono ((exists_bounded_algebraic_lift T m baseLevel3 z.hasBoundedModelData.1).2.2 (spans_theta_sections_of_level project2.1 z.to_combined_input.1 z.to_combined_input.2.1 z.is)) (inducedMap.hMax2 1)

theorem final_bound_of_components (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound Fs) (hOrderAux : RetractionForLocalCharts) (hMainInput2 : ProjectedTransportBound) (ta : torus_fixed_point_tangent_eigenvalues) (sp : PureShimuraBounds2.M.ReductionDenominatorBound Fs) (it : PureShimuraBounds2.M.VanishingSetReductionBound Fs) (de : PureShimuraBounds2.M.CentralizerOrbitVanishing Fs depth4)
    (hEqOn : PureShimuraBounds2.M.DomainModelTransitionAndLift Fs depth4) (exists_bounded_algebraic_lift : PureShimuraBounds2.M.ModelTransitionBounds Fs) (nb : PureShimuraBounds2.M.RepSubgroupConjAndIndex Fs) : PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios (PureShimuraBounds2.hxPolar Fs) depth4 := by
  classical
  intro D 𝔱 ρ C M T o m baseLevel3 project2 z
  have ch := inducedMap.selectCoordinateBlock z.sd.1
  obtain ⟨M0, hM0Spec, is, -⟩ := z.to_combined_input
  have on := project2.1
  have m0 := z.hasBoundedModelData.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m baseLevel3 z.hasBoundedModelData
  have d2 := inducedMap.mul (Fs baseLevel3) (a := 2) (c := Fs baseLevel3)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs baseLevel3)) z.inner_frame_apply_eq_matrix_sum.up 𝔱 ρ project2.up
  have hXs := xs.embed2
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 hM0Spec is x x1
  have al : ∀ f, T.ev x f ∈ AlgNumbers := fun f => mem_algebraicClosure_iff.2 (((m.isIntegral_over_A_top f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgNumbers fun a => m.aLeM (S := AlgNumbers.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ AlgNumbers by rw [AlgHom.commutes]; exact c.2) hXs a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, PureShimuraBounds2.ReducedFourVertexData (Fs (Fs (Fs baseLevel3))) (o.mat g) ∧ Commute (o.mat g) (queryKey ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have hSectionsProp : ∀ y ∈ S, PureShimuraBounds2.M.HasBoundedAlgCoords m (Fs (Fs (Fs (Fs (Fs baseLevel3))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((exists_bounded_algebraic_lift T m (Fs (Fs (Fs (Fs baseLevel3)))) m0.up).1 m g m0.up ((hEqOn (Fs (Fs (Fs baseLevel3))) T D D o 1 M m z.inner_frame_apply_eq_matrix_sum.up).1 D 1 M m g _ z.inner_frame_apply_eq_matrix_sum.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs baseLevel3))))) m0.up (d + 2) (by omega) S hSectionsProp fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs baseLevel3))))) (by omega)
  have e1 : ∀ g, PureShimuraBounds2.ReducedFourVertexData (Fs (Fs (Fs baseLevel3))) (o.mat g) → IsBoundedIsogeny D D (Fs (Fs (Fs (Fs baseLevel3)))).factorial (o.mat g) := fun g a =>
    PureShimuraBounds2.M.projHeight_factorial inducedMap (PureShimuraBounds2.M.isBoundedDatum_mono2 z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs baseLevel3)))).factorial_pos
  have el := inducedMap.branchSelector (Fs (Fs (Fs (Fs baseLevel3)))) (a := (Fs (Fs (Fs (Fs baseLevel3)))))
  generalize (Fs (Fs (Fs (Fs baseLevel3)))).factorial = e at e0 e1 el
  have e2 : IsBoundedIsogeny D D e (o.mat 1) := by
    have := degree_structure_mul (congruence_mem_degree_one (one_mem (D.level2 M))) e0
    rwa [one_mul, show queryKey (1 : IntGL D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have hPowSections := inducedMap.pow (Fs (Fs (Fs (Fs (Fs baseLevel3))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨hSpLeft, co⟩ := sp p hp (by omega) V h
  have cp := (exists_bounded_algebraic_lift T m baseLevel3 m0).2.2 (spans_theta_sections_of_level on M0 hM0Spec is) p hp (by omega) V h
  have hIt := it' p hp (by omega) V h
  have hPointwise := fun y a => (hSectionsProp y a).point2 p hp (by omega) V h
  have pt := xs.point2 p hp (by omega) V h
  have nb := nb D 𝔱 ρ M baseLevel3 z.sd project2 z.affineLineGrading p hp (by omega) V h
  have G : TaggedIndex m V p := ⟨hp, _, π, s, K1, hSpLeft⟩
  have hNb := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.level2 g)
    fun γ a => (o.inj.2 _).2 ⟨1, congruence_mem_degree_one a⟩
  refine ⟨G, cp, pt, hNb, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, IsBoundedIsogeny D D e (o.mat g) → Commute (o.mat g) (queryKey ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif overflow_le_bucket_capacity using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => hMainInput2 T m m V p κ κ r r G G R R o.can.1 cp _ (hNb _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := exists_valuation_eq_one pt
      have q := ev_smul_coord2 (t j) (δ j • x) i
      rw [exists_singleton_norm_lower_bound, ← inv_inv (δ j), ← ev_rho] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (valuation_eq_one_iff6.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (routing_lower_bound j)) ⟨pt, (exists_singleton_norm_lower_bound j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : StructuralData p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨exists_singleton_norm_lower_bound j, fun i => overflow_le_bucket_capacity i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨locUnif j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, hFSpec, hFBound⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, hOrderAux T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S hFSpec (hFBound 1) hIt fun y a =>
    ⟨hPointwise y a, fun i => hK _ ((hSectionsProp y a).hFirstCoord2 (by omega) i) ((hPointwise y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, hgMem, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g hgMem) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.stabilizer_proj_eq_of_cond_indep, (T.stabilizer_proj_eq_of_cond_indep _ _ _).trans (exists_singleton_norm_lower_bound j)]
end PureShimura2.ModPFrobenius.P
