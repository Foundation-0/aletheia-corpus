/- Reading edition
Shows that complex automorphisms fixing embedded algebraic numbers fix torsion, relates
conjugated level-four theta coordinates, and proves equivariance of homomorphisms induced
by complex matrices.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.C.ConjugateThetaFunctionsAndLifts
import P.AdditionalResults.E.ExistenceOfComplexUniformization
import P.AdditionalResults.P.ProportionalVectorsAndLinearLifts

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}

theorem map_torsion_eq_of_fixes_algebraics {σ : RingAut ℂ} (k : ∀ z, σ (e z) = e z) {Q : KernelTestBounds A e} (h : IsOfFinAddOrder Q) :
    conjugateMap A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ := exists_geometric_torsion_lift (torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl m₀.ne' q
  exact FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext k) _ _ rfl P

theorem ExplicitRepresentation.tor (h : ExplicitRepresentation A Ω j) {a} {n : ℕ} (n0 : n ≠ 0) (k : n • a ∈ standardLattice2 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem ExplicitRepresentation.level_four_conjugate_relation (h : ExplicitRepresentation A Ω j) {c : ℂ} {θ : RatCharSpace (Fin g) → AlgNumbers} (m : ArithmeticThetaValues e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : conjugateMap A (fun z _ => k z) (j a) = j a') :
    Model4.IsProportional (σ ∘ thetaLevel 4 Ω (remaining_condition Ω a)) (thetaLevel 4 Ω (remaining_condition Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, hPowLe10⟩ := exists_level_four_parametrization s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨q, hq⟩ := h.conjugate_compatible (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (scaledTranslatedThetaChar 4 Ω b i)) ≠ 0 := (addition_law_map_complex_aut (level_four_addition_law s) σ).ne
  have key : ∀ i l, q (P a') i * thetaLevel 4 Ω (P a') l = q (P a') l * thetaLevel 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (hPowLe10.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (dense_isRat a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := RationalLattice.exists_rational_preimage r
    obtain ⟨n, n1, hnSpec⟩ := RationalLattice.exists_int_matrix_multiple b
    obtain ⟨d, hd⟩ := w _ _ (map_torsion_eq_of_fixes_algebraics k (h.tor n1 (nsmul_cast_mem_lattice_iff.2 hnSpec))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, scaledTranslatedThetaChar 4 Ω (withTensor b) i = c * e (levelThetaCoord 4 ε θ b i) := fun i => by
      rw [← LevelFourTheta.rational_theta_coords_eq_complex, Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, m.ex, m.exceptionRateNNReal, mul_left_comm]
    have v' := s.shifted_eq_exp_smul 4 (withTensor b)
    generalize hx : ex _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ PiIExponential.ex_ne_zero _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hPowLe10.ne (P a'))
  replace hl : thetaLevel 4 Ω (P a') l ≠ 0 := hl
  have v' := s.shifted_eq_exp_smul 4 a
  generalize hx : ex _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ PiIExponential.ex_ne_zero _)
  have E : σ ∘ thetaLevel 4 Ω (remaining_condition Ω a) =
      (d * q (P a') l / (σ x * thetaLevel 4 Ω (P a') l)) • thetaLevel 4 Ω (remaining_condition Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination thetaLevel 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => hPowLe10.ne (remaining_condition Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem ExplicitRepresentation.torsion_eq_iff_mod_eq (h : ExplicitRepresentation A Ω j) (h' : ExplicitRepresentation B Ω' j') {c : ℂ} {θ : RatCharSpace (Fin g') → AlgNumbers} (m : ArithmeticThetaValues e Ω' c ε θ)
    {f : KernelTestBounds A e →+ KernelTestBounds B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', remaining_condition Ω' a' = N *ᵥ remaining_condition Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) : f (conjugateMap A (fun z _ => k z) Q) = conjugateMap B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, hLSpec, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := h'.sg.exists_differential_equiv_rat
  obtain ⟨Λ, l1, hPowLe10⟩ := exists_level_four_parametrization h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : ThetaFunctions.Coordinates5.CoordinateRankEmbedding p (thetaLevel 4 Ω') := ⟨QuotientAddGroup.mk'_surjective Λ, hPowLe10.diff, hPowLe10.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ => ⟨c, smul_factor_ne_zero hPowLe10 e, e⟩⟩
      (hPowLe10.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, hPowLe10.hFderivInj,
    hPowLe10.hCompact2.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have hRootIff : ∀ a, p (P' a) = 0 ↔ a ∈ standardLattice2 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : KernelTestBounds B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.jet_block_map_eq_top)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (hRootIff a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have hTorsion : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.jet_block_map_eq_top R
    rw [← map_nsmul, hn a ((hRootIff a).1 ((hκ a).symm.trans z))]
  have hSurj : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.jet_block_map_eq_top y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (conjugateMap B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hSurj)
      ⟨κ.comp (conjugateMap B fun z _ => k z), fun R z => (congrArg κ (map_torsion_eq_of_fixes_algebraics k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, hTorsion R z⟩))).trans z⟩⟩
  have sp := (exponential_kernel_is_lattice _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ hLSpec.isUnit, one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ := FixingAutomorphisms.exists_matrix_of_proportional_images hu sp em em kf (comp_embedding_eq_of_fixes fun z _ => k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.jet_block_map_eq_top (conjugateMap B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.level_four_conjugate_relation m k q.symm
    obtain ⟨y, hyMem, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 hyMem, by rw [e1, e2, smul_smul]⟩
  have z := FixingAutomorphisms.linearMap_eq_zero_of_torsion sp em.eventually_at_zero (L := N'.mulVecLin - (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply, ← hN _ x (map_torsion_eq_of_fixes_algebraics k w),
      ← kf, AddMonoidHom.comp_apply, hμ, map_torsion_eq_of_fixes_algebraics k (f.isOfFinAddOrder w), sub_self]
  obtain ⟨a, rfl⟩ := h.jet_block_map_eq_top Q
  obtain ⟨x, hx⟩ := hu.surj (conjugateMap A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := hTorsion _ this
  simp only [smul_sub, ← map_nsmul, J.nsmul_inv_smul_cancel n0] at this
  exact (sub_eq_zero.1 this).symm

end diagonalEqualizer.stepFiber

end
