/- Reading edition
Refines frame and automorphy factor constructions with explicit weight bounds p + 2q ≤ 4g²
+ g + 3, bounds congruence subgroup index, and assembles a height statement.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.PureShimura.T.ThetaBaseExistenceForSiegelSpace
import P.PureShimura.L.LevelStructureCardinalityBound
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix Complex HermitianTransfer.B PureShimura2.HasLocalProductExpansion Filter Topology Metric
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex LayeredIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR toC periodGraphInclusion den IsHolomorphicOnSiegel thetaConstantAtLevel exceptionRateNNReal diagonal_equalizer_stable NonzeroScalarProportional)
open Siegel2.CongruenceAndGaloisLifting (gatherAt matrix_congr_iff_exists_smul matrix_congr_of_dvd symplectic_val_mul_inv)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)
variable {g : ℕ}
section
variable {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π : CoordinateFamily g → Vec2 D.n ℝ} (h : termModel D b π)
include h
theorem termModel.frame_exists_with_weight_bound : ∃ (F : CoordinateFamily g → Frame2 D.L D.y₀) (p q : ℕ), 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧ (∀ i j, ∃ (φ : MatrixFamily g ℂ →ₗ[ℂ] ℂ) (s : CoordinateFamily g), ∀ τ,
    F τ i j = φ (periodLinearMap τ s)) ∧ ∀ τ ∈ siegelProof g, IsAdaptedFrame2 D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : SubFamily g) (γ : IntGL D.n), AuxiliaryBounds b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, domainActionMatrix D γ * of (F τ) = of (F (Siegel2.act2 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, hFinrank⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S hFinrank
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
  let cg : CoordinateFamily g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, projection_mul_identity⟩ : ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ a : CoordinateFamily g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, ⟨one_pos, le_rfl⟩, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      have rk : Module.finrank ℂ S ≤ (m + 1) * (m + 1) := S.finrank_le.trans_eq (by rw [Module.finrank_matrix]; simp)
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, ⟨mul_pos two_pos Module.finrank_pos, by omega⟩,
        char_pow_eq_det_pow (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, taggedConsistencyRows ℂ b ((of fun i j => l (periodLinearMap τ (B j)) i) *ᵥ x) = periodLinearMap τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.exists_coords_of_symplectic (tangent_embed_symplectic τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (taggedConsistencyRows ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have hMax2 : ∀ {A A' : Matrix (Fin D.n) (Fin (complexDimension2 D.L D.y₀)) ℂ}, (∀ x, taggedConsistencyRows ℂ b (A *ᵥ x) = taggedConsistencyRows ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.basisCombination_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (periodLinearMap τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, hMax2 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), hMax2 fun x => evaluation_eq_and_mem_of_height_bounds (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, Siegel2.CongruenceAndGaloisLifting.symplectic_val_mul_inv]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, projection_mul_identity _ (((Siegel2.gram_bounds g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (Siegel2.hcLe2 τ) = (2 : ℂ) • taggedConsistencyRows ℂ b fun i => π τ i := by
      rw [h.hcLe2 τ t, ← map_smul, ← map_smul]
      exact (basisCombination_map ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, HermitianTransfer.FrameTransport.ad_map_of_real, h.monoElt, smul_mulVec, map_smul, k, ← tangent_embed_eigen t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (tangent_embed_injective τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => taggedConsistencyRows ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, tangent_embed_equivariant β t]
    rfl
variable {t : Vec2 D.n ℝ → CoordinateFamily g} (ht : ∀ τ ∈ siegelProof g, t (π τ) = τ)
include ht
theorem termModel.automorphy_factor_with_weight_bound (fr : LocalStructureStatement) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) : (∀ y, D.LocalModelGrowth y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ HasLocalProductExpansion.hFinMod D, ∃ p q : ℕ, 0 < p ∧ (0 < q ∧ p + 2 * q ≤ 4 * (g * g) + g + 3) ∧
      ∀ τ ∈ siegelProof g, H (π τ) ≠ 0 ∧
      ∀ (β : SubFamily g) (γ : IntGL D.n), AuxiliaryBounds b β.1 γ.1 →
        H (π (Siegel2.act2 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.idx5 (domainActionMatrix D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.frame_exists_with_weight_bound
  obtain ⟨B, T, d, _, -, hFr, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ siegelProof g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ siegelProof g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have hDiff : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact tangent_embed_coord_mem (R := biquadratic_eval_difference_bounds _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have hDiffAt : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((hFr _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (hDiff _)
    have d2 := hDiffAt.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact adjustedPlaceLogSum fun _ _ => mul_mem (const_mem_holomorphic_growth _) (prod_mem_subring fun _ _ => adjustedPlaceLogSum fun _ _ => mul_mem (const_mem_holomorphic_growth _) (tangent_embed_coord_mem const_mem_holomorphic_growth (h.partitionEntropy ht fr coordForm) _ _))
  · obtain ⟨u, u1, hUSpec⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, hWidthBound, hTwoDistLe⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms Siegel2.gram_bounds β m), ← hUSpec, ← mul_pow, ← mul_pow, hTwoDistLe, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (domainActionMatrix D γ * parameterFiber D B (π τ) :) = (E * (domainActionMatrix D γ * parameterFiber D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [hWidthBound]; exact (Matrix.mul_assoc _ _ _).symm : _ = domainActionMatrix D γ * parameterFiber D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))
end
theorem stepIndex {L : ℕ} (hLPos10 : 0 < L) {H : Subgroup (SubFamily g)} (h : ∀ δ : SubFamily g, Siegel2.CongruentMod L δ.1 1 → δ ∈ H) : H.index ≤ (L ^ (g + g)) ^ (g + g) := by
  have : NeZero L := ⟨hLPos10.ne'⟩
  refine (Nat.card_le_card_of_injective (β := SymplecticIndex g → SymplecticIndex g → ZMod L) (fun q : SubFamily g ⧸ H => gatherAt L q.out.1) fun a b e => ?_).trans_eq (by simp)
  refine (QuotientGroup.out_eq' a).symm.trans ((QuotientGroup.eq.2 (h _ (matrix_congr_iff_exists_smul.2 ?_))).trans (QuotientGroup.out_eq' b))
  rw [Submonoid.coe_mul, map_mul, ← show gatherAt L a.out.1 = gatherAt L b.out.1 from e, ← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]
  rfl
open PureShimuraBounds2 PureShimuraBounds2.Setup6 in
theorem siegel_height_statement_assembly (a2 : Siegel2.SecondAuxIndex) (lc : Siegel2.LocalLogApproximationAndSeparation) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) (fr : LocalStructureStatement) (lv : PureShimura2.F.CanonicalHeights2) : ShimuraComponentBounds.H.ThetaProductRepresentation := by
  intro g D ρ π s N 𝒯 R hParams hBound2 hRLarge hAux hNLeR _
  classical
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  have l1 := Siegel2.complex_structure_properties
  have hBase := Siegel2.gram_bounds
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 hParams
  have hCubeLe : R * (R * R) ≤ A 1 R := (pow_three R).ge.trans (scale2 hRLarge (j := 0) le_rfl (constantLift hRLarge (by decide)))
  have r2 : g + g ≤ AlgebraicHeight.scale2 R := by nlinarith [AlgebraicHeight.square_le_bound R]
  have hRGe : 65536 ≤ R := hRLarge
  have hNSqLe : N ^ 2 ≤ R * R := (pow_two N).trans_le (Nat.mul_le_mul hNLeR hNLeR)
  obtain ⟨hDelta26, hWeightSpec⟩ := SubdataAndModularForms.T.level_structure_assembly g N 𝒯 hParams
  obtain ⟨e, e0, hELe, hDelta26⟩ : ∃ e, 0 < e ∧ e ≤ A 2 R ∧ ∀ (δ : SubFamily g) (z : ℂ), ∀ τ ∈ siegelProof g, δ ∈ diagonal_equalizer_stable g N →
      thetaConstantAtLevel N (Siegel2.act2 δ.1 τ) = z • thetaConstantAtLevel N τ → z ^ (2 * e) = (den δ.1 τ).det ^ e :=
    ⟨_, mul_pos (mul_pos (by decide) (pow_pos hParams.1 2)) (Nat.factorial_pos _), segmentProfile hRLarge ((Nat.mul_le_mul (by omega) hNSqLe).trans hCubeLe)
      ((AlgebraicHeight.factorial_le_tensorPow _).trans ((AlgebraicHeight.tensor_pow_monotone (le_trans (by simp) (AlgebraicHeight.twice_pow_le (a := N) (b := g + g) (by have := AlgebraicHeight.scale_le_level_bound R; omega)
        (by omega)))).trans (AlgebraicHeight.iterate_le_A_one_of_large (k := 3) hRLarge))), hDelta26⟩
  have hBoundChain := (stepIndex (mul_pos two_pos (pow_pos hParams.1 2)) hWeightSpec).trans (scale2 hRLarge (scale2 hRLarge ((Nat.mul_le_mul (by omega) hNSqLe).trans hCubeLe)
    (r2.trans (AlgebraicHeight.iterate_le_A_one_of_large (k := 1) hRLarge))) (up (r2.trans (AlgebraicHeight.iterate_le_A_one_of_large (k := 1) hRLarge))))
  replace lc := lc g N 𝒯 hParams
  obtain ⟨levelWitness, -, _, c', _, -, -, -, -, -, B⟩ := hParams
  obtain ⟨t, ht⟩ : ∃ t : Vec2 D.n ℝ → CoordinateFamily g, ∀ τ ∈ siegelProof g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : Vec2 D.n ℝ → Prop}, (∀ τ ∈ siegelProof g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, ⟨q0, projection_mul_identity⟩, h2⟩ := h.automorphy_factor_with_weight_bound ht fr coordForm
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : SubFamily g →* IntGL D.n, (∀ β, IsAut2 D.L D.y₀ (Φ β)) ∧ ∀ β, AuxiliaryBounds b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_aut_of_symplectic hBase
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (diagonal_equalizer_stable g N).map Φ ≤ D.level2 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, sameValueAt_iff_reduce_eq2.2 (((f2 β).reduce2 N).model_hom_ext_of_projection (w' := gatherAt N β⁻¹.1) (h.basisCombination_injective_zmod levelWitness)
      (by rw [← map_mul, symplectic_val_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.hLiftCongr β u with a | a <;> rw [matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => thetaConstantAtLevel N (t y) i) ∈ HasLocalProductExpansion.hFinMod D := fun i => h.hFinMod ht fr coordForm (f := fun τ => thetaConstantAtLevel N τ i) (B.holomorphic i)
    (Siegel4.ThetaZerosAsModularZeros.polyBounded_norm_theta hSum8 hMem8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ siegelProof g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  have hLeRange : ∀ M, D.level2 M ≤ Φ.range := fun M γ u =>
    let ⟨β, a⟩ := h.exists_symplectic_of_aut hBase l1 (isAut_unipotent_real lv u); ⟨β, Units.ext ((f2 β).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) a)⟩
  have nz := (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (diagonal_equalizer_stable g N))).index_ne_zero
  have hIndexLe := (Subgroup.index_antitone (Subgroup.le_comap_map Φ (diagonal_equalizer_stable g N))).trans hBoundChain
  rw [Subgroup.index_comap] at nz hIndexLe
  refine ⟨(diagonal_equalizer_stable g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ⟨le.trans (Subgroup.closure_mono fun _ a =>
      ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 hBound2).trans (a.2 i j)⟩),
      Nat.pos_of_ne_zero fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (hLeRange 3) z),
      (Subgroup.relIndex_le_of_le_right (hLeRange 3) nz).trans hIndexLe⟩,
    le_trans (by rw [hr]; exact le_of_eq (by ring)) (segmentProfile hRLarge hELe (up (projection_mul_identity.trans (le_trans (by nlinarith [Nat.mul_le_mul hAux hAux]) hCubeLe)))), ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, levelWitness, hBound2, ⟨le, ⟨fun z => nz (Subgroup.relIndex_eq_zero_of_le_right (hLeRange N) z)⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_mem_subring fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    have w := hDelta26 β z τ m u a
    beta_reduce
    rw [← h.act2 hBase (f2 β) m, ht τ m, ht _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms hBase β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := hMax2 (n0 τ m)
    have a' : ∀ i, thetaConstantAtLevel N τ' i * (H (π τ') ^ (p * e) * thetaConstantAtLevel N τ' c ^ r) = thetaConstantAtLevel N τ i * (z * (H (π τ) ^ (p * e) * thetaConstantAtLevel N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, intCast_mulVec_eq, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have hProdNe := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (proportional_of_mul_eq_mul hProdNe (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 hProdNe))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.act2 hBase (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := hMax2 (n0 _ o.2)
    exact im y a (curve_deriv_zero_of_theta_proportional B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiable_comp_curve a (h.partitionEntropy ht fr coordForm i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (denominator_mul_inv_height_pow_le (f := fun r => thetaConstantAtLevel N (t (y r))) (fun x => H (y x) ^ (p * e) * thetaConstantAtLevel N (t (y x)) c ^ r) (fun i => differentiable_comp_curve a (nm i).1)
        (((differentiable_comp_curve a h1.1).pow _).mul ((differentiable_comp_curve a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [intCast_mulVec_eq] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.ratIndicator τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → LayeredIndex g N => H y ^ (p * e) * ∏ l, thetaConstantAtLevel N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * Siegel2.ratIndicator N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, Siegel2.ratIndicator]
    obtain ⟨l, hl⟩ := (taggedConsistencyRows ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
    have pc : ContinuousOn π (siegelProof g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (hcLe2 x)
        rw [h.hcLe2 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, hKSpec, hKCondition, hKProperty⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (hKSpec v), hKCondition.image_of_continuousOn (pc.mono hKSpec), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := hKProperty S u x v (mem_roots_map_of_eval_eq_zero r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := hMax2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → LayeredIndex g N => H (π x) ^ (p * e) * ∏ l, thetaConstantAtLevel N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (thetaConstantAtLevel N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (Siegel2.ratIndicator N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖thetaConstantAtLevel N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.act2 hBase (f2 β) (hKSpec v')⟩
end PureShimura2.LinearGroup.ResidueSubspaceFamily
