/- Reading edition
Shows holomorphic functions stay differentiable along curves with differentiable
coordinates, and lifts a holomorphic disc in a domain through an affine rational embedding
of a subdomain preserving differentiability.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.P.PeriodDomainChartSpecifications
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.Reduction25
open Matrix Complex Filter Topology PureShimura2.L
variable {D D₁ : Datum2} {c z : Vec2 D.n ℝ} {w : ℂ → Vec2 D.n ℝ}

theorem differentiableAt_comp_of_holomorphic2 {F} (h : D.IsHolomorphicAtIdentity F) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.X) (d : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0) :
    DifferentiableAt ℂ (fun t => F (w t)) 0 :=
  let ⟨_, p, q⟩ := h
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  (((p _ ⟨_, m 0 o, rfl⟩).comp 0 (d.differentiableWithinAt (s := Metric.ball 0 1)) fun t u => Set.mem_image_of_mem _ (m t u)).congr
    (fun t u => q _ (m t u))
    (q _ (m 0 o))).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
theorem differentiableAt_coord_basepoint (a : D.LocalModelGrowth w) : DifferentiableAt ℂ (fun t => D.co D.y₀ (w t)) 0 :=
  (differentiableOn_pi.2 a.1).differentiableAt (Metric.ball_mem_nhds 0 one_pos)
variable (ch : N.BoundedFrobeniusPrime)
include ch
theorem differentiableAt_coord (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (a : D.LocalModelGrowth w) : DifferentiableAt ℂ (fun t => D.co (w 0) (w t)) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h := a.2.1 0 (Metric.mem_ball_self one_pos)
  have k := ((ch D).1 _ m0).2
  have u : ∀ x ∈ D.X, N.isAutomorphismMatrix D (D.e2 (D.co D.y₀ x)) := fun x b => (idealUnit D).1 _ (((idealUnit D).2.2 _ m0).2.1 _ (k x b).1)
  obtain ⟨Φ, hPhiCond, -, ev⟩ := hbMem D _ h _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := harm.inv2 (u _ h).2 i
  generalize (D.e2 (D.co D.y₀ (w 0)))⁻¹ = B at i i'
  have d : DifferentiableAt ℂ (fun t i j => (D.e2 (D.co D.y₀ (w t)) * B) i j) 0 := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => by
    have := differentiableAt_pi.1 (differentiableAt_coord_basepoint a)
    simp only [Datum2.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine (DifferentiableAt.comp 0 (Eq.mpr (congrArg (DifferentiableAt ℂ Φ) i) hPhiCond.differentiableAt) d).congr_of_eventuallyEq ?_
  filter_upwards [d.continuousAt.tendsto.eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i) (ev _ self_mem_nhdsWithin)),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with t e b
  have g : N.isAutomorphismMatrix D (D.e2 (D.co D.y₀ (w t)) * B) := ⟨det_mul _ B ▸ (u _ (a.2.1 t b)).1.mul (isUnit_det_of_left_inverse i), harm.mul (u _ (a.2.1 t b)).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e g
  rw [(((idealUnit D).2.2 _ h).2.2.2 _ y g e1).1 (w t) (((((idealUnit D).2.2 _ m0).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ (a.2.1 t b)).2.1))]
  exact e2
theorem co_affine_map {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} (l : Top.HasCompatibleGaloisLift D₁ D α z) {x y : Vec2 D₁.n ℝ} (hx : x ∈ D₁.X) (hy : y ∈ D₁.X) :
    D.co (realMatrix α *ᵥ x + z) (realMatrix α *ᵥ y + z) = (realMatrix α).map ofReal *ᵥ D₁.co x y := by
  have r : ∀ y, ad D.L ℝ (realMatrix α *ᵥ y) * realMatrix α = realMatrix α * ad D₁.L ℝ y := fun y => by
    have : ∀ i, ad D.L ℝ (realMatrix α *ᵥ Pi.single i 1) * realMatrix α = realMatrix α * ad D₁.L ℝ (Pi.single i 1) := fun i => by
      rw [show Pi.single i (1 : ℝ) = countable_algebraicClosure_rat (Pi.single i 1) from funext fun j => by simp [countable_algebraicClosure_rat, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)],
        realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, l.lie]
    rw [pi_eq_sum_univ' y]
    simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, this]
  have a : ∀ y, D.complexAdjoint (realMatrix α *ᵥ y + z) * (realMatrix α).map ofReal = (realMatrix α).map ofReal * D₁.complexAdjoint y := fun y => by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ad_complexify, ad_complexify]
    refine (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) ?_).trans (Matrix.map_mul (f := ofRealHom)))
    rw [ad_add, Matrix.add_mul, r, l.lieCenter.1, add_zero]
  have b : D.complexAdjoint (realMatrix α *ᵥ y + z) *ᵥ permutationTags z = 0 := by
    rw [Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, ad_add, add_mulVec, ad_mulVec_self, ad_mul_vec_antisymm, mulVec_mulVec, l.lieCenter.1]
    exact funext fun i => by simp [permutationTags]
  have s : permutationTags (realMatrix α *ᵥ x + z) = (realMatrix α).map ofReal *ᵥ permutationTags x + permutationTags z := complexify_mulVec2 (realMatrix α) x ▸ funext fun i => ofReal_add _ _
  have d := (((ch D).1 _ (l.mem x hx)).2 _ (l.mem y hy)).2.2.1.isUnit
  have d₁ := (((ch D₁).1 _ hx).2 _ hy).2.2.1.isUnit
  generalize (realMatrix α).map ofReal = G at a s
  have p : ∀ y, D.pm (realMatrix α *ᵥ y + z) * G = G * D₁.pm y := fun y => by
    simp only [Datum2.pm, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, a]
    rw [← Matrix.mul_assoc, a, Matrix.mul_assoc]
  have q : ∀ y, (1 - D.pm (realMatrix α *ᵥ y + z)) * G = G * (1 - D₁.pm y) := fun y => by
    rw [Matrix.mul_sub, Matrix.sub_mul, p, Matrix.mul_one, Matrix.one_mul]
  rw [Datum2.co, Datum2.co, s, mulVec_add, show D.pm (realMatrix α *ᵥ y + z) *ᵥ permutationTags z = 0 by simp [Datum2.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, b], add_zero,
    mulVec_smul]
  simp only [mulVec_mulVec, p]
  have e : (D.pm (realMatrix α *ᵥ y + z) * D.pm (realMatrix α *ᵥ x + z) + (1 - D.pm (realMatrix α *ᵥ y + z)) * (1 - D.pm (realMatrix α *ᵥ x + z))) * G =
      G * (D₁.pm y * D₁.pm x + (1 - D₁.pm y) * (1 - D₁.pm x)) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, p, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, q, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [← nonsing_inv_mul_cancel_left _ (G * (_ * _)) d, ← Matrix.mul_assoc _ G (_ * _), e, Matrix.mul_assoc G, mul_nonsing_inv_cancel_left _ _ d₁]
variable {𝔱 U : RationalSubspace D.n} {baseIndex10 : RationalSubspace D₁.n} {φ : Matrix (Fin D.n) (Fin D₁.n) ℤ}
omit ch in
theorem realCast_intMatrix : realMatrix (φ.map Int.cast) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem exists_lift_to_subdomain (idealUnit : N.domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (l : holdsAfterForwardStep c 𝔱 U D₁ baseIndex10 φ z) (a : D.LocalModelGrowth w) (w0 : w 0 = c) (m : ∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.subspaceSlice U c) :
    ∃ w₁ : ℂ → Vec2 D₁.n ℝ, w₁ 0 = D₁.y₀ ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w₁ t ∈ D₁.X ∧ φ.map Int.cast *ᵥ w₁ t + z = w t) ∧
      ∀ F, D₁.IsHolomorphicAtIdentity F → DifferentiableAt ℂ (fun t => F (w₁ t)) 0 := by
  rw [l.pt.2] at m
  choose! w₁ m1 rho_inv_mul_rho using m
  obtain ⟨ψ, e⟩ : ∃ ψ : Matrix (Fin D₁.n) (Fin D.n) ℝ, ψ * φ.map (Int.cast : ℤ → ℝ) = 1 := by
    have : (φᵀ * φ).det ≠ 0 := fun t => by
      obtain ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 t
      exact a (l.ignoreExtra.2.1 ((dotProduct_self_eq_zero.1 (by rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, b, zero_dotProduct])).trans
        (mulVec_zero φ).symm))
    refine ⟨((φᵀ * φ).map (Int.castRingHom ℝ))⁻¹ * φᵀ.map (Int.castRingHom ℝ), ?_⟩
    rw [Matrix.mul_assoc]
    exact (congrArg _ Matrix.map_mul.symm).trans (nonsing_inv_mul _ ((Int.castRingHom ℝ).map_det (φᵀ * φ) ▸ (Int.cast_ne_zero.2 this).isUnit))
  refine ⟨w₁, ?_, fun t b => ⟨m1 t b, rho_inv_mul_rho t b⟩, fun F h => differentiableAt_comp_of_holomorphic2 h m1 ?_⟩
  · simpa only [mulVec_mulVec, e, one_mulVec] using congrArg (ψ *ᵥ ·) (add_right_cancel ((rho_inv_mul_rho 0 (Metric.mem_ball_self one_pos)).trans (w0.trans l.pt.1)))
  refine (((ψ.map ofReal).mulVecLin.toContinuousLinearMap.differentiableAt).comp 0 (differentiableAt_coord ch idealUnit hbMem a)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with t b
  show _ = ψ.map ofReal *ᵥ D.co (w 0) (w t)
  rw [w0, l.pt.1, ← rho_inv_mul_rho t b, ← realCast_intMatrix, co_affine_map ch l.ignoreExtra.1 (mem_connectedComponentIn D₁.mem) (m1 t b), mulVec_mulVec, realCast_intMatrix]
  exact ((congrArg (· *ᵥ _) ((Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (Matrix.map · ofReal) e).trans
    (Matrix.map_one _ ofReal_zero ofReal_one)))).trans (one_mulVec _)).symm
omit ch in
theorem realMatrix_mulVec_fixed (l : holdsAfterForwardStep c 𝔱 U D₁ baseIndex10 φ z) {α : SquareMatrix D.n ℚ} (h : ∀ a ∈ D.lieCenter U, α *ᵥ a = a) : realMatrix α *ᵥ z = z := by
  refine (realSpan_le_iff (W := (realMatrix α).mulVecLin.eqLocus .id)).2 (fun a b => (realMatrix_mulVec_cast α a).trans (congrArg countable_algebraicClosure_rat (h a b))) (mem_real_span_iff_rho_add_central.2 fun ψ => mem_centralizer_iff2.2 fun x b => ?_)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose x' e using hd
  replace e : matrixCentralizer x' = (d.1 : ℚ) • x := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  obtain ⟨x₁, rfl⟩ := (l.ignoreExtra.2.2 x').1 (e ▸ U.smul_mem _ b)
  refine (smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d.2) : (d.1 : ℚ) ≠ 0)).1 ?_
  rw [← smul_mulVec, ← ad_smul, ← e, ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, show matrixCentralizer (φ *ᵥ x₁) = φ.map Int.cast *ᵥ matrixCentralizer x₁ from funext ((Int.castRingHom ℚ).map_mulVec φ x₁),
    ← realMatrix_mulVec_cast, mulVec_mulVec, l.ignoreExtra.1.lieCenter.1, zero_mulVec]
  exact funext fun i => by simp

end PureShimura2.Lattice3.Reduction25
