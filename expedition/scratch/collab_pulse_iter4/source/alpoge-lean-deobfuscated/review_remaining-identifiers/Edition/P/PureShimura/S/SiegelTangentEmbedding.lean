/- Reading edition
Defines a linear embedding of symmetric matrices into infinitesimally symplectic matrices
at a Siegel point, proving injectivity, an eigenvalue relation, modular equivariance, and
coordinate regularity, then building frames and automorphy factors.
-/

import P.PureShimura.L.LevelStructureIntertwiningCorrespondence
import P.PureShimura.P.PolynomialGrowthAutomorphicForms
import P.SpecialSubvarieties.P.PolynomialHeightBoundsSiegel

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix Complex HermitianTransfer.B PureShimura2.HasLocalProductExpansion Filter Topology Metric
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR toC periodGraphInclusion den IsHolomorphicOnSiegel)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)
variable {g : ℕ}

theorem char_pow_eq_det_pow {m q : ℕ} (f : CoordinateFamily (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : CoordinateFamily (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : CoordinateFamily (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have hConjInvariant : ∀ u a a' : CoordinateFamily (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, hIndexNe, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      hConjInvariant ((1 : CoordinateFamily (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j hIndexNe c
    have := hConjInvariant (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j hIndexNe, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def periodLinearMap (τ : CoordinateFamily g) : CoordinateFamily g →ₗ[ℂ] MatrixFamily g ℂ := ⟨⟨fun s => periodGraphInclusion τ * s * ((periodGraphInclusion τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem tangent_embed_apply (τ s : CoordinateFamily g) : periodLinearMap τ s = periodGraphInclusion τ * s * ((periodGraphInclusion τ)ᵀ * J (Fin g) ℂ) := rfl
theorem tangent_embed_symplectic (τ : CoordinateFamily g) {s : CoordinateFamily g} (h : s.IsSymm) : IsInfinitesimallySymplectic (periodLinearMap τ s) := by
  simp only [IsInfinitesimallySymplectic, tangent_embed_apply, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem tangent_embed_injective (τ s : CoordinateFamily g) (h : periodLinearMap τ s = 0) : s = 0 := by
  have e : fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) * periodGraphInclusion τ = 1 := by simp [periodGraphInclusion, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) * (M * J (Fin g) ℂ) * (fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g))ᵀ) h
  simp only [tangent_embed_apply, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem tangent_embed_eigen {τ : CoordinateFamily g} (t : τ ∈ siegelProof g) (s : CoordinateFamily g) : toC (hcLe2 τ) * periodLinearMap τ s - periodLinearMap τ s * toC (hcLe2 τ) = (2 : ℂ) • I • periodLinearMap τ s := by
  obtain ⟨a, -, -, b⟩ := Siegel4.HasPermutationExpansion.hodge_eigen_relations t
  rw [tangent_embed_apply, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem tangent_embed_equivariant (β : SubFamily g) {τ : CoordinateFamily g} (t : τ ∈ siegelProof g) (s : CoordinateFamily g) : β.1.map (Int.castRingHom ℂ) * periodLinearMap τ s =
    periodLinearMap (Siegel2.act2 β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * periodGraphInclusion τ = periodGraphInclusion (Siegel2.act2 β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), periodGraphInclusion, periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul, Siegel2.act2,
      nonsing_inv_mul_cancel_right _ _ (((Siegel2.gram_bounds g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [tangent_embed_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem tangent_embed_coord_mem {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → CoordinateFamily g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : MatrixFamily g ℂ →ₗ[ℂ] ℂ) (s : CoordinateFamily g) : (fun a => φ (periodLinearMap (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => periodGraphInclusion (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : CoordinateFamily g) p q)
  rw [funext fun a => e (periodLinearMap (t a) s)]
  simp only [tangent_embed_apply, Matrix.mul_apply, transpose_apply]
  exact adjustedPlaceLogSum fun p _ => adjustedPlaceLogSum fun q _ => mul_mem (adjustedPlaceLogSum fun _ _ => mul_mem (adjustedPlaceLogSum fun _ _ => mul_mem (o _ _) (c _))
    (adjustedPlaceLogSum fun _ _ => mul_mem (o _ _) (c _))) (c _)
def biquadratic_eval_difference_bounds (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π : CoordinateFamily g → Vec2 D.n ℝ} (h : termModel D b π)
include h
theorem termModel.cast_val_of_dvd : ∃ c : HermitianTransfer.PeriodRepresentation D.L D.y₀ g 0, (∀ τ ∈ siegelProof g, c.Corresponds τ (π τ)) ∧ ∀ Y, IsInfinitesimallySymplectic Y → Y ∈ Siegel2.project2 c.logHeight2 := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (base_proof D)
  let c : HermitianTransfer.PeriodRepresentation D.L D.y₀ g 0 := ⟨fun i => intToRat (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.basisCombination_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => isInfinitesimallySymplectic_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((Siegel2.complex_structure_properties g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.hcLe2 _ t₀, latticeMap_apply, e]; simp only [castReal_castRat_eq_castInt])⟩
  have r : ∀ x, rhoLinear ℝ c x = taggedConsistencyRows ℝ b x := fun x => by rw [rho_linear_apply, latticeMap_apply]; simp only [c, castReal_castRat_eq_castInt]
  refine ⟨c, fun τ t => corresponds_of_matrix_eq c Siegel2.complex_structure_properties t ?_, fun Y y => ?_⟩
  · rw [double_eq_add, central_linear_apply, Fin.sum_univ_zero, add_zero, r, h.hcLe2 τ t]
  · obtain ⟨x, rfl⟩ := h.exists_coords_of_symplectic y
    exact (mem_real_span_iff_rho_add_central c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem termModel.sym : ∃ S : Submodule ℂ (CoordinateFamily g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = complexDimension2 D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.cast_val_of_dvd
  obtain ⟨a1, -, -, a2⟩ := Siegel2.subalgebra_gradient_models g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((Siegel2.block_lie_products_holds g _).2.1 _ (scaleFilter Siegel2.local_uniformization (base_point_corresponds c Siegel2.complex_structure_properties))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (right_independent_of_basis_change Siegel2.complex_structure_properties Siegel2.local_uniformization g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem termModel.exists_equivariant_adapted_frame : ∃ (F : CoordinateFamily g → Frame2 D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : MatrixFamily g ℂ →ₗ[ℂ] ℂ) (s : CoordinateFamily g), ∀ τ,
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
  obtain ⟨p, q, p0, q0, hDetPow⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : CoordinateFamily g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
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
  have hInjective : ∀ {A A' : Matrix (Fin D.n) (Fin (complexDimension2 D.L D.y₀)) ℂ}, (∀ x, taggedConsistencyRows ℂ b (A *ᵥ x) = taggedConsistencyRows ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.basisCombination_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (periodLinearMap τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, hInjective fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), hInjective fun x => evaluation_eq_and_mem_of_height_bounds (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, Siegel2.CongruenceAndGaloisLifting.symplectic_val_mul_inv]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, hDetPow _ (((Siegel2.gram_bounds g).2.1 β).2 τ t).1]⟩⟩⟩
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
theorem termModel.hFinMod (fr : LocalStructureStatement) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) {f : CoordinateFamily g → ℂ} (a : IsHolomorphicOnSiegel f) (p : Siegel4.ThetaZerosAsModularZeros.HasPolynomialGrowth6 fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ HasLocalProductExpansion.hFinMod D := by
  obtain ⟨c, o, -⟩ := h.cast_val_of_dvd
  obtain ⟨_, T, _, -, hAnalytic2, -, k⟩ := coordForm g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ siegelProof g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (hAnalytic2.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => adjustedPlaceLogSum (R := biquadratic_eval_difference_bounds _) fun l _ =>
      mul_mem (fun ξ => (entrywiseAnalytic_e2 ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ siegelProof g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : HeightFiniteness D.X fun y => (2 : ℝ) • taggedConsistencyRows ℝ b y := fun i j => by
      simp only [latticeMap_apply, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (const_mem_growth _) (adjustedPlaceLogSum fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (const_mem_growth _))
    obtain ⟨C', n', p'⟩ := mul_mem (const_mem_growth C) (pow_mem (add_mem (const_mem_growth 1) (adjustedPlaceLogSum (s := Finset.univ) fun i _ =>
      HeightFiniteness.mul (A := fun y => ((2 : ℝ) • taggedConsistencyRows ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [Siegel4.ThetaZerosAsModularZeros.growthWeight, h.hcLe2 τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem termModel.partitionEntropy (fr : LocalStructureStatement) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) (i j : Fin g) : (fun y => t y i j) ∈ HasLocalProductExpansion.hFinMod D :=
  h.hFinMod ht fr coordForm (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (Siegel4.ThetaZerosAsModularZeros.budget m).1 i j
      have := Siegel4.ThetaZerosAsModularZeros.one_le_heightWeight τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem termModel.wt (fr : LocalStructureStatement) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) : (∀ y, D.LocalModelGrowth y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ HasLocalProductExpansion.hFinMod D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ siegelProof g, H (π τ) ≠ 0 ∧
      ∀ (β : SubFamily g) (γ : IntGL D.n), AuxiliaryBounds b β.1 γ.1 →
        H (π (Siegel2.act2 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.idx5 (domainActionMatrix D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.exists_equivariant_adapted_frame
  obtain ⟨B, T, d, _, -, hAnalytic2, ⟨E, e⟩, k⟩ := fr D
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
      .comp _ ((hAnalytic2 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (hDiff _)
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

end PureShimura2.LinearGroup.ResidueSubspaceFamily
