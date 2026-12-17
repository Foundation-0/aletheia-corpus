/- Reading edition
Computes projector actions on eigenvectors of the complex structure, shows equivariance of
coordinates and projectors, expresses automorphy factors as determinants, and proves
vectors with proportional theta derivatives vanish.
-/

import P.PureShimura.C.CayleyChartsOnPeriodDomain
import P.PureShimura.R.RationalLieLatticeTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.CayleyParametrization
open Matrix Set Complex Filter Topology PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.negStep
variable {D : Datum2} {y y' : Vec2 D.n ℝ} {G G' : SquareMatrix D.n ℂ} {u w : Vec2 D.n ℂ} {a b : ℂ}

theorem projector_mulVec_of_eigen (h : LaurentPoly y a u) : D.bracket2 y *ᵥ u = (-(2⁻¹ * (I * a + a * a))) • u := by
  simp only [Datum2.bracket2, neg_mulVec, smul_mulVec, add_mulVec, sq, ← mulVec_mulVec, show D.complexAdjoint y *ᵥ u = a • u from h, mulVec_smul]
  module
theorem pm_fixes_neg_I_eigen (h : LaurentPoly y (-I) u) : D.pm y *ᵥ u = u := by
  simp only [Datum2.pm, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, show D.complexAdjoint y *ᵥ u = -I • u from h, mulVec_smul, smul_smul, ← sub_smul]
  rw [show (2 : ℂ)⁻¹ * (I * -I - -I * -I) = 1 by linear_combination -I_mul_I, one_smul]
theorem equivariant_conj_projectors (g : L.harm D.L G) (e : G *ᵥ permutationTags y = permutationTags y') : G * D.pm y = D.pm y' * G ∧ G * D.bracket2 y = D.bracket2 y' * G := by
  have a : G * D.complexAdjoint y = D.complexAdjoint y' * G := by rw [Datum2.complexAdjoint, g, e, Datum2.complexAdjoint]
  have b : G * D.complexAdjoint y ^ 2 = D.complexAdjoint y' ^ 2 * G := by rw [sq, sq, ← mul_assoc, a, mul_assoc, a, mul_assoc]
  simp only [Datum2.pm, Datum2.bracket2, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, a, b, and_self]
theorem coordinate_equivariance (g : L.harm D.L G) (i : G * G' = 1) (e₀ : G *ᵥ permutationTags D.y₀ = permutationTags D.y₀) (e : G *ᵥ permutationTags y = permutationTags y') :
    D.co D.y₀ y' = G *ᵥ D.co D.y₀ y := by
  have n := isUnit_det_of_right_inverse i
  have a := (equivariant_conj_projectors g e).1
  have b := (equivariant_conj_projectors g e₀).1
  have c : D.pm y' * D.pm D.y₀ + (1 - D.pm y') * (1 - D.pm D.y₀) = G * (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) * G⁻¹ := by
    rw [← mul_nonsing_inv_cancel_right G (_ + _) n]
    congr 1
    linear_combination (norm := noncomm_ring) a + b - 2 * (a * D.pm D.y₀) - 2 * (D.pm y' * b)
  rw [Datum2.co, Datum2.co, c, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ n, mulVec_smul, ← congrArg (D.pm y' *ᵥ ·) e₀]
  simp only [mulVec_mulVec, ← a, mul_assoc, nonsing_inv_mul_cancel_left _ _ n]
theorem automorphy_eq_det_formula (ch : N.BoundedFrobeniusPrime) (g : L.harm D.L G) (e₀ : G *ᵥ permutationTags D.y₀ = permutationTags D.y₀) (h : y ∈ D.X) :
    D.idx5 G y = (G * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)).det := by
  have hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have x : LaurentPoly D.y₀ (-I) (D.co D.y₀ y) := (((ch D).1 _ hyPos).2 y h).1 ▸ pm_mulVec_eigen_neg_I hyPos _
  rw [Datum2.idx5, ← (equivariant_conj_projectors g e₀).2, mul_assoc, mul_assoc]
  refine congrArg (fun M => (G * M + (1 - D.bracket2 D.y₀)).det) (ext_iff_mulVec.2 fun v => ?_)
  have p := proj_mulVec_eigen_I hyPos v
  simp only [Datum2.e2, sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, projector_mulVec_of_eigen p, projector_mulVec_of_eigen (x.monoElt p),
    projector_mulVec_of_eigen (x.monoElt (x.monoElt p))]
  simp [← two_mul]
theorem det_eq_prod_eigenvalues2 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (Vec2 D.n ℂ)) {d : ι → ℂ} (h : ∀ i, G *ᵥ e i = d i • e i) :
    G.det = ∏ i, d i := by
  classical
  rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix e, ← det_diagonal]
  exact congrArg det (Matrix.ext fun i j => by
    by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, h, q])
theorem eigen_pair_product_one {𝔱} (ρ : firstRadius D 𝔱) (g : L.harm D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) (σ) :
    l (σ, 2) * l (σ, 0) = 1 := by_contra fun z => by
  have k : ∀ j, ρ.e j ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ρ.e (σ, 0) = 0 := fun j => by_contra fun d => by
    have t := killing_ad_mulVec_left (L := D.L) (ρ.e (σ, 1)) (ρ.e j) (ρ.e (σ, 0))
    rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, ← neg_smul, smul_eq_mul, smul_eq_mul, mul_left_inj' d] at t
    obtain ⟨τ, c⟩ := j
    obtain rfl : σ = τ := by_contra fun q => by simp [q] at t
    obtain rfl : c = 2 := Fin.ext (Nat.cast_injective (R := ℂ) (by simp at t ⊢; linear_combination -t))
    have := congrArg (fun M => ρ.e (σ, 2) ⬝ᵥ M *ᵥ ρ.e (σ, 0)) (g.killingMatrix2 i)
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec _ Gᵀ, vecMul_transpose, h, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    exact z this
  refine ρ.e.ne_zero (σ, 0) (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℂ) D.mem) (dotProduct_eq_zero_iff.1 fun v => ?_))
  rw [dotProduct_comm, ← ρ.e.sum_repr v]
  simp only [sum_dotProduct, smul_dotProduct, k, smul_zero, Finset.sum_const_zero]
theorem base_point_eigenvector {𝔱} (ρ : firstRadius D 𝔱) (i) : LaurentPoly D.y₀ (-I * ∑ j, IsIntegralAutomorph.wt (ρ.J j) i) (ρ.e i) := by
  have := congrArg (fun x => -I • negStep.adLinear D.L ℂ x *ᵥ ρ.e i) ρ.reduction_main2
  simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
  refine this.trans ?_
  rw [mul_smul, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ρ.wt _ _)
theorem weight_sum_eq {𝔱} (ρ : firstRadius D 𝔱) (j c) : ∑ k, IsIntegralAutomorph.wt (ρ.J k) (ρ.J j, c) = 1 - (c.1 : ℂ) := by simp [IsIntegralAutomorph.wt]
theorem det_formula_mul_prod_eq_one {𝔱} (ρ : firstRadius D 𝔱) (g : L.harm D.L G) (i : G * G' = 1) {l : _ → ℂ} (h : ∀ k, G *ᵥ ρ.e k = l k • ρ.e k) :
    (G * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)).det * ∏ j, l (ρ.J j, 0) = 1 := by
  have a := det_eq_prod_eigenvalues2 (G := G * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)) ρ.e (d := fun k => 1 + (l k - 1) * (2⁻¹ * ((∑ j, IsIntegralAutomorph.wt (ρ.J j) k) *
    ((∑ j, IsIntegralAutomorph.wt (ρ.J j) k) - 1)))) fun k => by
      rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, projector_mulVec_of_eigen (base_point_eigenvector ρ k), mulVec_smul, h, one_mulVec]
      generalize ∑ j, IsIntegralAutomorph.wt (ρ.J j) k = c
      rw [show I * (-I * c) + -I * c * (-I * c) = -(c * (c - 1)) by linear_combination (c * c - c) * I_mul_I]
      module
  rw [a, ← Fintype.prod_of_injective (fun j => (ρ.J j, (2 : Fin 3))) (fun i j q => ρ.J.injective (congrArg Prod.fst q))
    (fun j => l (ρ.J j, 2)) _ ?_ fun j => ?_, ← Finset.prod_mul_distrib]
  · simp only [eigen_pair_product_one ρ g i h, Finset.prod_const_one]
  · rintro ⟨σ, c⟩ q
    by_cases z : σ ∈ range ρ.J
    · obtain ⟨j, rfl⟩ := z
      rw [weight_sum_eq]
      fin_cases c
      · simp
      · simp
      · exact (q ⟨j, rfl⟩).elim
    · rw [Finset.sum_eq_zero fun j _ => IsIntegralAutomorph.weight_eq_zero_of_ne fun r => z ⟨j, r⟩]; simp
  · rw [weight_sum_eq, show (((2 : Fin 3).1 : ℕ) : ℂ) = 2 by simp]
    ring

section
variable {ψ : Vec2 D.n ℂ → Vec2 D.n ℝ} {O : Set (Vec2 D.n ℂ)} (weight_one : IsOpen O)
  (hImageEq20 : D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) (p : ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y)
theorem coeff_monomial_sum_of_not_mem : D.co D.y₀ D.y₀ = 0 := by rw [Datum2.co, (eigen_zero_self D.y₀).pm (by simp), mulVec_zero, smul_zero]
include weight_one hImageEq20 p
theorem controlled_approx_of_same_point (h : D.pm D.y₀ *ᵥ u = u) : ∀ᶠ s : ℂ in 𝓝 0, ψ (s • u) ∈ D.X ∧ D.co D.y₀ (ψ (s • u)) = s • u := by
  refine ((continuous_id.smul (continuous_const (y := u))).continuousAt.eventually_mem (s := O) (weight_one.mem_nhds ?_)).mono fun s m => ?_
  · exact (hImageEq20.le ⟨_, mem_connectedComponentIn D.mem, coeff_monomial_sum_of_not_mem.trans (zero_smul ℂ u).symm⟩).1
  · obtain ⟨y, hyEq, y2 : _ = s • u⟩ := hImageEq20.ge ⟨m, s • u, (mulVec_smul _ _ _).trans (congrArg _ h)⟩
    rw [← y2, p y hyEq]
    exact ⟨hyEq, rfl⟩
theorem coordWeight (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) {F} (f : D.IsHolomorphicAtIdentity F) : ∃ Λ : Vec2 D.n ℂ →L[ℂ] ℂ, ∀ u, D.pm D.y₀ *ᵥ u = u →
    HasDerivAt (fun s : ℂ => F (ψ (s • u))) (Λ u) 0 := by
  obtain ⟨φ, a, b⟩ := ((ho D).2.1 F f).2.1
  refine ⟨fderiv ℂ φ 0, fun u h => HasDerivAt.congr_of_eventuallyEq ?_ ((controlled_approx_of_same_point weight_one hImageEq20 p h).mono fun s m => (b _ m.1).trans
    (congrArg φ m.2))⟩
  simpa only [Function.comp_def, one_smul, id] using (a 0 ⟨_, mem_connectedComponentIn D.mem, coeff_monomial_sum_of_not_mem⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℂ)).smul_const u) (zero_smul ℂ u).symm
theorem eq_zero_of_theta_derivative {M : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base M θ 𝒯) (h : D.pm D.y₀ *ᵥ u = u)
    (d : ∀ (ε : ℂ) i, HasDerivAt (fun s : ℂ => θ (ψ (s • ε • u)) i) (ε * a * θ D.y₀ i) 0) : u = 0 := by_contra fun z => by
  obtain ⟨ε, e0, e⟩ := Metric.eventually_nhds_iff_ball.1 (controlled_approx_of_same_point weight_one hImageEq20 p h)
  have z' := smul_ne_zero (ofReal_ne_zero.2 e0.ne') z
  replace e : ∀ t ∈ Metric.ball (0 : ℂ) 1, ψ (t • (ε : ℂ) • u) ∈ D.X ∧ D.co D.y₀ (ψ (t • (ε : ℂ) • u)) = t • (ε : ℂ) • u := fun t m => by
    rw [smul_smul]
    refine e _ ?_
    rw [mem_ball_zero_iff] at m ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg e0.le]
    exact mul_lt_of_lt_one_left e0 m
  replace d := d ε
  generalize (ε : ℂ) • u = u at e d z'
  have hZeroMem := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have hHalfMem : (2 : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_inv, Complex.norm_ofNat]; norm_num
  refine z' (funext fun i => Eq.trans ?_ (B.theta_tangent_eq_zero_of_proportional (fun t => ψ (t • u)) ⟨fun i => (differentiableOn_id.mul_const (u i)).congr fun t m =>
    congrFun (e t m).2 i, fun t m => (e t m).1, _, hHalfMem, fun q => z' ?_⟩ (ε * a) (fun i => ?_) i))
  · exact ((hasDerivAt_mul_const (u i)).congr_of_eventuallyEq (mem_of_superset (Metric.isOpen_ball.mem_nhds hZeroMem) fun t m =>
      congrFun (e t m).2 i)).deriv.symm
  · simpa using (e _ hHalfMem).2.symm.trans ((congrArg (D.co D.y₀) q).trans (e _ hZeroMem).2)
  · rw [(d i).deriv, zero_smul, ← coeff_monomial_sum_of_not_mem, p _ (mem_connectedComponentIn D.mem)]
end
theorem holomorphic {T : AuxiliaryBounds} (o : TorsionExponents T D) (t : ℂˣ) (f : T.R) : D.IsHolomorphicAtIdentity fun y => T.ev (t • o.sec y) f := by
  obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
  choose φ b c using fun j => holomorphic_eval_of_homogeneous o (a j)
  exact ⟨fun v => ∑ j ∈ Finset.range N, t.1 ^ j * φ j v, DifferentiableOn.fun_sum fun j _ => (b j).const_mul _, fun y m =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => (a j t _).trans (congrArg _ (c j y m)))⟩
theorem tor {T : AuxiliaryBounds} (o : TorsionExponents T D) {𝔱} (ρ : firstRadius D 𝔱) {δ} (h : ∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) : L.harm D.L (normProduct.ratMatrixToComplex (o.mat δ)) ∧
    normProduct.ratMatrixToComplex (o.mat δ) *ᵥ permutationTags D.y₀ = permutationTags D.y₀ ∧ ∃ l : _ → ℂ, ∀ i, normProduct.ratMatrixToComplex (o.mat δ) *ᵥ ρ.e i = l i • ρ.e i := by
  have g : L.harm D.L (normProduct.ratMatrixToComplex (o.mat δ)) := Top.U.IsAdjointIntertwiner.splitting_map ℂ ((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.1
  have f : ∀ σ, normProduct.ratMatrixToComplex (o.mat δ) *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1) := fun σ => Submodule.span_le
    (p := LinearMap.eqLocus (normProduct.ratMatrixToComplex (o.mat δ)).mulVecLin .id).2 (image_subset_iff.2 fun a m =>
      (Top.U.ratCastMatrix_mulVec (R := ℂ) _ a).trans (congrArg _ (h a m))) (ρ.tor σ)
  refine ⟨g, smul_right_injective _ I_ne_zero ?_, Classical.skolem.1 (IsIntegralAutomorph.automorph_fixing_middle_diagonal ρ.wt g f)⟩
  simp only [← mulVec_smul, ρ.reduction_main2, mulVec_sum, f]

theorem eval_exp_smul_eq_zero (ch : N.BoundedFrobeniusPrime) (height_bound_of_offdiag : HasLocalProductExpansion.PeriodCoordinateTopology) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) : torus_fixed_point_tangent_eigenvalues := fun D 𝔱 ρ C M T o m ⟨b, _⟩ M0 hNilpotent is x hXSpec => by
  obtain ⟨-, -, -, ⟨O, weight_one, hImageEq20⟩, ψ, -, p⟩ := height_bound_of_offdiag D
  have hyPos := b.1.1
  have B := (C.base M M0 hNilpotent).1
  obtain ⟨t, rfl⟩ : ∃ t : ℂˣ, x = t • o.sec D.y₀ := hXSpec ▸ exists_scalar_eq_section o x
  choose Λ hΛ using fun f => coordWeight weight_one hImageEq20 p ho (holomorphic o t f)
  have hPsiZero : ∀ u : Vec2 D.n ℂ, ψ ((0 : ℂ) • u) = D.y₀ := fun u => by rw [zero_smul, ← coeff_monomial_sum_of_not_mem, p _ hyPos]
  have hPmFixesBasis : ∀ j, D.pm D.y₀ *ᵥ ρ.e (ρ.J j, 0) = ρ.e (ρ.J j, 0) := fun j => pm_fixes_neg_I_eigen (by simpa [weight_sum_eq] using base_point_eigenvector ρ (ρ.J j, 0))
  refine ⟨fun i => ⟨⟨fun f => Λ f (ρ.e (ρ.J (i.cast o.can.2), 0)), fun f f' => (hΛ _ _ (hPmFixesBasis _)).unique (by
    simpa only [map_add] using (hΛ f _ (hPmFixesBasis _)).fun_add (hΛ f' _ (hPmFixesBasis _)))⟩, fun c f => (hΛ _ _ (hPmFixesBasis _)).unique (by
      simp only [map_smul]; exact (hΛ f _ (hPmFixesBasis _)).const_mul c.1)⟩, ⟨fun i f f' => (hΛ _ _ (hPmFixesBasis _)).unique ?_, fun c₀ c h => ?_⟩,
    fun δ h => ?_⟩
  · have := (hΛ f' _ (hPmFixesBasis (i.cast o.can.2))).fun_mul (hΛ f _ (hPmFixesBasis (i.cast o.can.2)))
    simp only [hPsiZero, ← map_mul, mul_comm f', mul_comm (Λ f' _)] at this
    exact this
  · refine funext (Fintype.linearIndependent_iff.1 (ρ.e.linearIndependent.comp (fun i => (ρ.J (Fin.cast o.can.2 i), 0))
      fun i j q => Fin.cast_injective _ (ρ.J.injective (congrArg Prod.fst q))) c ?_)
    simp only [Function.comp_apply]
    have pu : D.pm D.y₀ *ᵥ ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) = ∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0) := by
      simp only [mulVec_sum, mulVec_smul, hPmFixesBasis]
    replace h : ∀ j, Λ (m.z j) (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) = -(c₀ * T.ev (t • o.sec D.y₀) (m.z j)) := fun j => by
      simp only [map_sum, map_smul, smul_eq_mul]; exact eq_neg_of_add_eq_zero_right (h j)
    obtain ⟨a, e, v, -⟩ := is.hVertical
    obtain ⟨k, hThetaNe : C.θ M D.y₀ k ≠ 0⟩ := Function.ne_iff.1 (B.model.ne _ hyPos)
    choose Θ hΘ using fun i => coordWeight weight_one hImageEq20 p ho (B.holomorphic i).1
    have r : ∀ y ∈ D.X, ∃ s, s ≠ 0 ∧ ∀ i, T.ev (t • o.sec y) (m.z (e.symm (Fin.cons i fun _ => k))) = s * (C.θ M y i * C.θ M y k ^ a) :=
      fun y q => (v (t • o.sec y)).imp fun s w => ⟨section_ne_zero m w, fun i => by
        rw [w, rational_action_one, projection_smul2, (o.sc y q).1, e.apply_symm_apply, Fin.prod_univ_succ]; simp⟩
    refine eq_zero_of_theta_derivative weight_one hImageEq20 p B pu (a := Θ k (∑ i, c i • ρ.e (ρ.J (i.cast o.can.2), 0)) / C.θ M D.y₀ k) fun ε i =>
      (hΘ i _ (by rw [mulVec_smul, pu])).congr_deriv ?_
    have := (((hΛ (m.z (e.symm (Fin.cons i fun _ => k))) _ pu).fun_mul (hΘ k _ pu)).congr_of_eventuallyEq
      ((controlled_approx_of_same_point weight_one hImageEq20 p pu).mono fun s q => by obtain ⟨_, -, w⟩ := r _ q.1; simp only [w]; ring)).unique
      ((hΛ (m.z (e.symm (Fin.cons k fun _ => k))) _ pu).fun_mul (hΘ i _ pu))
    obtain ⟨s, s0, w⟩ := r _ hyPos
    simp only [hPsiZero, h, w] at this
    rw [map_smul, smul_eq_mul, mul_assoc, div_mul_eq_mul_div]
    exact congrArg _ (eq_div_of_mul_eq hThetaNe (mul_left_cancel₀ (mul_ne_zero s0 (pow_ne_zero a hThetaNe)) (by linear_combination -this)))
  obtain ⟨g, e₀, l, hl⟩ := tor o ρ h
  have i : normProduct.ratMatrixToComplex (o.mat δ) * normProduct.ratMatrixToComplex (o.mat δ⁻¹) = 1 := (Top.U.castMatrix_mul6 _ _).symm.trans (by
    rw [← map_mul, mul_inv_cancel, map_one]; exact Top.U.castMatrix_one4)
  have cg : ∀ y, normProduct.ratMatrixToComplex (o.mat δ) *ᵥ permutationTags y = permutationTags (normProduct.translateWitt (o.mat δ) y) := fun y => ((complexify_mulVec2 _ y).trans (congrArg (· *ᵥ permutationTags y)
    (Matrix.ext fun i j => ofReal_ratCast _))).symm
  obtain ⟨s, -, s2⟩ := (o.sc _ hyPos).2 δ
  have s1 : ∀ y ∈ D.X, s • δ • t • o.sec y = t • o.sec (normProduct.translateWitt (o.mat δ) y) := fun y q => by
    obtain ⟨s', hsEq, hsUnit⟩ := (o.sc y q).2 δ
    rw [hsEq, T.stabilizer_proj_eq_of_cond_indep, smul_comm, Units.ext (hsUnit.trans (by rw [s2, automorphy_eq_det_formula ch g e₀ q, automorphy_eq_det_formula ch g e₀ hyPos]))]
  refine ⟨s, fun σ => l (σ, 0), fun σ => hl _, ?_, ?_, fun Φ P i f => (hΛ _ _ (hPmFixesBasis _)).unique ?_, fun δ' h' => ?_⟩
  · rw [s2, automorphy_eq_det_formula ch g e₀ hyPos, ← mul_pow, det_formula_mul_prod_eq_one ρ g i hl, one_pow]
  · rw [s1 _ hyPos, show normProduct.translateWitt (o.mat δ) D.y₀ = D.y₀ from funext fun k => ofReal_injective (congrFun ((cg _).symm.trans e₀) k)]
  · refine ((hΛ f (l (ρ.J (i.cast o.can.2), 0) • ρ.e _) (by rw [mulVec_smul, hPmFixesBasis])).congr_deriv (map_smul _ _ _)).congr_of_eventuallyEq
      ((controlled_approx_of_same_point weight_one hImageEq20 p (hPmFixesBasis (i.cast o.can.2))).mono fun r q => ?_)
    have := p (normProduct.translateWitt (o.mat δ) _) (((o.inj.2 _).1 ⟨δ, rfl⟩).choose_spec.2.1.2 _ q.1)
    rw [coordinate_equivariance g ‹_› e₀ (cg _), q.2, mulVec_smul, hl] at this
    simp only [P _ f, s1 _ q.1, this]
  · obtain ⟨-, -, l', hl'⟩ := tor o ρ h'
    refine o.inj.1 (map_injective (Rat.cast_injective (α := ℂ)) ?_)
    simp only [map_mul]
    exact (Top.U.castMatrix_mul6 _ _).trans ((IsIntegralAutomorph.matrix_ext_of_basis_mulVec ρ.e fun k => show (normProduct.ratMatrixToComplex _ * normProduct.ratMatrixToComplex _) *ᵥ _ = (normProduct.ratMatrixToComplex _ * normProduct.ratMatrixToComplex _) *ᵥ _ by
      simp only [← mulVec_mulVec, hl, hl', mulVec_smul, smul_smul, mul_comm]).trans (Top.U.castMatrix_mul6 _ _).symm)
end PureShimura2.ModPFrobenius.CayleyParametrization
