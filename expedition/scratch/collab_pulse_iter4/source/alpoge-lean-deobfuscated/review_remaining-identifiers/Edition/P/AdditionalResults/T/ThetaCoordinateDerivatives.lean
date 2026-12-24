/- Reading edition
Defines coordinates pairing a symmetric unit matrix with matrix-valued functions, proves
their additivity and bilinear identities, and computes directional derivatives of theta
quotients in these coordinates.
-/

import P.AdditionalResults.D.DirectionalDerivativeCalculus

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g M : ℕ}

abbrev symUnitMatrix (p : archimedeanSum g) : CoordinateFamily g := sym (Pi.single p 1)
def periodDerivativeTerm (p : archimedeanSum g) (f : Fin g → Fin g → ℂ) : ℂ := ∑ q : Fin g × Fin g, Real.pi * I * symUnitMatrix p q.1 q.2 * f q.1 q.2
theorem rank_distance_theta_coord {ν : Type} {φ : ν → Point3 g → ℂ} {b : ℕ} (p : archimedeanSum g) {f : Fin g → Fin g → Point3 g → ℂ} (h : ∀ i j, Place2 φ b (f i j)) :
    Place2 φ b fun v => periodDerivativeTerm p fun i j => f i j v := Place2.sum2 _ fun q => (h q.1 q.2).computable_nat_mul _
theorem theta_coord_add (p : archimedeanSum g) (f f' : Fin g → Fin g → ℂ) : periodDerivativeTerm p (fun i j => f i j + f' i j) = periodDerivativeTerm p f + periodDerivativeTerm p f' := by
  simp only [periodDerivativeTerm, mul_add, Finset.sum_add_distrib]
theorem theta_coord_sum_mul (p : archimedeanSum g) (f : Fin g → Fin g → Fin g → ℂ) (a : Fin g → ℂ) :
    ∑ k, periodDerivativeTerm p (f k) * a k = periodDerivativeTerm p fun i j => ∑ k, f k i j * a k := by
  simp only [periodDerivativeTerm, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
theorem theta_coord_sym_bilinear (p : archimedeanSum g) (x y : Fin g → ℂ) :
    periodDerivativeTerm p (fun i j => y i * x j + y j * x i) = 2 * Real.pi * I * (x ⬝ᵥ symUnitMatrix p *ᵥ y) := by
  have h : ∀ x y : Fin g → ℂ, periodDerivativeTerm p (fun i j => y j * x i) = Real.pi * I * (x ⬝ᵥ symUnitMatrix p *ᵥ y) := fun x y => by
    simp only [periodDerivativeTerm, Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [theta_coord_add, h]
  simp only [mul_comm (y _)]
  rw [h, dotProduct_mulVec y, ← mulVec_transpose, sym_transpose, dotProduct_comm]; ring

section
variable (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (p : archimedeanSum g) {μ : (sameValueAt g → ℂ) → Point3 g → ℂ} (f : HeatEquationFunctional μ) {v : Point3 g} (hWitness : v ∈ LevelFunction g)
include profileMoment auxInput5 hM f hWitness
theorem hdNonneg : HasDirectionalDeriv v (mul_apply4 M p v) (fun u => μ 1 u / zeroCharTheta M u) (periodDerivativeTerm p fun i j => μ (periodVector3 M v i j) v / zeroCharTheta M v) := by
  simpa only [Pi.one_apply, mul_one, periodDerivativeTerm] using hasDirDeriv_normalized_theta profileMoment f hWitness auxInput5 hM p (exp_growth_one profileMoment)
theorem hBasicBound : ∃ d : Fin g → ℂ, (∀ j, HasDirectionalDeriv v (mul_apply4 M p v) (fun u => μ (fun x => x j) u / zeroCharTheta M u) (d j)) ∧
    ∀ k, (d ᵥ* (firstMomentMatrix M v)⁻¹) k = periodDerivativeTerm p (fun i j => μ (correctedCubicProduct M v i j k) v / zeroCharTheta M v) +
      ((fun l => μ (hLt2 M v l) v / zeroCharTheta M v) ᵥ* (symUnitMatrix p * (2 * Real.pi * I : ℂ) • logHeight2 M v)) k := by
  refine ⟨fun l => periodDerivativeTerm p fun i j => μ (fun u => periodVector3 M v i j u * u l) v / zeroCharTheta M v,
    fun j => hasDirDeriv_normalized_theta profileMoment f hWitness auxInput5 hM p (exp_growth_coord profileMoment j), fun k => ?_⟩
  have c := fun z i => exp_growth_mul profileMoment (exp_growth_const profileMoment z) (exp_growth_inverse_column_form profileMoment M v i)
  have e : ∀ i j, ∑ l, μ (fun u => periodVector3 M v i j u * u l) v / zeroCharTheta M v * (firstMomentMatrix M v)⁻¹ l k = μ (correctedCubicProduct M v i j k) v / zeroCharTheta M v +
      (logHeight2 M v i k * (μ (hLt2 M v j) v / zeroCharTheta M v) + logHeight2 M v j k * (μ (hLt2 M v i) v / zeroCharTheta M v)) := fun i j => by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← add_div]
    rw [← moment_mul_coord_eq_sum profileMoment f hWitness (expGrowth_quadratic_hermite profileMoment v i j), ← f.computable_nat_mul, ← f.computable_nat_mul, ← f.add' (mem_analytic_domain_of_mem_level_set profileMoment hWitness) (c _ _) (c _ _),
      ← f.add' (mem_analytic_domain_of_mem_level_set profileMoment hWitness) (expGrowth_cubic_hermite profileMoment v i j k) (exp_growth_add profileMoment (c _ _) (c _ _))]
    congr 2; funext u; simp only [periodVector3, correctedCubicProduct]; ring
  refine (theta_coord_sum_mul p (fun l i j => μ (fun u => periodVector3 M v i j u * u l) v / zeroCharTheta M v) _).trans ?_
  simp only [e]
  rw [theta_coord_add, theta_coord_sym_bilinear p _ fun i => logHeight2 M v i k, Matrix.mul_smul, vecMul_smul]
  rfl
end

theorem derivative_formula_proof : WeightZeroQuotientFromInputs := by
  intro profileMoment hAuxInput auxInput5 hLevelInput g M hM
  have hMatrixAux := combinationSystem_of_theta_shift profileMoment hAuxInput hLevelInput hM
  have hLevelAux := combinationSystem_of_characteristic profileMoment hLevelInput hM
  have nb : ∀ v ∈ LevelFunction g, ∀ᶠ u in 𝓝 v, u ∈ LevelFunction g := fun v hWitness => (profileMoment g).2.2.2.2.1.mem_nhds hWitness
  have ne : ∀ v ∈ LevelFunction g, ∀ i j c, thetaChar M (hIdem4 i + hIdem4 j) c 1 v ≠ 0 := fun v hWitness => ((auxInput5 g M hM).2.2 v hWitness).1
  have n1 : ∀ v ∈ LevelFunction g, ∀ i, thetaChar M (hIdem4 (some i)) 0 1 v ≠ 0 := fun v hWitness i => by simpa [hIdem4] using ne v hWitness (some i) none 0
  have n0 : ∀ v ∈ LevelFunction g, zeroCharTheta M v ≠ 0 := fun v hWitness => theta_char_ne_zero auxInput5 hM hWitness 0
  have hDetNeZero : ∀ v ∈ LevelFunction g, (firstMomentMatrix M v).det ≠ 0 := fun v hWitness => ((auxInput5 g M hM).2.2 v hWitness).2.1
  let o : LayeredIndex g M := fun _ => ⟨0, hM.scaled_adjoint_product_nonneg⟩
  have hPairRatioRank : ∀ i j, Place2 (twistedBlock M) 1 fun v => zeroCharTheta M v / thetaChar M (hIdem4 i + hIdem4 j) 0 1 v := fun i j =>
    Place2.coord3 (φ := twistedBlock M) (.inr (.inr ((i, j), o)))
  have hSingleRatioRank : ∀ i, Place2 (twistedBlock M) 1 fun v => zeroCharTheta M v / thetaChar M (hIdem4 (some i)) 0 1 v := fun i => by simpa [hIdem4] using hPairRatioRank (some i) none
  have hMuRatio : ∀ {μ}, HeatEquationFunctional μ → ∀ v ∈ LevelFunction g, ∀ k, μ (hLt2 M v k) v / zeroCharTheta M v =
      ∑ j, μ (fun x => x j) v / zeroCharTheta M v * (firstMomentMatrix M v)⁻¹ j k := fun f v hWitness k => by
    have := moment_mul_coord_eq_sum (M := M) profileMoment f hWitness (exp_growth_one profileMoment) k
    simp only [Pi.one_apply, one_mul] at this
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← this]
  let d2 := fun (p : archimedeanSum g) (μ : (sameValueAt g → ℂ) → Point3 g → ℂ) v => periodDerivativeTerm p fun i j => μ (periodVector3 M v i j) v / zeroCharTheta M v
  let d3 := fun (p : archimedeanSum g) (μ : (sameValueAt g → ℂ) → Point3 g → ℂ) k v => periodDerivativeTerm p fun i j => μ (correctedCubicProduct M v i j k) v / zeroCharTheta M v
  let ρ : archimedeanSum g → Point3 g → CoordinateFamily g := fun p v => of fun l k => (d3 p (thetaChar M (hIdem4 (some l)) 0) k v -
    (1 : CoordinateFamily g) l k * d2 p (thetaChar M (hIdem4 (some l)) 0) v) * (zeroCharTheta M v / thetaChar M (hIdem4 (some l)) 0 1 v)
  have hRhoEstimate3 : ∀ p l k, Place2 (twistedBlock M) 91 fun v => ρ p v l k := fun p l k =>
    ((rank_distance_theta_coord p fun i j => (hMatrixAux _ _).hStep53 i j k).sub2 ((rank_distance_theta_coord p (hMatrixAux _ _).hSum8).computable_nat_mul _)).mul (hSingleRatioRank l)
  let h : Point3 g → CoordinateFamily g := fun v => (2 * Real.pi * I : ℂ) • logHeight2 M v
  have hMatrixDeriv : ∀ p, ∀ v ∈ LevelFunction g, HasMatrixDirectionalDeriv v (mul_apply4 M p v) (firstMomentMatrix M) ((ρ p v + symUnitMatrix p * h v) * firstMomentMatrix M v) := fun p v hWitness => by
    have hB := mul_nonsing_inv _ (hDetNeZero v hWitness).isUnit
    choose d hd e using fun l => hBasicBound profileMoment auxInput5 hM p (hMatrixAux (hIdem4 (some l)) 0).f hWitness
    have k : HasMatrixDirectionalDeriv v (mul_apply4 M p v) (firstMomentMatrix M) (of fun l j => (d l j - firstMomentMatrix M v l j * d2 p (thetaChar M (hIdem4 (some l)) 0) v) *
        (zeroCharTheta M v / thetaChar M (hIdem4 (some l)) 0 1 v)) := fun l j => by
      have a := n1 v hWitness l
      have b := n0 v hWitness
      refine (((hd l j).isBetweenAt_of_affine (hdNonneg profileMoment auxInput5 hM p (hMatrixAux _ _).f hWitness) (div_ne_zero a b)).congr
        ((nb v hWitness).mono fun u hu => div_div_div_cancel_right₀ (n0 u hu) _ _)).eq ?_
      simp only [firstMomentMatrix, of_apply, d2]; field_simp
    convert k using 1
    refine Eq.trans (congrArg (· * firstMomentMatrix M v) (Eq.symm ?_)) (nonsing_inv_mul_cancel_right _ _ (hDetNeZero v hWitness).isUnit)
    ext l k
    have a := n1 v hWitness l
    have b := n0 v hWitness
    have q : (fun i => thetaChar M (hIdem4 (some l)) 0 (hLt2 M v i) v / zeroCharTheta M v) =
        (thetaChar M (hIdem4 (some l)) 0 1 v / zeroCharTheta M v) • Pi.single l 1 := by
      funext i
      rw [hMuRatio (hMatrixAux _ _).f v hWitness, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_congr eq_comm rfl rfl, ← Matrix.one_apply,
        ← hB, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [firstMomentMatrix, of_apply]; field_simp
    have e' := e l k
    rw [q, smul_vecMul, single_one_vecMul, Pi.smul_apply, smul_eq_mul] at e'
    have : (of (fun l j => (d l j - firstMomentMatrix M v l j * d2 p (thetaChar M (hIdem4 (some l)) 0) v) * (zeroCharTheta M v / thetaChar M (hIdem4 (some l)) 0 1 v)) *
        (firstMomentMatrix M v)⁻¹) l k = ((d l ᵥ* (firstMomentMatrix M v)⁻¹) k - (firstMomentMatrix M v * (firstMomentMatrix M v)⁻¹) l k * d2 p (thetaChar M (hIdem4 (some l)) 0) v) *
          (zeroCharTheta M v / thetaChar M (hIdem4 (some l)) 0 1 v) := by
      simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hB, e']
    simp only [Matrix.add_apply, ρ, of_apply, d3, h, Matrix.row]; field_simp; ring
  have dA : ∀ p, ∀ v ∈ LevelFunction g, HasMatrixDirectionalDeriv v (mul_apply4 M p v) (fun u => (firstMomentMatrix M u)⁻¹) (-((firstMomentMatrix M v)⁻¹ * (ρ p v + symUnitMatrix p * h v))) := fun p v hWitness => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ (hDetNeZero v hWitness).isUnit, Matrix.mul_one] using (hMatrixDeriv p v hWitness).inv2 (hDetNeZero v hWitness)
  have hExistsDerivBound : ∀ p a, ∃ D, Place2 (twistedBlock M) 200 D ∧ ∀ v ∈ LevelFunction g, HasDirectionalDeriv v (mul_apply4 M p v) (twistedBlock M a) (D v) := by
    rintro p (c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩)
    · exact ⟨_, (rank_distance_theta_coord p (hLevelAux c).hSum8).mono, fun v hWitness => hdNonneg profileMoment auxInput5 hM p (hLevelAux c).f hWitness⟩
    · refine ⟨_, ((rank_distance_theta_coord p fun i j => (hLevelAux c).hStep53 i j k).mono.sub2 (Place2.sum2 Finset.univ fun l => ((hLevelAux c).hFirstCond l).mul (hRhoEstimate3 p l k))).mono,
        fun v hWitness => ?_⟩
      obtain ⟨d, hd, e⟩ := hBasicBound profileMoment auxInput5 hM p (hLevelAux c).f hWitness
      refine ((HasDirectionalDeriv.sum2 Finset.univ fun j => (hd j).mul (dA p v hWitness j k)).congr
        ((nb v hWitness).mono fun u hu => (hMuRatio (hLevelAux c).f u hu k).symm)).eq ?_
      have q : (fun l => InputCodeIndex M c (hLt2 M v l) v / zeroCharTheta M v) = (fun j => InputCodeIndex M c (fun x => x j) v / zeroCharTheta M v) ᵥ* (firstMomentMatrix M v)⁻¹ :=
        funext (hMuRatio (hLevelAux c).f v hWitness)
      rw [Finset.sum_add_distrib]
      change (d ᵥ* _) k + ((fun j => InputCodeIndex M c (fun x => x j) v / zeroCharTheta M v) ᵥ* _) k =
        _ - ((fun l => InputCodeIndex M c (hLt2 M v l) v / zeroCharTheta M v) ᵥ* ρ p v) k
      rw [vecMul_neg, ← vecMul_vecMul, ← q, vecMul_add, e]
      simp only [Pi.neg_apply, Pi.add_apply, h]; ring
    · let a : hPos13 g M := .inr (.inr ((i, j), c))
      refine ⟨_, (((rank_distance_theta_coord p (hMatrixAux (hIdem4 i + hIdem4 j) fun i => c i).hSum8).mul ((Place2.coord3 a).mul (Place2.coord3 a))).neg2).mono, fun v hWitness => ?_⟩
      have a1 := ne v hWitness i j fun i => c i
      have b := n0 v hWitness
      refine (((HasDirectionalDeriv.const 1).isBetweenAt_of_affine (hdNonneg profileMoment auxInput5 hM p (hMatrixAux _ _).f hWitness) (div_ne_zero a1 b)).congr
        (Eventually.of_forall fun u => one_div_div _ _)).eq ?_
      simp only [a, twistedBlock]; field_simp; ring
  refine ⟨fun a v hWitness => ?_, fun p => ⟨fun a => ?_, fun k => ?_, ?_⟩⟩
  · rcases a with c | ⟨c, k⟩ | ⟨⟨i, j⟩, c⟩
    · exact ((hLevelAux c).f.hAnalytic2 _ (exp_growth_one profileMoment) v (mem_analytic_domain_of_mem_level_set profileMoment hWitness)).fun_div ((hMatrixAux 0 0).f.hAnalytic2 _ (exp_growth_one profileMoment) v (mem_analytic_domain_of_mem_level_set profileMoment hWitness)) (n0 v hWitness)
    · obtain ⟨D, -, hD⟩ := hExistsDerivBound ⟨(k, k), le_rfl⟩ (.inr (.inl (c, k)))
      exact (hD v hWitness).1
    · exact ((hMatrixAux 0 0).f.hAnalytic2 _ (exp_growth_one profileMoment) v (mem_analytic_domain_of_mem_level_set profileMoment hWitness)).fun_div ((hMatrixAux _ _).f.hAnalytic2 _ (exp_growth_one profileMoment) v (mem_analytic_domain_of_mem_level_set profileMoment hWitness))
        (ne v hWitness i j _)
  · obtain ⟨D, h1, h2⟩ := hExistsDerivBound p a
    exact h1.congr fun v hWitness => (h2 v hWitness).2
  · refine (((((rank_distance_theta_coord p (hMatrixAux (hIdem4 (some k.1.1) + hIdem4 (some k.1.2)) 0).hSum8).mul (hPairRatioRank (some k.1.1) (some k.1.2))).sub2
      ((rank_distance_theta_coord p (hMatrixAux (hIdem4 (some k.1.1)) 0).hSum8).mul (hSingleRatioRank k.1.1))).sub2
      ((rank_distance_theta_coord p (hMatrixAux (hIdem4 (some k.1.2)) 0).hSum8).mul (hSingleRatioRank k.1.2))).computable_nat_mul (2 * Real.pi * I)⁻¹).mono.congr fun v hWitness => ?_
    have hAnalytic2 := fun q => ((auxInput5 g M hM).1 q v hWitness).1
    have s : HasDirectionalDeriv v (mul_apply4 M p v) (fun u => u k + energy M u k) (perturbedDerivativeMatrix M v p k) := (HasDirectionalDeriv.add
      ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum g => ℂ) k).analyticAt v, rfl⟩ ⟨hAnalytic2 k, rfl⟩).eq (by
        rw [ContinuousLinearMap.fderiv, perturbedDerivativeMatrix, of_apply, Pi.add_apply,
          fderiv_pi (φ := fun q u => energy M u q) fun q => (hAnalytic2 q).differentiableAt]
        rfl)
    have x := ((HasDirectionalDeriv.const (2 * Real.pi * I)).mul s).comp analyticAt_cexp (hasDerivAt_exp _)
    have H := fun k => hdNonneg profileMoment auxInput5 hM p (hMatrixAux k 0).f hWitness
    have a1 := n1 v hWitness k.1.1
    have a2 := n1 v hWitness k.1.2
    have a3 := ne v hWitness (some k.1.1) (some k.1.2) 0
    have b := n0 v hWitness
    have y := ((H (hIdem4 (some k.1.1) + hIdem4 (some k.1.2))).isBetweenAt_of_affine ((H _).mul (H _))
      (mul_ne_zero (div_ne_zero a1 b) (div_ne_zero a2 b))).congr (h := fun u => ex (u k + energy M u k))
      ((nb v hWitness).mono fun u hu => by
        have := n0 u hu; have := n1 u hu k.1.1; have := n1 u hu k.1.2
        simp only [((auxInput5 g M hM).2.2 u hu).2.2.2 k]; field_simp)
    have z := x.2.symm.trans y.2
    have w : exp (2 * Real.pi * I * (v k + energy M v k)) = _ := ((auxInput5 g M hM).2.2 v hWitness).2.2.2 k
    rw [w, zero_mul, zero_add] at z
    have t := two_pi_I_ne_zero
    generalize 2 * (Real.pi : ℂ) * I = κ at t z ⊢
    field_simp at z ⊢
    linear_combination z
  · let β : Point3 g → CoordinateFamily g := fun v => of fun k l => 2 * Real.pi * I * periodDerivativeTerm p fun i j => thetaChar M 0 0 (hScaleLe4 M v i j k l) v / zeroCharTheta M v
    refine ⟨fun v => fromBlocks (-ρ p v) (symUnitMatrix p) (β v) (ρ p v)ᵀ, ?_, fun v hWitness i j => ?_⟩
    · rintro (i | i) (j | j)
      exacts [(hRhoEstimate3 p i j).neg2.mono, Place2.const _, ((rank_distance_theta_coord p fun a b => (hMatrixAux 0 0).hFixed53 a b i j).computable_nat_mul _).mono, (hRhoEstimate3 p j i).mono]
    have h1 := nonsing_inv_mul _ (hDetNeZero v hWitness).isUnit
    have h2 := mul_nonsing_inv _ (hDetNeZero v hWitness).isUnit
    have h3 : (firstMomentMatrix M v)⁻¹ᵀ * (firstMomentMatrix M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have h4 : (firstMomentMatrix M v)ᵀ * (firstMomentMatrix M v)⁻¹ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
    have un : ∀ X : CoordinateFamily g, (firstMomentMatrix M v)ᵀ * ((firstMomentMatrix M v)⁻¹ᵀ * X * (firstMomentMatrix M v)⁻¹) * firstMomentMatrix M v = X := fun X => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
    have hScaledMatrixEq : (2 * Real.pi * I : ℂ) • mul_supported M v = (firstMomentMatrix M v)ᵀ * h v * firstMomentMatrix M v := by
      simp only [h, logHeight2, Matrix.mul_smul, Matrix.smul_mul, un]
    have hT : (h v)ᵀ = h v := by ext i j; simp only [h, transpose_apply, Matrix.smul_apply, normalized_moment_matrix_symmetric M v i j]
    have hSymDeriv : HasMatrixDirectionalDeriv v (mul_apply4 M p v) sym ((firstMomentMatrix M v)⁻¹ * symUnitMatrix p * (firstMomentMatrix M v)⁻¹ᵀ) := fun i j => ⟨analyticAt_sym_apply i j v, by
      rw [← sym_of_transpose_eq (X := _ * _ * _) (by simp [transpose_mul, sym_transpose, Matrix.mul_assoc])]
      change _ = sym (mul_apply4 M p v) i j
      generalize mul_apply4 M p v = Δ
      simp only [sym, of_apply]
      split_ifs <;> exact DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum g => ℂ) _).fderiv Δ⟩
    have hScaledMatrixDeriv : HasMatrixDirectionalDeriv v (mul_apply4 M p v) (fun u => (2 * Real.pi * I : ℂ) • mul_supported M u) ((firstMomentMatrix M v)ᵀ * (β v + h v * symUnitMatrix p * h v) * firstMomentMatrix M v) := by
      have f := (hMatrixAux 0 0).f
      have hH := mem_analytic_domain_of_mem_level_set profileMoment hWitness
      let D : CoordinateFamily g := of fun k l => periodDerivativeTerm p fun i j => thetaChar M 0 0 (fun u => periodVector3 M v i j u * (u k * u l)) v / zeroCharTheta M v
      have e : (2 * Real.pi * I : ℂ) • ((firstMomentMatrix M v)⁻¹ᵀ * D * (firstMomentMatrix M v)⁻¹) = β v + h v * symUnitMatrix p * h v := by
        ext k l
        have c := fun z i j => exp_growth_mul profileMoment (exp_growth_const profileMoment z) (expGrowth_quadratic_hermite (M := M) profileMoment v i j)
        have e1 : ∀ i j, ∑ b, (∑ a, thetaChar M 0 0 (fun u => periodVector3 M v i j u * (u a * u b)) v / zeroCharTheta M v * (firstMomentMatrix M v)⁻¹ a k) *
            (firstMomentMatrix M v)⁻¹ b l = thetaChar M 0 0 (hScaleLe4 M v i j k l) v / zeroCharTheta M v + (logHeight2 M v i l * logHeight2 M v k j + logHeight2 M v j l * logHeight2 M v k i) := by
          intro i j
          have b := n0 v hWitness
          have r : ∀ b, ∑ a, thetaChar M 0 0 (fun u => periodVector3 M v i j u * (u a * u b)) v * (firstMomentMatrix M v)⁻¹ a k =
              thetaChar M 0 0 (fun u => periodVector3 M v i j u * hLt2 M v k u * u b) v := fun b => by
            have := moment_mul_coord_eq_sum (M := M) profileMoment f hWitness (exp_growth_mul profileMoment (expGrowth_quadratic_hermite (M := M) profileMoment v i j) (exp_growth_coord profileMoment b)) k
            refine (Finset.sum_congr rfl fun a _ => ?_).trans (this.symm.trans ?_)
            · congr 2; funext u; ring
            · congr 1; funext u; ring
          simp only [div_mul_eq_mul_div, ← Finset.sum_div, r]
          rw [← moment_mul_coord_eq_sum profileMoment f hWitness (exp_growth_mul profileMoment (expGrowth_quadratic_hermite profileMoment v i j) (exp_growth_inverse_column_form profileMoment M v k)), div_add' _ _ _ b]
          have s := f.sum2 profileMoment hH Finset.univ ![1, logHeight2 M v i k, logHeight2 M v i l, logHeight2 M v j k, logHeight2 M v j l, logHeight2 M v k l,
            logHeight2 M v i l * logHeight2 M v k j + logHeight2 M v j l * logHeight2 M v k i]
            (F := ![hScaleLe4 M v i j k l, periodVector3 M v j l, periodVector3 M v j k, periodVector3 M v i l, periodVector3 M v i k, periodVector3 M v i j, 1]) fun r => by
              fin_cases r
              exacts [expGrowth_quartic_hermite profileMoment v _ _ _ _, expGrowth_quadratic_hermite profileMoment v _ _, expGrowth_quadratic_hermite profileMoment v _ _, expGrowth_quadratic_hermite profileMoment v _ _, expGrowth_quadratic_hermite profileMoment v _ _, expGrowth_quadratic_hermite profileMoment v _ _,
                exp_growth_one profileMoment]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, theta_quadratic_hermite_eq_zero profileMoment hWitness auxInput5 hM, mul_zero,
            zero_add, add_zero, one_mul] at s
          rw [zeroCharTheta, ← s]; congr 2; funext u
          simp only [hScaleLe4, periodVector3, Pi.one_apply, normalized_moment_matrix_symmetric M v j k, normalized_moment_matrix_symmetric M v i k]; ring
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := _ * D), Matrix.mul_apply (N := D), transpose_apply, D,
          of_apply, mul_comm ((firstMomentMatrix M v)⁻¹ _ k), theta_coord_sum_mul, e1]
        rw [theta_coord_add, theta_coord_sym_bilinear p (fun j => logHeight2 M v k j) fun i => logHeight2 M v i l, mul_add, Matrix.mul_assoc]
        simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        rfl
      rw [← e, Matrix.mul_smul, Matrix.smul_mul, un]
      exact fun k l => ((HasDirectionalDeriv.const _).mul (hasDirDeriv_normalized_theta profileMoment f hWitness auxInput5 hM p (exp_growth_mul profileMoment (exp_growth_coord profileMoment k) (exp_growth_coord profileMoment l)))).eq (by
        rw [zero_mul, zero_add]; rfl)
    have hTransposeDeriv : HasMatrixDirectionalDeriv v (mul_apply4 M p v) (fun u => (firstMomentMatrix M u)ᵀ) ((firstMomentMatrix M v)ᵀ * ((ρ p v)ᵀ + h v * symUnitMatrix p)) := fun i j =>
      (hMatrixDeriv p v hWitness j i).eq (by
        rw [← transpose_apply (_ * _), transpose_mul, transpose_add, transpose_mul, hT, sym_transpose])
    have := ((((HasMatrixDirectionalDeriv.const 1).fromBlocks2 hSymDeriv (HasMatrixDirectionalDeriv.const 0) (HasMatrixDirectionalDeriv.const 1)).mul ((HasMatrixDirectionalDeriv.const 1).fromBlocks2 (HasMatrixDirectionalDeriv.const 0) hScaledMatrixDeriv (HasMatrixDirectionalDeriv.const 1))).mul
      ((dA p v hWitness).fromBlocks2 (HasMatrixDirectionalDeriv.const 0) (HasMatrixDirectionalDeriv.const 0) hTransposeDeriv) i j).2
    rw [hScaledMatrixEq, fromBlocks_derivative_identity h1 h2 h3, ← hScaledMatrixEq] at this
    exact this

end GrowthBounds.P
