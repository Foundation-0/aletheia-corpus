/- Reading edition
Builds a calculus of analytic functions with prescribed directional derivatives, including
matrix products, blocks and inverses. It applies this to normalized theta functionals with
Hermite-type integrands to show they form combination systems.
-/

import P.AdditionalResults.H.HermiteMomentGrowthBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ}

theorem sym_apply_comm (v : Point3 g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_transpose (v : Point3 g) : (sym v)ᵀ = sym v := by ext i j; exact sym_apply_comm v i j
theorem sym_of_transpose_eq {X : CoordinateFamily g} (h : Xᵀ = X) : sym (upperTriangularCoords X) = X := by
  ext i j; simp only [sym, upperTriangularCoords, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem analyticAt_sym_apply (i j : Fin g) (v : Point3 g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum g => ℂ) _).analyticAt v

def HasDirectionalDeriv (v Δ : Point3 g) (f : Point3 g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace HasDirectionalDeriv
variable {v Δ : Point3 g} {f h : Point3 g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : HasDirectionalDeriv v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : HasDirectionalDeriv v Δ f f') (e : f' = h') : HasDirectionalDeriv v Δ f h' := e ▸ a
theorem congr (a : HasDirectionalDeriv v Δ f f') (e : f =ᶠ[𝓝 v] h) : HasDirectionalDeriv v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : HasDirectionalDeriv v Δ f f') (b : HasDirectionalDeriv v Δ h h') : HasDirectionalDeriv v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : HasDirectionalDeriv v Δ f f') (b : HasDirectionalDeriv v Δ h h') : HasDirectionalDeriv v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem sum2 {ι : Type} (s : Finset ι) {F : ι → Point3 g → ℂ} {F' : ι → ℂ} (a : ∀ i, HasDirectionalDeriv v Δ (F i) (F' i)) :
    HasDirectionalDeriv v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : HasDirectionalDeriv v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    HasDirectionalDeriv v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem isBetweenAt_of_affine (a : HasDirectionalDeriv v Δ f f') (b : HasDirectionalDeriv v Δ h h') (n : h v ≠ 0) :
    HasDirectionalDeriv v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end HasDirectionalDeriv
def HasMatrixDirectionalDeriv {m n : Type} (v Δ : Point3 g) (F : Point3 g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, HasDirectionalDeriv v Δ (fun u => F u i j) (F' i j)
theorem HasMatrixDirectionalDeriv.mul {m n k : Type} [Fintype n] {v Δ : Point3 g} {F : Point3 g → Matrix m n ℂ} {H : Point3 g → Matrix n k ℂ} {F' H'}
    (a : HasMatrixDirectionalDeriv v Δ F F') (b : HasMatrixDirectionalDeriv v Δ H H') : HasMatrixDirectionalDeriv v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (HasDirectionalDeriv.sum2 _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem HasMatrixDirectionalDeriv.const {m n : Type} {v Δ : Point3 g} (A : Matrix m n ℂ) : HasMatrixDirectionalDeriv v Δ (fun _ => A) 0 := fun _ _ => HasDirectionalDeriv.const _
theorem HasMatrixDirectionalDeriv.fromBlocks2 {v Δ : Point3 g} {A B C D : Point3 g → CoordinateFamily g} {A' B' C' D'} (a : HasMatrixDirectionalDeriv v Δ A A') (b : HasMatrixDirectionalDeriv v Δ B B') (c : HasMatrixDirectionalDeriv v Δ C C')
    (d : HasMatrixDirectionalDeriv v Δ D D') : HasMatrixDirectionalDeriv v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem analyticAt_det_of_entries {n : Type} [Fintype n] [DecidableEq n] {v : Point3 g} {F : Point3 g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem inv_apply_eq_det_updateRow {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem HasMatrixDirectionalDeriv.inv2 {v Δ : Point3 g} {B : Point3 g → CoordinateFamily g} {B'} (b : HasMatrixDirectionalDeriv v Δ B B') (n : (B v).det ≠ 0) :
    HasMatrixDirectionalDeriv v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := analyticAt_det_of_entries fun i j => (b i j).1
  have a : HasMatrixDirectionalDeriv v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (analyticAt_det_of_entries (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (inv_apply_eq_det_updateRow (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : CoordinateFamily g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : CoordinateFamily g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (HasDirectionalDeriv.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem fromBlocks_derivative_identity {τ A B A' B' h E ρ ρ' β : CoordinateFamily g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : MatrixFamily g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : MatrixFamily g ℂ) + (fromBlocks 1 τ 0 1 : MatrixFamily g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : MatrixFamily g ℂ)) * (fromBlocks A 0 0 B' : MatrixFamily g ℂ) +
      (fromBlocks 1 τ 0 1 : MatrixFamily g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : MatrixFamily g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : MatrixFamily g ℂ) =
    (fromBlocks 1 τ 0 1 : MatrixFamily g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : MatrixFamily g ℂ) * (fromBlocks A 0 0 B' : MatrixFamily g ℂ) *
      (fromBlocks (-ρ) E β ρ' : MatrixFamily g ℂ) := by
  have hBALeftInv : ∀ X : CoordinateFamily g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hABPrimeInv : ∀ X : CoordinateFamily g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, hBALeftInv, hABPrimeInv, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure GrowthControlledFamily (M : ℕ) (μ : (sameValueAt g → ℂ) → Point3 g → ℂ) : Prop where
  f : HeatEquationFunctional μ
  hFirstCond : ∀ i, Place2 (twistedBlock M) 1 fun v => μ (hLt2 M v i) v / zeroCharTheta M v
  hSum8 : ∀ i j, Place2 (twistedBlock M) 90 fun v => μ (periodVector3 M v i j) v / zeroCharTheta M v
  hStep53 : ∀ i j k, Place2 (twistedBlock M) 90 fun v => μ (correctedCubicProduct M v i j k) v / zeroCharTheta M v
  hFixed53 : ∀ i j k l, Place2 (twistedBlock M) 90 fun v => μ (hScaleLe4 M v i j k l) v / zeroCharTheta M v
section
variable (profileMoment : ThetaAnalyticFoundations)
include profileMoment
theorem expGrowth_quadratic_hermite (v : Point3 g) (i j : Fin g) : HasExpGrowthOnReals (periodVector3 M v i j) :=
  exp_growth_sub profileMoment (exp_growth_mul profileMoment (exp_growth_inverse_column_form profileMoment M v i) (exp_growth_inverse_column_form profileMoment M v j)) (exp_growth_const profileMoment _)
theorem expGrowth_cubic_hermite (v : Point3 g) (i j k : Fin g) : HasExpGrowthOnReals (correctedCubicProduct M v i j k) :=
  have c := fun z i => exp_growth_mul profileMoment (exp_growth_const profileMoment z) (exp_growth_inverse_column_form profileMoment M v i)
  exp_growth_sub profileMoment (exp_growth_mul profileMoment (exp_growth_mul profileMoment (exp_growth_inverse_column_form profileMoment M v i) (exp_growth_inverse_column_form profileMoment M v j)) (exp_growth_inverse_column_form profileMoment M v k))
    (exp_growth_add profileMoment (exp_growth_add profileMoment (c _ _) (c _ _)) (c _ _))
theorem expGrowth_quartic_hermite (v : Point3 g) (i j k l : Fin g) : HasExpGrowthOnReals (hScaleLe4 M v i j k l) :=
  have c := fun z i j => exp_growth_mul profileMoment (exp_growth_const profileMoment z) (expGrowth_quadratic_hermite (M := M) profileMoment v i j)
  exp_growth_sub profileMoment (exp_growth_sub profileMoment (exp_growth_mul profileMoment (expGrowth_quadratic_hermite profileMoment v i j) (expGrowth_quadratic_hermite profileMoment v k l))
    (exp_growth_add profileMoment (exp_growth_add profileMoment (exp_growth_add profileMoment (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (exp_growth_const profileMoment _)
theorem combinationSystem_of_characteristic (aevalTower_aeval_scaled : GrowthStatement) (hM : BoxInputIndex g M) (c : LayeredIndex g M) : GrowthControlledFamily M (InputCodeIndex M c) :=
  ⟨theta_moment_properties profileMoment M c, fun i => Place2.coord3 (φ := twistedBlock M) (.inr (.inl (c, i))), fun i j => (aevalTower_aeval_scaled g M hM c i j i i).1,
    fun i j k => (aevalTower_aeval_scaled g M hM c i j k i).2.1, fun i j k l => (aevalTower_aeval_scaled g M hM c i j k l).2.2⟩
theorem combinationSystem_of_theta_shift (thetaDecomposition_holds : ThetaDecomposition2) (aevalTower_aeval_scaled : GrowthStatement) (hM : BoxInputIndex g M) (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) : GrowthControlledFamily M (thetaChar M k c) := by
  obtain ⟨z, -, hz⟩ := thetaDecomposition_holds g M k c hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2
  have t : ∀ {b} {F : Point3 g → sameValueAt g → ℂ}, (∀ v, HasExpGrowthOnReals (F v)) → (∀ d, Place2 (twistedBlock M) b fun v => InputCodeIndex M d (F v) v / zeroCharTheta M v) →
      Place2 (twistedBlock M) b fun v => thetaChar M k c (F v) v / zeroCharTheta M v := fun h1 h2 =>
    (Place2.sum2 Finset.univ fun d => (h2 d).computable_nat_mul (z d)).congr fun v hWitness => by
      rw [hz _ (h1 v) v (mem_analytic_domain_of_mem_level_set profileMoment hWitness), Finset.sum_div]; simp only [mul_div_assoc]
  have J := combinationSystem_of_characteristic profileMoment aevalTower_aeval_scaled hM
  exact ⟨indexed_moment_properties profileMoment hM k c, fun i => t (fun v => exp_growth_inverse_column_form profileMoment M v i) fun d => (J d).hFirstCond i,
    fun i j => t (fun v => expGrowth_quadratic_hermite profileMoment v i j) fun d => (J d).hSum8 i j,
    fun i j k => t (fun v => expGrowth_cubic_hermite profileMoment v i j k) fun d => (J d).hStep53 i j k,
    fun i j k l => t (fun v => expGrowth_quartic_hermite profileMoment v i j k l) fun d => (J d).hFixed53 i j k l⟩

variable {μ : (sameValueAt g → ℂ) → Point3 g → ℂ} (f : HeatEquationFunctional μ) {v : Point3 g} (hWitness : v ∈ LevelFunction g)
include f hWitness
theorem moment_mul_coord_eq_sum {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) (k : Fin g) :
    μ (fun u => F u * hLt2 M v k u) v = ∑ j, μ (fun u => F u * u j) v * (firstMomentMatrix M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hWitness) _ _ fun j => exp_growth_mul profileMoment hF (exp_growth_coord profileMoment j)]
  congr 1; funext u
  simp only [hLt2, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem theta_quadratic_hermite_eq_zero (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (i j : Fin g) : thetaChar M 0 0 (periodVector3 M v i j) v = 0 := by
  have := (indexed_moment_properties profileMoment hM 0 0).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hWitness) Finset.univ ![1 / 4, -1 / 4]
    fun r => expGrowth_hermitePoly (M := M) profileMoment (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [theta_second_hermite_eq_zero profileMoment auxInput5 hM _ hWitness, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, hVanish13, linearForm_eq_sum_coords, quadEval, periodVector3, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, normalized_moment_matrix_symmetric M v i j]; ring
theorem hasDirDeriv_normalized_theta (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (p : archimedeanSum g) {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) :
    HasDirectionalDeriv v (mul_apply4 M p v) (fun u => μ F u / zeroCharTheta M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => periodVector3 M v q.1 q.2 u * F u) v / zeroCharTheta M v)) := by
  have hH := mem_analytic_domain_of_mem_level_set profileMoment hWitness
  have e : ∀ u : sameValueAt g, u ⬝ᵥ sym (mul_apply4 M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * periodVector3 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * logHeight2 M v q.1 q.2 := fun u => by
    rw [mul_apply4, sym_of_transpose_eq (by simp [transpose_mul, sym_transpose, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, periodVector3, hLt2]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, HeatEquationFunctional μ → ∀ {F}, HasExpGrowthOnReals F → HasDirectionalDeriv v (mul_apply4 M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => periodVector3 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * logHeight2 M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.hAnalytic2 F hF v hH, by
      have t := fun q : Fin g × Fin g => exp_growth_mul profileMoment (expGrowth_quadratic_hermite (M := M) profileMoment v q.1 q.2) hF
      rw [f.fderivEq F hF v hH, ← f.sum2 profileMoment hH _ _ t, ← f.computable_nat_mul _ F,
        ← f.add' hH (exp_growth_sum profileMoment _ fun q => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (t q)) (exp_growth_mul profileMoment (exp_growth_const profileMoment _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : zeroCharTheta M v ≠ 0 := theta_char_ne_zero auxInput5 hM hWitness 0
  refine ((d f hF).isBetweenAt_of_affine (d (indexed_moment_properties profileMoment hM 0 0) (exp_growth_one profileMoment)) h0).eq ?_
  have z := theta_quadratic_hermite_eq_zero profileMoment hWitness auxInput5 hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / zeroCharTheta M v - _ * (_ * (_ * (_ * zeroCharTheta M v))) / zeroCharTheta M v = _
  change _ - _ / zeroCharTheta M v * _ / _ = _
  field_simp; ring
end

end GrowthBounds.P
