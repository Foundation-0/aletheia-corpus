/- Reading edition
Studies a linear representation of a Lie algebra by rational matrices, proving bracket
compatibility, skew-adjointness, exponential lifts, commutation with period matrices and
adjoin membership criteria.
-/

import P.PureShimura.H.HodgeRepresentationLiftData
import P.PureShimura.A.AutomorphismComponentClosedness
import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.E.EntrywiseMatrixHeightBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SubmoduleModel
open Matrix Finset NormedSpace Filter Topology
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator IsReduced2 AdmissibleExtension ExponentVector)
open SubdataAndModularForms (hPolar queryKey neatCompatibleMonoid GaussianFiltrationData nearTwistedFixedPoint)
open SubdataAndModularForms.A
variable {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z A B : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {g h : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ}

variable (ρ) in
def rhoLinear : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℝ := Fintype.linearCombination ℝ fun k => realSquareMatrix (ρ k)
theorem rho_linear_apply : rhoCombination ρ x = rhoLinear ρ x := rfl
theorem realSquareMatrix_eq_cast (c : SquareMatrix m ℚ) : realSquareMatrix c = ratMatrixToRealHom c := rfl
theorem realSquareMatrix_sum_smul (x : Vec2 D.n ℚ) : realSquareMatrix (∑ k, x k • ρ k) = rhoCombination ρ (countable_algebraicClosure_rat x) :=
  (map_sum ratMatrixToRealHom _ _).trans (sum_congr rfl fun _ _ => (map_smul ratMatrixToRealHom _ _).trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm)
theorem productMultiplicity_single (k : Fin D.n) : rhoCombination ρ (Pi.single k 1) = realSquareMatrix (ρ k) := by simp [rho_linear_apply, rhoLinear]
theorem productMultiplicity_mem {W : Submodule ℝ (SquareMatrix m ℝ)} (h : ∀ k, realSquareMatrix (ρ k) ∈ W) (x) : rhoCombination ρ x ∈ W := sum_mem fun k _ => W.smul_mem _ (h k)
theorem one7 : Lift ρ ψ a 1 1 := ⟨by simp, by simp, by simp⟩
theorem mul24 (u : Lift ρ ψ a g A) (v : Lift ρ ψ a h B) : Lift ρ ψ a (g * h) (A * B) :=
  ⟨by rw [transpose_mul, mul_assoc Bᵀ, mul_assoc Bᵀ, ← mul_assoc _ A, u.1, ← mul_assoc, v.1], Commute.mul_left u.2.1 v.2.1,
    fun x => by rw [mul_assoc, v.2.2, ← mul_assoc, u.2.2, mulVec_mulVec, mul_assoc]⟩
theorem commute_of_mem_adjoin {R : Type} [CommRing R] {c α b : SquareMatrix m R} (h : c * α = α * c) (k : b ∈ Algebra.adjoin R {α}) : c * b = b * c :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute k h
theorem induction_of_connected {S : Set (SquareMatrix D.n ℝ)} (c : IsPreconnected S) (l : S ⊆ FrameworkConditions D) (o : 1 ∈ S) {O : Set (Vec2 D.n ℝ)} (hO : O ∈ 𝓝 0)
    {P : SquareMatrix D.n ℝ → Prop} (k : ∀ g ∈ S, ∀ x ∈ O, exp (ad D.L ℝ x) * g ∈ S → (P g ↔ P (exp (ad D.L ℝ x) * g))) (p : P 1) :
    ∀ g ∈ S, P g := fun g u => (c.induction₂ (fun g h => P g ↔ P h) (fun g u => by
  have i := (isAut_of_mem_component (l u)).1.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (f := (· * g⁻¹))
    (continuous_id.mul continuous_const) g 1 (mul_nonsing_inv g i)).eventually (controlled_approx_of_same_point hO))] with h v w
  obtain ⟨x, a, b⟩ := w (isAut_of_mem_component (mul_mem_component (l v) (inv_mem_component (l u)))).1
  obtain rfl : h = exp (ad D.L ℝ x) * g := by rw [b, nonsing_inv_mul_cancel_right _ _ i]
  exact k g u x a v) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) o u).1 p

variable (p : Pair D m ρ ψ a z t e)
include p
theorem productMultiplicity_ad (x y : Vec2 D.n ℝ) : rhoCombination ρ (ad D.L ℝ x *ᵥ y) = rhoCombination ρ x * rhoCombination ρ y - rhoCombination ρ y * rhoCombination ρ x := by
  have h : ∀ i j, realSquareMatrix (ρ i) * realSquareMatrix (ρ j) - realSquareMatrix (ρ j) * realSquareMatrix (ρ i) = ∑ k, (D.L.c i k j : ℝ) • realSquareMatrix (ρ k) := fun i j => by
    simpa only [realSquareMatrix_eq_cast, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg ratMatrixToRealHom (p.lie i j).1
  simp only [rhoCombination, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [← sum_sub_distrib, mul_comm (y _), ← smul_sub, h, smul_sum, smul_smul, ad, mulVec, dotProduct, Matrix.sum_apply,
    sum_mul, sum_smul]
  refine (sum_congr rfl fun k _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun i _ => sum_comm.trans
    (sum_congr rfl fun j _ => sum_congr rfl fun k _ => congrArg (· • _) (mul_right_comm _ _ _))))
theorem generators_skew_adjoint : ∀ s ∈ insert a (Set.range ρ), sᵀ * ψ + ψ * s = 0 := by
  rintro _ (rfl | ⟨k, rfl⟩)
  exacts [p.cm.2.2.1, (p.lie k k).2.1]
theorem transpose_mul_form_neg : (realSquareMatrix a)ᵀ * realSquareMatrix ψ = -(realSquareMatrix ψ * realSquareMatrix a) := eq_neg_of_add_eq_zero_left (by
  simpa only [map_add, map_mul, map_zero, ratMatrixToRealHom_transpose, realSquareMatrix_eq_cast] using congrArg ratMatrixToRealHom p.cm.2.2.1)
theorem transpose_mul_eq_neg2 (x : Vec2 D.n ℝ) : (rhoCombination ρ x)ᵀ * realSquareMatrix ψ = -(realSquareMatrix ψ * rhoCombination ρ x) := by
  simp only [rhoCombination, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg]
  exact sum_congr rfl fun k _ => congrArg _ (eq_neg_of_add_eq_zero_left (by
    simpa only [map_add, map_mul, map_zero, ratMatrixToRealHom_transpose, realSquareMatrix_eq_cast] using congrArg ratMatrixToRealHom (p.lie k k).2.1))
theorem commute_productMultiplicity_a (x : Vec2 D.n ℝ) : Commute (rhoCombination ρ x) (realSquareMatrix a) := Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm ratMatrixToRealHom) _
theorem isUnit_form : IsUnit (realSquareMatrix ψ) := ((isUnit_iff_isUnit_det ψ).2 p.cm.2.1.isUnit).map ratMatrixToRealHom
theorem inv_mul_and_det (u : Lift ρ ψ a g A) : A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧ |A⁻¹.det| = 1 := by
  have d := congrArg det u.1
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ ((isUnit_iff_isUnit_det _).1 (isUnit_form p)).ne_zero] at d
  have i := (left_ne_zero_of_mul_eq_one d).isUnit
  exact ⟨nonsing_inv_mul A i, mul_nonsing_inv A i, by rcases mul_self_eq_one_iff.1 d with h | h <;> simp [h]⟩
theorem commute_doubledPeriodMatrix {c : SquareMatrix m ℝ} (u : Commute c (realSquareMatrix a)) (v : Commute c (rhoCombination ρ y)) : Commute c (doubledPeriodMatrix ρ z y) :=
  (v.smul_right _).add_right (commute_of_mem_adjoin u p.cm.2.2.2.2.2.1)
theorem lift_mul_doubledPeriodMatrix (u : Lift ρ ψ a g A) (y : Vec2 D.n ℝ) : A * doubledPeriodMatrix ρ z y = doubledPeriodMatrix ρ z (g *ᵥ y) * A := by
  simp only [doubledPeriodMatrix, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, u.2.2, commute_of_mem_adjoin u.2.1 p.cm.2.2.2.2.2.1]
theorem lift_exp_ad (x : Vec2 D.n ℝ) : Lift ρ ψ a (exp (ad D.L ℝ x)) (exp (rhoCombination ρ x)) := by
  have i := L.exp_mul_exp_neg (rhoCombination ρ x)
  refine ⟨?_, (commute_productMultiplicity_a p x).exp_left, fun v => ?_⟩
  · rw [← exp_transpose, show (rhoCombination ρ x)ᵀ = realSquareMatrix ψ * -rhoCombination ρ x * (realSquareMatrix ψ)⁻¹ by
      rw [mul_neg, ← transpose_mul_eq_neg2 p, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_form p))], Matrix.exp_conj _ _ (isUnit_form p),
      nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_form p)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  have : exp (-rhoCombination ρ x) * rhoCombination ρ (exp ((1 : ℝ) • ad D.L ℝ x) *ᵥ v) * exp (rhoCombination ρ x) = rhoCombination ρ (exp ((0 : ℝ) • ad D.L ℝ x) *ᵥ v) := by
    open scoped Matrix.Norms.Operator in
    exact L.ode_mem_invariant (rhoCombination ρ x) (φ := fun s : ℝ => rhoCombination ρ (exp (s • ad D.L ℝ x) *ᵥ v)) fun s => ((LinearMap.toContinuousLinearMap
      (rhoLinear ρ ∘ₗ (mulVecBilin ℝ ℝ).flip v)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' (ad D.L ℝ x) s)).congr_deriv
        ((congrArg (rhoCombination ρ) (mulVec_mulVec v (ad D.L ℝ x) (exp (s • ad D.L ℝ x))).symm).trans (productMultiplicity_ad p x _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [← this, ← mul_assoc, ← mul_assoc, i, one_mul]
theorem exists_lift11 : ∀ h ∈ FrameworkConditions D, ∃ A, Lift ρ ψ a h A := induction_of_connected isPreconnected_connectedComponentIn subset_rfl one_mem_component univ_mem
  (fun g _ x _ _ => ⟨fun ⟨_, u⟩ => ⟨_, mul24 (lift_exp_ad p x) u⟩, fun ⟨_, u⟩ => ⟨_, by
    simpa only [← mul_assoc, L.ad_neg, mul_eq_one_comm.1 (L.exp_mul_exp_neg (ad D.L ℝ x)), one_mul] using mul24 (lift_exp_ad p (-x)) u⟩⟩) ⟨1, one7⟩
variable (ρ z) in
omit p in
abbrev expPeriod (y : Vec2 D.n ℝ) : SquareMatrix m ℝ := exp ((Real.pi / 2) • doubledPeriodMatrix ρ z y)
theorem posDef_condition_transfer (hy : y ∈ D.X) (k : IsPositiveDefiniteAt ρ ψ z y) (hx : x ∈ D.X) : IsPositiveDefiniteAt ρ ψ z x := by
  obtain ⟨v, -, rfl, -⟩ := exists_nonzero_coeff hx hy
  have u := lift_exp_ad p v
  obtain ⟨i, j, -⟩ := inv_mul_and_det p u
  generalize exp (rhoCombination ρ v) = A at u i j
  have := PosDef.conjTranspose_mul_mul_same (B := A) (show (realSquareMatrix ψ * expPeriod ρ z _).PosDef from k)
    (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j))
  rwa [expPeriod, ← mul_one (doubledPeriodMatrix ρ z _), ← j, ← mul_assoc (doubledPeriodMatrix ρ z _), ← lift_mul_doubledPeriodMatrix p u, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _
    (.of_mul_eq_one _ j), conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc, u.1, mul_assoc, i,
    mul_one] at this
theorem commute_copyTailWeight {c : SquareMatrix m ℝ} (u : Commute c (realSquareMatrix a)) (v : Commute c (rhoCombination ρ y)) : Commute c (expPeriod ρ z y) :=
  ((commute_doubledPeriodMatrix p u v).smul_right _).exp_right
theorem productMultiplicity_mul_copyTailWeight (hy : y ∈ D.X) (v : Vec2 D.n ℝ) : rhoCombination ρ v * expPeriod ρ z y = expPeriod ρ z y * rhoCombination ρ (L.twistMatrix D.L y *ᵥ v) := by
  have c : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = -(ad D.L ℝ y *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', (L.mem_periods_of_mem_domain hy).1, neg_mulVec]
  have b : ∀ u, (Real.pi / 2) • doubledPeriodMatrix ρ z y * rhoLinear ρ u - rhoLinear ρ u * (Real.pi / 2) • doubledPeriodMatrix ρ z y = Real.pi • rhoLinear ρ (ad D.L ℝ y *ᵥ u) := fun u => by
    simp only [← rho_linear_apply, doubledPeriodMatrix, productMultiplicity_ad p, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, commute_of_mem_adjoin (commute_productMultiplicity_a p u) p.cm.2.2.2.2.2.1]
    module
  let φ := fun s : ℝ => rhoLinear ρ v + (1 + Real.cos (Real.pi * s)) • rhoLinear ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) -
    Real.sin (Real.pi * s) • rhoLinear ρ (ad D.L ℝ y *ᵥ v)
  have d : ∀ s, (-Real.sin (Real.pi * s) * (Real.pi * 1)) • rhoLinear ρ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v) - (Real.cos (Real.pi * s) *
      (Real.pi * 1)) • rhoLinear ρ (ad D.L ℝ y *ᵥ v) = (Real.pi / 2) • doubledPeriodMatrix ρ z y * φ s - φ s * (Real.pi / 2) • doubledPeriodMatrix ρ z y := fun s => by
    simp only [φ]
    rw [← map_smul _ (1 + _), ← map_smul _ (Real.sin _), ← map_add, ← map_sub (rhoLinear ρ) (v + _), b]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, c, map_add, map_sub, map_smul, map_neg]
    module
  have : exp (-((Real.pi / 2) • doubledPeriodMatrix ρ z y)) * φ 1 * exp ((Real.pi / 2) • doubledPeriodMatrix ρ z y) = φ 0 := by
    open scoped Matrix.Norms.Operator in
    exact L.ode_mem_invariant _ fun s => ((((((hasDerivAt_id s).const_mul Real.pi).cos.const_add 1).smul_const _).const_add _).fun_sub
      (((hasDerivAt_id s).const_mul Real.pi).sin.smul_const _)).congr_deriv (d s)
  simp only [φ, mul_one, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, add_neg_cancel, zero_smul, add_zero,
    sub_zero, one_add_one_eq_two] at this
  rw [L.twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, rho_linear_apply, rho_linear_apply, map_add, map_smul, ← this,
    ← mul_assoc, ← mul_assoc, L.exp_mul_exp_neg, one_mul]
theorem copyTailWeight_mem_adjoin : expPeriod ρ z y ∈ Algebra.adjoin ℝ (ratMatrixToRealHom '' insert a (Set.range ρ)) := by
  have k : ratMatrixToRealHom '' insert a (Set.range ρ) ⊆ Algebra.adjoin ℝ (ratMatrixToRealHom '' insert a (Set.range ρ)) := Algebra.subset_adjoin
  generalize Algebra.adjoin ℝ (ratMatrixToRealHom '' insert a (Set.range ρ)) = S at k
  exact exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional (S.smul_mem (add_mem (S.smul_mem
    (productMultiplicity_mem (W := S.toSubmodule) (fun i => k ⟨_, .inr ⟨i, rfl⟩, rfl⟩) y) _)
    (Algebra.adjoin_le (S := S) (Set.singleton_subset_iff.2 (k ⟨_, .inl rfl, rfl⟩)) p.cm.2.2.2.2.2.1)) _)
variable (k : IsPositiveDefiniteAt ρ ψ z y) (s : ∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a})
include k s
theorem invariant_subspace_trivial (W : Submodule ℚ (Vec2 m ℚ)) (u : ∀ v ∈ W, a *ᵥ v ∈ W) (v : ∀ i, ∀ v ∈ W, ρ i *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  eq_bot_or_eq_top2 (generators_skew_adjoint p) p.cm.1 (copyTailWeight_mem_adjoin p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) W
    (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 v⟩)
theorem mem_adjoin_of_commute_a (h : A * realSquareMatrix a = realSquareMatrix a * A) : A ∈ Algebra.adjoin ℝ (ratMatrixToRealHom '' insert a (Set.range ρ)) :=
  mem_adjoin_of_commute (generators_skew_adjoint p) p.cm.1 (copyTailWeight_mem_adjoin p) k p.cm.2.2.2.1 (fun c h => s c (h _ (.inl rfl)) fun i => h _ (.inr ⟨i, rfl⟩)) h
omit p k in
theorem mem_adjoin_a_of_commute_all (u : A * realSquareMatrix a = realSquareMatrix a * A) (v : ∀ x, A * rhoCombination ρ x = rhoCombination ρ x * A) : A ∈ Algebra.adjoin ℝ {realSquareMatrix a} :=
  mem_of_rational_intertwiners (W := (Algebra.adjoin ℝ {realSquareMatrix a}).toSubmodule) (S := (fun b => (b, b)) '' insert a (Set.range ρ)) (fun c h =>
    Algebra.adjoin_le (S := ((Algebra.adjoin ℝ {realSquareMatrix a}).restrictScalars ℚ).comap ratMatrixToRealHom) (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℝ _)) (s c (h _ ⟨_, .inl rfl, rfl⟩) fun i => h _ ⟨_, .inr ⟨i, rfl⟩, rfl⟩))
    (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨u, Set.forall_mem_range.2 fun i => by simpa only [productMultiplicity_single, realSquareMatrix_eq_cast] using v (Pi.single i 1)⟩))

end PureShimura2.ModularFunctionBounds.SubmoduleModel
