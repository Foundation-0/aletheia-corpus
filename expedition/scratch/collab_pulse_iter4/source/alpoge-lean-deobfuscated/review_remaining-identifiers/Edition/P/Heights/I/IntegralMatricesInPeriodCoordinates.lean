/- Reading edition
Identifies lattice-preserving rational endomorphisms with integral matrices and transfers
complex linearity and quadratic bounds to period coordinates and symplectic pairings.
-/

import P.AdditionalResults.S.SiegelPeriodDescentAndProfiniteLifts
import P.AdditionalResults.L.LiftingComplexAutomorphismsToAlgebraicClosure
import P.AdditionalResults.B.BoundedGeneratorsAndSymplecticForms
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.AdditionalResults.L.LevelFourThetaParametrization
import P.AdditionalResults.S.SymplecticPairsAndPeriodMatrices
import P.AdditionalResults.C.ComplexLinearityOnRationalPeriods
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights2.P.PeriodEndomorphisms
open Matrix Torsion5 Transcendence.K Jacobian2 TorsionPoints2.P.SymplecticLift
open TorsionPoints2 (intMatrixCast4 int_matrix_cast_mul domainActionMatrix_add)
open Siegel2 (SymplecticIndex siegelProof periodGraphQuotient extendModuli)
open AbelianVarietyArithmetic (AlgNumbers)
variable {h : ℕ} {W : Siegel2.CoordinateFamily h}

theorem hvInj {e : AlgNumbers →+* ℂ} {ε θ c} (hFinMod : ArithmeticThetaValues e W c ε θ) {a b : RatCharSpace (Fin h)} (q : levelThetaCoord 4 ε θ a = levelThetaCoord 4 ε θ b) :
    a - b ∈ intLattice (Fin h) := by
  have v : ∀ a, Transcendence.K.scaledTranslatedThetaChar 4 W (withTensor a) = c • (e ∘ levelThetaCoord 4 ε θ a) := fun a => by
    rw [← ThetaArithmetic.T.LevelFourTheta.rational_theta_coords_eq_complex]
    funext i
    simp only [levelThetaCoord, hFinMod.exceptionRateNNReal, ← hFinMod.ex, map_mul, Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  obtain ⟨l, hl⟩ := ThetaArithmetic.T.LevelFourTheta.inj hFinMod.sg (a := withTensor a) (a' := withTensor b) (c := 1) (by rw [one_smul, v, v, q])
  refine RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ?_⟩
  rw [← add_sub_cancel_left (withTensor b) (localShiftPoint l), ← hl]
  ext <;> simp [withTensor]

theorem nsmul_mem_lattice_of_dvd {N N' : ℕ} (d : N ∣ N') {a : RatCharSpace (Fin h)} (ha : N • a ∈ intLattice (Fin h)) : N' • a ∈ intLattice (Fin h) := by
  obtain ⟨m, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha m

theorem overHomOfComp {e : AlgNumbers →+* ℂ} {ε θ c} (hFinMod : ArithmeticThetaValues e W c ε θ) (k : IntermediateField ℚ AlgNumbers)
    (H : ∀ (s : AlgNumbers ≃ₐ[k] AlgNumbers) (N : ℕ), N ≠ 0 → ∃ U, ThetaArithmetic.IsCompatibleTorsionAction ε θ s (32 * N) U ∧
      ∀ a, N • a ∈ intLattice (Fin h) → s ∘ levelThetaCoord 4 ε θ a = levelThetaCoord 4 ε θ (U a)) : TorsionPoints2.Over (k.map e.toRatAlgHom) W := by
  refine ⟨hFinMod.sg, fun σ hσ => ?_⟩
  choose! U hU using H (TorsionPoints2.P.IsEmbeddingCompatible.g e (k := k.map e.toRatAlgHom) (fun x => ⟨x, x.2, rfl⟩)
    ⟨σ, (mem_fixingSubgroup_iff (RingAut ℂ)).2 hσ⟩)
  have d : ∀ N : ℕ, N ∣ 32 * N := fun N => dvd_mul_left N 32
  obtain ⟨u, mk, -⟩ := exists_positivePowerValues_lift hFinMod (σ := σ) (fun x => TorsionPoints2.P.IsEmbeddingCompatible.embed_lift_eq e σ x) U
    (fun N n => ⟨(hU N n).1.1, fun a ha => ⟨((hU N n).1.2 a (nsmul_mem_lattice_of_dvd (d N) ha)).1,
      fun b hb => ((hU N n).1.2 a (nsmul_mem_lattice_of_dvd (d N) ha)).2 b (nsmul_mem_lattice_of_dvd (d N) hb)⟩⟩)
    fun N N' n' hDvd a ha => hvInj hFinMod (((hU N (ne_zero_of_dvd_ne_zero n' hDvd)).2 a ha).symm.trans ((hU N' n').2 a (nsmul_mem_lattice_of_dvd hDvd ha)))
  refine ⟨W, u, 1, mk, ?_⟩
  have o : Siegel2.intToRat (1 : Siegel2.SubFamily h).1 = 1 := by
    ext i l
    simp [Siegel2.intToRat, one_apply]
  rw [(Siegel2.gram_bounds h).1, o]
  exact ((Siegel2.gram_bounds h).2.2.1 W).1

def realPeriodCoords (y : SymplecticIndex h → ℝ) : V (Fin h) := (-(y ∘ .inr), y ∘ .inl)
theorem real_period_coords_surjective (a : V (Fin h)) : ∃ y, realPeriodCoords y = a := ⟨Sum.elim a.2 (-a.1), by ext <;> simp [realPeriodCoords]⟩
theorem period_eq_matrix_mulVec (W : Siegel2.CoordinateFamily h) (y : SymplecticIndex h → ℝ) : remaining_condition W (realPeriodCoords y) = periodGraphQuotient W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [remaining_condition, realPeriodCoords, periodGraphQuotient, Transcendence.K.hcLe2, mulVec, dotProduct, one_apply, add_comm]
theorem sym_eq_neg_j_pairing (x y : SymplecticIndex h → ℝ) : sym (realPeriodCoords x) (realPeriodCoords y) = x ⬝ᵥ intMatrixCast4 ℝ (-J (Fin h) ℤ) *ᵥ y := by
  simp [sym, realPeriodCoords, J, dotProduct, mulVec, one_apply, add_comm]
theorem period_matrix_real_injective (s : W ∈ siegelProof h) : Function.Injective fun x : SymplecticIndex h → ℝ => periodGraphQuotient W *ᵥ fun i => (x i : ℂ) := fun x y e => by
  have := ThetaArithmetic.T.period_map_injective s ((period_eq_matrix_mulVec W x).trans (e.trans (period_eq_matrix_mulVec W y).symm))
  ext (i | i)
  exacts [congrFun (congrArg Prod.snd this) i, neg_injective (congrFun (congrArg Prod.fst this) i)]
theorem period_matrix_mul_inclusion : periodGraphQuotient W * (fromRows 1 0 : Matrix (SymplecticIndex h) (Fin h) ℝ).map Complex.ofReal = 1 := by
  ext i l
  simp [periodGraphQuotient, mul_apply, one_apply, apply_ite Complex.ofReal]

def integralMatrixAction (b : Siegel2.MatrixFamily h ℤ) : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h) := co.toLinearMap ∘ₗ (intMatrixCast4 ℚ b).mulVecLin ∘ₗ co.symm.toLinearMap
theorem integral_matrix_action_on_coords (b : Siegel2.MatrixFamily h ℤ) (y : SymplecticIndex h → ℚ) : integralMatrixAction b (co y) = co (intMatrixCast4 ℚ b *ᵥ y) := by simp [integralMatrixAction]
def integralMatrixActionHom : Siegel2.MatrixFamily h ℤ →+ (RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h)) := .mk' integralMatrixAction fun a b => LinearMap.ext fun v => by
  obtain ⟨y, rfl⟩ := co.surjective v
  rw [LinearMap.add_apply, integral_matrix_action_on_coords, integral_matrix_action_on_coords, integral_matrix_action_on_coords, domainActionMatrix_add, add_mulVec, map_add]
theorem integral_matrix_preserves_lattice (b : Siegel2.MatrixFamily h ℤ) : ∀ l ∈ intLattice (Fin h), integralMatrixAction b l ∈ intLattice (Fin h) := fun l m => by
  obtain ⟨y, rfl⟩ := co.surjective l
  obtain ⟨z, rfl⟩ := coordSwap_mem_lattice_iff.1 m
  rw [integral_matrix_action_on_coords]
  exact coordSwap_mem_lattice_iff.2 ⟨b *ᵥ z, by ext i; simp [mulVec, dotProduct]⟩
theorem exists_matrix_of_preserves_lattice (y : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h)) (hy : ∀ l ∈ intLattice (Fin h), y l ∈ intLattice (Fin h)) : ∃ a, integralMatrixAction a = y := by
  choose m hm using fun k : SymplecticIndex h => coordSwap_mem_lattice_iff.1 (show co (co.symm (y (co (Pi.single k 1)))) ∈ _ by
    rw [co.apply_symm_apply]
    exact hy _ (coordSwap_mem_lattice_iff.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
  refine ⟨(of m)ᵀ, LinearMap.ext fun v => ?_⟩
  obtain ⟨x, rfl⟩ := co.surjective v
  have : intMatrixCast4 ℚ (of m)ᵀ = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ y ∘ₗ co.toLinearMap) := by
    ext i k
    simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
  rw [integral_matrix_action_on_coords, this, LinearMap.toMatrix'_mulVec]
  exact co.apply_symm_apply _
theorem mul_eq_smul_one_of_reverse (s : W ∈ siegelProof h) {a : Siegel2.MatrixFamily h ℤ} (l : IsPeriodLinear W W (integralMatrixAction a)) : intMatrixCast4 ℝ a * -Siegel2.hcLe2 W = -Siegel2.hcLe2 W * intMatrixCast4 ℝ a := by
  obtain ⟨N, hN⟩ := l
  exact ratio_scalar_descends s (period_mul_complex_structure s) (period_matrix_real_injective s) (N := N) (D := 1) fun x => by rw [one_smul, ← periodMap_coordSwap, ← periodMap_coordSwap, ← integral_matrix_action_on_coords, hN]

theorem gram_pullback_eq_symplectic_product (s : W ∈ siegelProof h) {b : Siegel2.MatrixFamily h ℤ} (c : intMatrixCast4 ℝ b * -Siegel2.hcLe2 W = -Siegel2.hcLe2 W * intMatrixCast4 ℝ b) :
    (intMatrixCast4 ℝ b)ᵀ * extendModuli W * intMatrixCast4 ℝ b = extendModuli W * intMatrixCast4 ℝ (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)) := by
  have o : -J (Fin h) ℤ * J (Fin h) ℤ = 1 := by rw [Matrix.neg_mul, J_squared, neg_neg]
  rw [← TorsionPoints2.P.BoundedGeneratorsAndForms.neg_structure_mul_neg_form s, Matrix.mul_assoc (-Siegel2.hcLe2 W)ᵀ, ← int_matrix_cast_mul, ← Matrix.mul_assoc (-J (Fin h) ℤ), o, Matrix.one_mul,
    int_matrix_cast_mul, int_matrix_cast_mul, ← Matrix.mul_assoc (intMatrixCast4 ℝ b)ᵀ, ← transpose_mul, ← c, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl

theorem joint_consequence_of_inputs (s : W ∈ siegelProof h) {b : Siegel2.MatrixFamily h ℤ} {N : Siegel2.CoordinateFamily h} {C : ℝ} (c : intMatrixCast4 ℝ b * -Siegel2.hcLe2 W = -Siegel2.hcLe2 W * intMatrixCast4 ℝ b)
    (hN : ∀ x : SymplecticIndex h → ℝ, (periodGraphQuotient W *ᵥ fun i => ((intMatrixCast4 ℝ b *ᵥ x) i : ℂ)) = N *ᵥ periodGraphQuotient W *ᵥ fun i => (x i : ℂ))
    (hq : ∀ x, (intMatrixCast4 ℝ b *ᵥ x) ⬝ᵥ extendModuli W *ᵥ (intMatrixCast4 ℝ b *ᵥ x) ≤ C * (x ⬝ᵥ extendModuli W *ᵥ x)) :
    (∀ a, remaining_condition W (withTensor (integralMatrixAction b a)) = N *ᵥ remaining_condition W (withTensor a)) ∧ ∀ a a' v v', remaining_condition W a' = Complex.I • remaining_condition W a →
      remaining_condition W v = N *ᵥ remaining_condition W a → remaining_condition W v' = N *ᵥ remaining_condition W a' → sym v' v ≤ C * sym a' a := by
  refine ⟨fun a => ?_, fun a a' v v' e1 e2 hVEq => ?_⟩
  · obtain ⟨y, rfl⟩ := co.surjective a
    rw [integral_matrix_action_on_coords, periodMap_coordSwap, periodMap_coordSwap]
    have := hN fun i => (y i : ℝ)
    simp only [Complex.ofReal_ratCast] at this
    rw [← this]
    congr 1
    ext i
    simp [mulVec, dotProduct]
  obtain ⟨x, rfl⟩ := real_period_coords_surjective a
  obtain ⟨x', rfl⟩ := real_period_coords_surjective a'
  obtain ⟨w, rfl⟩ := real_period_coords_surjective v
  obtain ⟨w', rfl⟩ := real_period_coords_surjective v'
  rw [period_eq_matrix_mulVec, period_eq_matrix_mulVec] at e1 e2 hVEq
  obtain rfl : x' = (-Siegel2.hcLe2 W) *ᵥ x := period_matrix_real_injective s (e1.trans (by
    rw [← smul_mulVec, ← period_mul_complex_structure s, ← mulVec_mulVec]
    refine congrArg (periodGraphQuotient W *ᵥ ·) (funext fun i => ?_)
    generalize -Siegel2.hcLe2 W = j
    simp [mulVec, dotProduct]))
  obtain rfl : w = intMatrixCast4 ℝ b *ᵥ x := period_matrix_real_injective s (e2.trans (hN x).symm)
  obtain rfl : w' = intMatrixCast4 ℝ b *ᵥ (-Siegel2.hcLe2 W) *ᵥ x := period_matrix_real_injective s (hVEq.trans (hN _).symm)
  have q : ∀ z, sym (realPeriodCoords ((-Siegel2.hcLe2 W) *ᵥ z)) (realPeriodCoords z) = z ⬝ᵥ extendModuli W *ᵥ z := fun z => by
    rw [sym_eq_neg_j_pairing, ← TorsionPoints2.P.BoundedGeneratorsAndForms.neg_structure_mul_neg_form s, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  rw [mulVec_mulVec, c, ← mulVec_mulVec, q, q]
  exact hq x

end CanonicalHeights2.P.PeriodEndomorphisms
