/- Reading edition
Expresses mixed theta coordinates through level theta values and quadratic exponentials,
computes how low-fixing symplectic matrices act, and shows the projective stabilizer
subgroup is normalized with finitely many cosets.
-/

import P.MixedShimura.T.ThetaCharacteristicShiftsAndTransforms

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g r M : ℕ}

structure ThetaTransformationHypotheses : Prop where
  routing_lower_bound : GramDeterminantBounds
  a2 : SecondAuxIndex
  hTangent5 : ReductionTheoryFacts
  m1 : LieBlockAlgebraStatement
  rho_inv_mul_rho : JacobiGroupLiftStatement
  base_ad_cube_mul_vec : MixedCoordinateStatement
  hPullData : ComplexStructureEquivariance
  hf : RelativeScaledBasisBound
  b1 : hBOne
  law : ThetaTransformationLaw

theorem proportional_refl {κ : Type} (x : κ → ℂ) : NonzeroScalarProportional x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem projectively_equivalent_symm {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem projectively_equivalent_trans {κ : Type} {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem ex_pow_eq_ex_mul (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def normExponent (o : UpperIndex r) : Fin r → ℝ := intVecToReal (pairSupportIndicator o)
def quadraticFormValue (S : CoordinateFamily r) (o : UpperIndex r) : ℂ := realPeriodCoords (normExponent o) ⬝ᵥ S *ᵥ realPeriodCoords (normExponent o)
def degree4 (j : Fin r) : UpperIndex r := some ⟨(j, j), le_rfl⟩

theorem coord_eq_levelTheta_mul_exp {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (o : UpperIndex r) (c : LayeredIndex g M) :
    co M T (o, c) = eval2 M (tau2 T) (lowerUnit T *ᵥ normExponent o) c * ex (quadraticFormValue (hSignSq T) o / 2) := by
  rw [coeff_eq_theta hT, castQ_pairVector_eq_castZ]; rfl

theorem pairVector_diag_eq_single (j : Fin r) : normExponent (degree4 j) = Pi.single j 1 := by
  funext k; simp [normExponent, intVecToReal, pairSupportIndicator, degree4, Pi.single_apply]

theorem complexPairVector_diag_eq_single (j : Fin r) : realPeriodCoords (normExponent (degree4 j)) = Pi.single j 1 := by
  funext k; simp [realPeriodCoords, pairVector_diag_eq_single, Pi.single_apply, apply_ite]

theorem quadValue_add (S S' : CoordinateFamily r) (o : UpperIndex r) : quadraticFormValue (S + S') o = quadraticFormValue S o + quadraticFormValue S' o := by
  rw [quadraticFormValue, add_mulVec, dotProduct_add]; rfl

theorem quadValue_real (A : ReducedFourVertexData r ℝ) (o : UpperIndex r) : quadraticFormValue (local_rules A) o = ((normExponent o ⬝ᵥ A *ᵥ normExponent o : ℝ) : ℂ) := by
  rw [of_real_dot_product, realToComplex_mulVec]; rfl

theorem entry_eq_or_twice_entry_eq_polarization {D : CoordinateFamily r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = quadraticFormValue D (degree4 i) ∨ ∃ o, 2 * D i j = quadraticFormValue D o - quadraticFormValue D (degree4 i) - quadraticFormValue D (degree4 j) := by
  have h0 : ∀ i, quadraticFormValue D (degree4 i) = D i i := fun i => by simp [quadraticFormValue, complexPairVector_diag_eq_single]
  have h1 : ∀ i j (h : i < j), quadraticFormValue D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : realPeriodCoords (normExponent (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, a, h.ne]
      · by_cases b : k = j
        · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, b, h.ne']
        · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, a, b]
    simp [quadraticFormValue, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem liftMatrix_top_right_apply (γ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (i : SymplecticIndex g) (j : Fin r) :
    jacobiBlockMatrix γ b c (e3 g r (.inl i)) (e3 g r (.inr (.inr j))) = b i j := by simp [jacobiBlockMatrix, matrixBlock]

theorem liftMatrix_middle_right_apply (γ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (i j : Fin r) :
    jacobiBlockMatrix γ b c (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [jacobiBlockMatrix, matrixBlock]

namespace ThetaTransformationHypotheses
variable (X : ThetaTransformationHypotheses) {γ δ : SubFamily (g + r)} {γ₀ : SubFamily g} {b : IsPowerProductForm g r ℤ} {c : ReducedFourVertexData r ℚ} {T : CoordinateFamily (g + r)}
include X

theorem fixesLow_one : FixesLowVectors (1 : SubFamily (g + r)) := let ⟨P, h⟩ := (X.rho_inv_mul_rho g r).2.1; (h _).1 P.one_mem
theorem fixes_low_mul (h1 : FixesLowVectors γ) (h2 : FixesLowVectors δ) : FixesLowVectors (γ * δ) :=
  let ⟨P, h⟩ := (X.rho_inv_mul_rho g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem fixes_low_inv (h1 : FixesLowVectors γ) : FixesLowVectors γ⁻¹ := let ⟨P, h⟩ := (X.rho_inv_mul_rho g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem arithmeticAction_mem_of_terms (h : FixesLowVectors γ) (hT : T ∈ siegelBlockMatrices g r) : act2 γ.1 T ∈ siegelBlockMatrices g r := by
  rw [(X.routing_lower_bound _).1]; exact ((X.hPullData g r T hT).2.2.2 _ ((X.rho_inv_mul_rho g r).2.2.1 γ h).1).1

theorem arithmeticAction_mul_apply (h : FixesLowVectors γ) (h' : FixesLowVectors δ) (hT : T ∈ siegelBlockMatrices g r) : act2 (γ * δ).1 T = act2 γ.1 (act2 δ.1 T) := by
  have e : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.routing_lower_bound _).1, (X.routing_lower_bound _).1, (X.routing_lower_bound _).1, e]
  exact ((X.hPullData g r T hT).2.2.2 _ ((X.rho_inv_mul_rho g r).2.2.1 δ h').1).2.2 _ ((X.rho_inv_mul_rho g r).2.2.1 γ h).1

theorem arithmeticAction_one_apply (T : CoordinateFamily (g + r)) : act2 (1 : SubFamily (g + r)).1 T = T := by
  have e : intToRat (1 : SubFamily (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.routing_lower_bound _).1, e]; exact ((X.routing_lower_bound _).2.2.1 T).1

theorem action_mem_siegel3 (γ₀ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 γ₀.1 τ ∈ siegelProof g := by
  rw [(X.routing_lower_bound _).1]; exact (((X.routing_lower_bound g).2.2.2 _ ((X.routing_lower_bound g).2.1 γ₀).1).2 τ hτ).1

theorem isSymm_of_fixesLow_decomp (h : FixesLowVectors γ) (e : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.rho_inv_mul_rho g r).1 ℚ).1 _).1 ((X.rho_inv_mul_rho g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (liftMatrix_top_right_apply (intToRat γ₀.1) _ c i j).symm.trans (by rw [e', liftMatrix_top_right_apply])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((liftMatrix_middle_right_apply (intToRat γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', liftMatrix_middle_right_apply]))
  exact hc

theorem arithmetic_action_eq_model_coordinates (h : FixesLowVectors γ) (e : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) c) (hT : T ∈ siegelBlockMatrices g r) :
    act2 γ.1 T = point2 (act2 γ₀.1 (tau2 T)) (toR (intToRat γ₀.1) * lowerUnit T + realMatrix (b.map Int.cast))
      (hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T))) := by
  obtain ⟨a1, a2, -⟩ := (X.base_ad_cube_mul_vec g r).1 T hT
  have := ((X.base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ a2).2.2.2.2 _ ((X.routing_lower_bound g).2.1 γ₀).1 (b.map Int.cast) c (X.isSymm_of_fixesLow_decomp h e)
  rwa [a1, ← e, ← (X.routing_lower_bound _).1, ← (X.routing_lower_bound _).1] at this

theorem action_components_of_decomp (h : FixesLowVectors γ) (e : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) c) (hT : T ∈ siegelBlockMatrices g r) :
    tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) ∧ lowerUnit (act2 γ.1 T) = toR (intToRat γ₀.1) * lowerUnit T + realMatrix (b.map Int.cast) ∧
      hSignSq (act2 γ.1 T) = hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T)) := by
  obtain ⟨-, hNOneLeCapacity, hSecondBound, hThirdBound, -⟩ := (X.base_ad_cube_mul_vec g r).2.1 _ (X.action_mem_siegel3 γ₀ (τ := tau2 T) hT.2)
    (toR (intToRat γ₀.1) * lowerUnit T + realMatrix (b.map Int.cast))
    (hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T)))
    (((X.base_ad_cube_mul_vec g r).1 T hT).2.1.add (IsSymm.map (((X.isSymm_of_fixesLow_decomp h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.arithmetic_action_eq_model_coordinates h e hT]
  exact ⟨hNOneLeCapacity, hSecondBound, hThirdBound⟩

theorem coord_action_of_decomp (h : FixesLowVectors γ) (e : intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) (b.map Int.cast) c) (hT : T ∈ siegelBlockMatrices g r) (o : UpperIndex r)
    (k : LayeredIndex g M) : co M (act2 γ.1 T) (o, k) =
      ex (leftRightDotProduct (b *ᵥ pairSupportIndicator o) / 2 + (symplecticPairing (b *ᵥ pairSupportIndicator o) (finiteIndex k) : ℂ) / M + quadraticFormValue (local_rules (realMatrix c)) o / 2) *
        eval2 M (act2 γ₀.1 (tau2 T)) (toR (intToRat γ₀.1) *ᵥ lowerUnit T *ᵥ normExponent o) k * ex (quadraticFormValue (hSignSq T) o / 2) := by
  obtain ⟨p1, p2, hPEq⟩ := X.action_components_of_decomp h e hT
  have e1 : realMatrix (b.map Int.cast) *ᵥ normExponent o = intVecToReal (b *ᵥ pairSupportIndicator o) := (intCast_mulVec5 _ _).symm
  rw [coord_eq_levelTheta_mul_exp (X.arithmeticAction_mem_of_terms h hT), p1, p2, hPEq, add_mulVec, e1, ← mulVec_mulVec, levelTheta_add_integer_shift, quadValue_add, quadValue_real, quadValue_real, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, quad_symplecticPairing, e1, ← mulVec_mulVec, ← logDeriv2, mul_right_comm, ← ex_add,
    mul_right_comm, ← ex_add, smul_eq_mul]
  congr 2
  push_cast; ring

theorem exists_coord_permutation_of_fixesLow (hM : 0 < M) (h2 : 2 ∣ M) (h : FixesLowVectors γ) : ∃ (π : LayeredIndex g M ≃ LayeredIndex g M) (n : PreservesUpper g r M → ℤ),
    ∀ T ∈ siegelBlockMatrices g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (act2 γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := exists_theta_transformation_permutation X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * leftRightDotProduct (b *ᵥ pairSupportIndicator k.1) + 4 * symplecticPairing (b *ᵥ pairSupportIndicator k.1) (finiteIndex (π k.2)) +
    M * (pairSupportIndicator k.1 ⬝ᵥ c *ᵥ pairSupportIndicator k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (tau2 T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : quadraticFormValue (local_rules (realMatrix ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((pairSupportIndicator o ⬝ᵥ c *ᵥ pairSupportIndicator o : ℤ) : ℂ) := by
    simp only [quadraticFormValue, realPeriodCoords, normExponent, intVecToReal, local_rules, realMatrix, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hExpAssoc : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, ex_add]; ring
  rw [X.coord_action_of_decomp h e hT, H, coord_eq_levelTheta_mul_exp hT, e1]
  refine hExpAssoc _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem proportional_arithmetic_action (hM : 0 < M) (h2 : 2 ∣ M) (h : FixesLowVectors γ) {T' : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r)
    (hp : NonzeroScalarProportional (co M T) (co M T')) : NonzeroScalarProportional (co M (act2 γ.1 T)) (co M (act2 γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.exists_coord_permutation_of_fixesLow hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, hKappaEq⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), hKappaEq, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem mem_projStabilizer_iff (γ : SubFamily (g + r)) :
    γ ∈ degree_closure_realization g r M ↔ FixesLowVectors γ ∧ ∀ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (co M T) (co M (act2 γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.fixesLow_one, fun T _ => by rw [X.arithmeticAction_one_apply]; exact proportional_refl _⟩
  | mul γ δ _ _ h h' => exact ⟨X.fixes_low_mul h.1 h'.1, fun T hT => by
      rw [X.arithmeticAction_mul_apply h.1 h'.1 hT]; exact projectively_equivalent_trans (h'.2 T hT) (h.2 _ (X.arithmeticAction_mem_of_terms h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.fixes_low_inv h.1, fun T hT => projectively_equivalent_symm ?_⟩
    have := h.2 _ (X.arithmeticAction_mem_of_terms (X.fixes_low_inv h.1) hT)
    rwa [← X.arithmeticAction_mul_apply h.1 (X.fixes_low_inv h.1) hT, mul_inv_cancel, X.arithmeticAction_one_apply] at this

theorem finite_index_projStabilizer (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (SubFamily (g + r)), ∀ γ, FixesLowVectors γ →
    (∀ δ ∈ degree_closure_realization g r M, γ * δ * γ⁻¹ ∈ degree_closure_realization g r M) ∧ ∃ γ' ∈ G, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ degree_closure_realization g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : SubFamily (g + r) // FixesLowVectors γ} := ⟨⟨1, X.fixesLow_one⟩⟩
  choose π n H using fun γ : {γ : SubFamily (g + r) // FixesLowVectors γ} => X.exists_coord_permutation_of_fixesLow (M := M) hM h2 γ.2
  let d : {γ : SubFamily (g + r) // FixesLowVectors γ} → (LayeredIndex g M ≃ LayeredIndex g M) × (PreservesUpper g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.mem_projStabilizer_iff δ).1 hδ
    have hi := X.fixes_low_inv h
    refine (X.mem_projStabilizer_iff _).2 ⟨X.fixes_low_mul (X.fixes_low_mul h h1) hi, fun T hT => ?_⟩
    have hT' := X.arithmeticAction_mem_of_terms hi hT
    have := X.proportional_arithmetic_action hM h2 h hT' (X.arithmeticAction_mem_of_terms h1 hT') (h3 _ hT')
    rwa [← X.arithmeticAction_mul_apply h hi hT, mul_inv_cancel, X.arithmeticAction_one_apply, ← X.arithmeticAction_mul_apply h h1 hT',
      ← X.arithmeticAction_mul_apply (X.fixes_low_mul h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.fixes_low_inv γ'.2
    refine ⟨γ'.2, (X.mem_projStabilizer_iff _).2 ⟨X.fixes_low_mul hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, hSpec59⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.proportional_arithmetic_action hM h2 hi (X.arithmeticAction_mem_of_terms γ'.2 hT) (X.arithmeticAction_mem_of_terms h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← ex_intCast q, ← ex_add]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, hSpec59 (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.arithmeticAction_mul_apply hi γ'.2 hT, inv_mul_cancel, X.arithmeticAction_one_apply, ← X.arithmeticAction_mul_apply hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hG : Good g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : SubFamily (g + r), FixesLowVectors γ →
    ∃ (π : UpperIndex r → LayeredIndex g M ≃ LayeredIndex g M) (ζ : PreservesUpper g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ siegelBlockMatrices g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (act2 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.grading_rep.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [ex_pow_eq_ex_mul, ← ex_intCast (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (LayeredIndex g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.exists_coord_permutation_of_fixesLow hM (dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, hSpec59⟩ := H T hT
  refine ⟨s, ?_, hSpec59⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  obtain ⟨π', ζ', hPiSpec, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (tau2 T) hT.2
  let ρ : Equiv.Perm (LayeredIndex g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * thetaConstantAtLevel M (tau2 T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * thetaConstantAtLevel M (tau2 T) i ^ (8 * M ^ 2) := fun i => by
    have := hSpec59 (none, i)
    rw [coord_none_eq_thetaNull (X.arithmeticAction_mem_of_terms h hT).1, coord_none_eq_thetaNull hT.1, (X.action_components_of_decomp h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, hPiSpec, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * thetaConstantAtLevel M (tau2 T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * thetaConstantAtLevel M (tau2 T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.grading_rep).2.2.2.1 (tau2 T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (LayeredIndex g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.base_ad_cube_mul_vec g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end ThetaTransformationHypotheses

end MixedShimura2.B
