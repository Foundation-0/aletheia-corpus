/- Reading edition
Develops trace bilinear forms on real matrices, entrywise bounds for positive semidefinite
matrices and commutators, and shows that real spans of symplectic Lie subalgebras consist
of infinitesimally symplectic matrices.
-/

import P.Siegel.K.KroneckerAdjointActionAndEntryBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem transpose_eq_of_posSemidef {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem trace_mul_pos {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have hWitness : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos hWitness
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_eq_of_posSemidef hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def shiftedVertexProduct (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem traceForm_eq (P Q y z : Matrix n n ℝ) : shiftedVertexProduct P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem trace_pairing_symm2 {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem selfAdjoint_cube_form_le {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (haStep : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (hCube6 : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := haStep y (φ y)
  have e2 := haStep (φ y) y
  have e3 := haStep (φ y) (φ (φ y))
  rw [hCube6] at e3
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h e3
  rw [e3, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem two_abs_entry_le_diag_add {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (transpose_eq_of_posSemidef h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem commutator_bound_of_quadratic {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (hWitness : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, Control b H → Control b H⁻¹ → Control (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have hMulInv := mul_nonsing_inv H hd
  have hInvMul := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * hMulInv - hInvMul * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, hWitness, smul_mul_assoc]
  refine ⟨fun y => selfAdjoint_cube_form_le (shiftedVertexProduct H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, traceForm_eq, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (trace_mul_pos hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, hWitness, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, hWitness, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, hWitness, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : Control (N * b) (H * v) := fun i j => by
      have := two_abs_entry_le_diag_add p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := coeff_degree_bound_mul h2 k
    rwa [← mul_assoc H⁻¹, hInvMul, one_mul] at this
end gen

theorem entryBound_J_mul {B : ℝ} {x : MatrixFamily g ℝ} (h : Control B x) : Control B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem entryBound_mul_J {B : ℝ} {x : MatrixFamily g ℝ} (h : Control B x) : Control B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem thetaTerm_of_sq_neg_one (a : MatrixFamily g ℝ) (h : a * a = -1) (z : TensorMatrix g ℝ) : thetaTerm7 a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := adMatrix_cube_add_four_eq_zero a h
  have e : adTensor a * adTensor a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := eq_of_act_eq fun A => by
    simp only [act_sub, add_left3, act_mul6, apply_adTensor, act_kronecker_eq, act_one7, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have hOpEq : (DomainSizeBound a a ^ 2 * (DomainSizeBound a a ^ 2 + 16) : Module.End ℝ (TensorMatrix g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, pairAd_apply, Module.End.ofNat_apply]
    generalize adTensor a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [thetaTerm7, LinearMap.add_apply, LinearMap.smul_apply, hOpEq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem complex_structure_bound_step : HodgeFormAssembly := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have hIndexJ := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold extendModuli at h3
  unfold IsInfinitesimallySymplectic at h2
  generalize hcLe2 τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * hIndexJ
      - hIndexJ * a * J (Fin g) ℝ
  have e3 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - hIndexJ
  have hJProd : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * hIndexJ * a - h1
  have hSymm : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, e3, hJProd, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, e3])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, thetaTerm_of_sq_neg_one a h1, weightedTracePairing, WeightedTensor]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨entryBound_kronecker (entryBound_J_mul hB) (entryBound_mul_J hB), entryBound_kronecker (entryBound_mul_J hB) (entryBound_J_mul hB)⟩
  · have : ∀ A B : MatrixFamily g ℝ, flattenMatrix A ⬝ᵥ flattenMatrix B = (Aᵀ * B).trace := fun A B => by
      simp only [flattenMatrix, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change flattenMatrix A ⬝ᵥ flattenMatrix (map_mem2 _ B) = _
    rw [this, act_kronecker_eq, hSymm]; simp only [mul_assoc]⟩

theorem toR_mem_span {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem lie_image_span_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : project2 𝔩 ≤ project2 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem isInfinitesimallySymplectic_of_mem_span2 (locUnif : LocalUniformization) {𝔩 : Lie g} (h : IsSymplecticLieSubalgebra 𝔩) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔩) : IsInfinitesimallySymplectic Y := by
  obtain ⟨𝔰, a, b⟩ := (locUnif g).2.1
  exact (b Y).1 (lie_image_span_mono (fun A hA => (a A).2 (h A hA)) hY)
theorem rat_matrix_mul (x y : MatrixFamily g ℤ) : intToRat (x * y) = intToRat x * intToRat y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem toR_mul6 (x y : MatrixFamily g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub2 (x y : MatrixFamily g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem mem_iff_conj_mem_of_transport {α : SubFamily g} {𝔩 liePrime : Lie g} (h : HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime) (A : MatrixFamily g ℚ) : A ∈ 𝔩 ↔ conjAction3 ℚ α A ∈ liePrime := by
  rw [h A, show (intToRat α.1)⁻¹ = repMatrix ℚ α⁻¹ from castMatrix_inv_eq α]; rfl
theorem trace_conjAct_eq {R : Type} [CommRing R] (α : SubFamily g) (x : MatrixFamily g R) : (conjAction3 R α x).trace = x.trace := by
  rw [conjAction3, trace_mul_comm, ← mul_assoc, castMatrix_inv_mul2, one_mul]

theorem lie_reduction_assembly : CellProjectionAssembly := fun l1 _ locUnif hOverflowLe _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, hHThird, hScalars, hDeltaLe⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, hLevelProperties⟩ := hOverflowLe g 𝔩 τ hn
  obtain ⟨hScaledLe, hActionOnImage, hIndexBound, hVanishing⟩ := hLevelProperties N v hp
  change ∀ Y, map_mem2 (toReal2 v) Y ∈ _ at hScaledLe
  change ∀ Y ∈ _, map_mem2 (toReal2 v) Y = _ at hActionOnImage
  change ∀ Y Z, (map_mem2 (toReal2 v) Y * Z).trace = (Y * map_mem2 (toReal2 v) Z).trace at hIndexBound
  change ∀ Y, map_mem2 (toReal2 v) _ = _ * map_mem2 (toReal2 v) Y - map_mem2 (toReal2 v) Y * _ at hVanishing
  change ∀ A B, flattenMatrix A ⬝ᵥ H *ᵥ flattenMatrix B = _ at hDeltaLe
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hWitness : toReal2 v * toReal2 v = (N : ℝ) • toReal2 v := eq_of_act_eq fun Y => by rw [act_mul6, smul_left3, hActionOnImage _ (hScaledLe Y)]
  have hIndexJ := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ project2 𝔩, ∀ B, flattenMatrix Y ⬝ᵥ H *ᵥ flattenMatrix B = (hcLe2 τ * Y * hcLe2 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (isInfinitesimallySymplectic_of_mem_span2 locUnif hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * hcLe2 τ * B * hcLe2 τ) = Y * hcLe2 τ * B * hcLe2 τ := by
      linear_combination (norm := noncomm_ring) -(hIndexJ * Y * hcLe2 τ * B * hcLe2 τ)
    rw [hDeltaLe, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (toReal2 v)ᵀ * H * toReal2 v = (N : ℝ) • ((toReal2 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (hScaledLe (modular_uniform_below_budget x)) (modular_uniform_below_budget y)
    have e2 := k _ (hScaledLe (modular_uniform_below_budget x)) (map_mem2 (toReal2 v) (modular_uniform_below_budget y))
    rw [← hIndexBound, hActionOnImage _ (a1 _ (hScaledLe (modular_uniform_below_budget x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (toReal2 v *ᵥ x) ⬝ᵥ H *ᵥ (toReal2 v *ᵥ y) = _ • ((toReal2 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (toReal2 v)ᵀ * H = H * toReal2 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_posSemidef hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := commutator_bound_of_quadratic hH hN hs hWitness
  refine ⟨eq_of_act_eq fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((locUnif g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α liePrime hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [pairAd_apply, act_sub, act_mul6, apply_adTensor, apply_zero3, hVanishing, sub_self]
  · rw [hHThird, hHThird]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (trace_mul_pos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bound_mono8 (entryBound_intCast_iff.1 (f2 _ (hScalars B h).1 (hScalars B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => map_mem2 z (toR A)) hx
    simp only [pairAd_apply, act_sub, act_mul6, apply_adTensor, apply_zero3, hActionOnImage _ (toR_mem_span hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((project2 𝔩).smul_mem_iff hN.ne').1 (e ▸ hScaledLe _)
  · obtain ⟨c1, c2⟩ := hp.2 (map_mem2 (adjointKron α⁻¹) A)
    have e : ∀ (β : SubFamily g) X, intToRat (map_mem2 (adjointKron β) X) = conjAction3 ℚ β (intToRat X) := fun β X => by
      rw [act_kroneckerConj_int, rat_matrix_mul, rat_matrix_mul]; rfl
    rw [act_mul6, act_mul6, e]
    refine ⟨(mem_iff_conj_mem_of_transport hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (conjAction3 ℚ α⁻¹ Y) ((mem_iff_conj_mem_of_transport hc _).2 (by rwa [conjAct_conjAct_inv]))
    rw [← trace_conjAct_eq α, conjAct_mul_apply, conjAct_sub, conjAct_conjAct_inv, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← conjAct_conjAct_inv α (intToRat A)]
    simp only [conjAction3, mul_smul_comm, smul_mul_assoc]

end Siegel2.uniformHeightOrSubspace.G
