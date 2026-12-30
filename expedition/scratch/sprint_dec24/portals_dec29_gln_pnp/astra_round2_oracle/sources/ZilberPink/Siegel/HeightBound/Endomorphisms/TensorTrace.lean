import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem transpose_eq_of_posSemidef₂ {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem tr_pos {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have hv : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos hv
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_eq_of_posSemidef₂ hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def bl (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem traceBilinearForm_apply (P Q y z : Matrix n n ℝ) : bl P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem tr_symm {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem sa_bound {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (sa : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (cu : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := sa y (φ y)
  have e2 := sa (φ y) y
  have e3 := sa (φ y) (φ (φ y))
  rw [cu] at e3
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h e3
  rw [e3, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem two_mul_abs_le_diag_add_diag_of_posSemidef {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (transpose_eq_of_posSemidef₂ h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem proj_facts {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (hv : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, Bd b H → Bd b H⁻¹ → Bd (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have i1 := mul_nonsing_inv H hd
  have i2 := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * i1 - i2 * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, hv, smul_mul_assoc]
  refine ⟨fun y => sa_bound (bl H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, traceBilinearForm_apply, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (tr_pos hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, hv, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, hv, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, hv, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : Bd (N * b) (H * v) := fun i j => by
      have := two_mul_abs_le_diag_add_diag_of_posSemidef p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := bd_mul h2 k
    rwa [← mul_assoc H⁻¹, i2, one_mul] at this
end gen

theorem entryBound_J_mul {B : ℝ} {x : Mat g ℝ} (h : Bd B x) : Bd B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem entryBound_mul_J {B : ℝ} {x : Mat g ℝ} (h : Bd B x) : Bd B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem thT_apply (a : Mat g ℝ) (h : a * a = -1) (z : MatrixTensorSquare₂ g ℝ) : thT a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := adTensor_cube_add_four_smul a h
  have e : adT a * adT a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := app_ext fun A => by
    simp only [app_sub, app_add, app_mul, app_adTensor, app_kron, app_one, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have h24 : (AdTensorDifference a a ^ 2 * (AdTensorDifference a a ^ 2 + 16) : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, adTensorDifference_apply, Module.End.ofNat_apply]
    generalize adT a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [thT, LinearMap.add_apply, LinearMap.smul_apply, h24, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem tensorPosDefFormOfParts_holds : TensorPosDefFormOfParts := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have hJ := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold qf at h3
  unfold IsSymplecticLie at h2
  generalize cx τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * hJ
      - hJ * a * J (Fin g) ℝ
  have e3 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - hJ
  have e4 : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * hJ * a - h1
  have e5 : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, e3, e4, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, e3])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, thT_apply a h1, bT, SymplecticTensorSquare]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨bd_kron (entryBound_J_mul hB) (entryBound_mul_J hB), bd_kron (entryBound_mul_J hB) (entryBound_J_mul hB)⟩
  · have : ∀ A B : Mat g ℝ, vc A ⬝ᵥ vc B = (Aᵀ * B).trace := fun A B => by
      simp only [vc, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change vc A ⬝ᵥ vc (app _ B) = _
    rw [this, app_kron, e5]; simp only [mul_assoc]⟩

theorem ratMatrixToReal_mem_realSpan {𝔩 : Lie g} {A : Mat g ℚ} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem realSpan_mono₂ {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : rs 𝔩 ≤ rs 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem isSymplecticLie_of_mem_realSpan₂ (l4 : L4) {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) {Y : Mat g ℝ} (hY : Y ∈ rs 𝔩) : IsSymplecticLie Y := by
  obtain ⟨𝔰, a, b⟩ := (l4 g).2.1
  exact (b Y).1 (realSpan_mono₂ (fun A hA => (a A).2 (h A hA)) hY)
theorem toQ_mul (x y : Mat g ℤ) : toQ (x * y) = toQ x * toQ y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem ratMatrixToReal_mul (x y : Mat g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem ratMatrixToReal_sub (x y : Mat g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem mem_iff_adjointAction_mem_of_conjugate {α : Sp g} {𝔩 𝔩' : Lie g} (h : IsConjugateLieAlgebra (toQ α.1) 𝔩 𝔩') (A : Mat g ℚ) : A ∈ 𝔩 ↔ AdR ℚ α A ∈ 𝔩' := by
  rw [h A, show (toQ α.1)⁻¹ = spR ℚ α⁻¹ from symplecticCast_inv α]; rfl
theorem trace_adjointAction {R : Type} [CommRing R] (α : Sp g) (x : Mat g R) : (AdR R α x).trace = x.trace := by
  rw [AdR, trace_mul_comm, ← mul_assoc, symplecticCast_inv_mul, one_mul]

theorem tensor_projector_bound_of_parts : TensorProjectorBoundOfParts := fun l1 _ l4 l5 _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, q1, q2, q3⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, a6⟩ := l5 g 𝔩 τ hn
  obtain ⟨b1, b2, b3, b4⟩ := a6 N v hp
  change ∀ Y, app (tR v) Y ∈ _ at b1
  change ∀ Y ∈ _, app (tR v) Y = _ at b2
  change ∀ Y Z, (app (tR v) Y * Z).trace = (Y * app (tR v) Z).trace at b3
  change ∀ Y, app (tR v) _ = _ * app (tR v) Y - app (tR v) Y * _ at b4
  change ∀ A B, vc A ⬝ᵥ H *ᵥ vc B = _ at q3
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have hv : tR v * tR v = (N : ℝ) • tR v := app_ext fun Y => by rw [app_mul, app_smul, b2 _ (b1 Y)]
  have hJ := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ rs 𝔩, ∀ B, vc Y ⬝ᵥ H *ᵥ vc B = (cx τ * Y * cx τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (isSymplecticLie_of_mem_realSpan₂ l4 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * cx τ * B * cx τ) = Y * cx τ * B * cx τ := by
      linear_combination (norm := noncomm_ring) -(hJ * Y * cx τ * B * cx τ)
    rw [q3, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (tR v)ᵀ * H * tR v = (N : ℝ) • ((tR v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (b1 (un x)) (un y)
    have e2 := k _ (b1 (un x)) (app (tR v) (un y))
    rw [← b3, b2 _ (a1 _ (b1 (un x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (tR v *ᵥ x) ⬝ᵥ H *ᵥ (tR v *ᵥ y) = _ • ((tR v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (tR v)ᵀ * H = H * tR v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_posSemidef₂ hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := proj_facts hH hN hs hv
  refine ⟨app_ext fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((l4 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α 𝔩' hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [adTensorDifference_apply, app_sub, app_mul, app_adTensor, app_zero, b4, sub_self]
  · rw [q1, q1]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (tr_pos hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bd_mono (bd_cast.1 (f2 _ (q2 B h).1 (q2 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => app z (toR A)) hx
    simp only [adTensorDifference_apply, app_sub, app_mul, app_adTensor, app_zero, b2 _ (ratMatrixToReal_mem_realSpan hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((rs 𝔩).smul_mem_iff hN.ne').1 (e ▸ b1 _)
  · obtain ⟨c1, c2⟩ := hp.2 (app (AdjointTensor α⁻¹) A)
    have e : ∀ (β : Sp g) X, toQ (app (AdjointTensor β) X) = AdR ℚ β (toQ X) := fun β X => by
      rw [app_adjointTensor, toQ_mul, toQ_mul]; rfl
    rw [app_mul, app_mul, e]
    refine ⟨(mem_iff_adjointAction_mem_of_conjugate hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (AdR ℚ α⁻¹ Y) ((mem_iff_adjointAction_mem_of_conjugate hc _).2 (by rwa [adjointAction_adjointAction_inv]))
    rw [← trace_adjointAction α, adjointAction_map_mul, adjointAction_map_sub, adjointAction_adjointAction_inv, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← adjointAction_adjointAction_inv α (toQ A)]
    simp only [AdR, mul_smul_comm, smul_mul_assoc]

end SiegelZilberPink.SiegelHeightBound.G
