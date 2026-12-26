/- Reading edition
Constructs Killing-form dual bases for subalgebras of a Lie algebra over the reals and
complexes, proves bracket compatibility of complexified representations, and produces a
rational projection onto the common kernel.
-/

import P.PureShimura.B.BoundedDenominatorTracesInSemisimpleBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2 Polynomial
open Lie (monoElt)
open scoped ComplexOrder
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n}
theorem ratCast_mulVec_cast {a b : Type} [Fintype b] (K : Type) [Field K] [CharZero K] (p : Matrix a b ℚ) (x : b → ℚ) :
    castRatMatrix K p *ᵥ (fun i => (x i : K)) = fun i => ((p *ᵥ x) i : K) := funext fun i => ((Rat.castHom K).map_mulVec p x i).symm
theorem killingMatrix_eq_cast (K : Type) [Field K] [CharZero K] : killingMatrix2 D.L K = castRatMatrix K (killingMatrix2 D.L ℚ) := by ext; simp [killingMatrix2]
theorem dualPair_of_real_killing_dual {κ : Type} [Fintype κ] {x x' : κ → Vec2 D.n ℝ} (m : ∀ j, x j ∈ project2 U ∧ x' j ∈ project2 U) (e : ∀ a ∈ U,
    ∑ j, (countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x' j) • x j = countable_algebraicClosure_rat a ∧ ∑ j, (countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x j) • x' j = countable_algebraicClosure_rat a) :
    IsKillingDualPair U (fun j => permutationTags (x j)) fun j => permutationTags (x' j) := by
  have : ∀ {x x' : κ → Vec2 D.n ℝ}, (∀ a ∈ U, ∑ j, (countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x' j) • x j = countable_algebraicClosure_rat a) →
      ∀ a ∈ degreeBlock U, ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ permutationTags (x' j)) • permutationTags (x j) = a := fun {x x'} h a b => by
    have k : ∀ a, (∑ j, ((dotProductBilin ℂ ℂ).flip (killingMatrix2 D.L ℂ *ᵥ permutationTags (x' j))).smulRight (permutationTags (x j))) a =
      ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ permutationTags (x' j)) • permutationTags (x j) := fun a => by simp
    rw [← k]
    refine span_le_of_real_mem (W := LinearMap.eqLocus _ LinearMap.id) (fun a b => (k _).trans ?_) b
    conv_rhs => rw [← h a b]
    ext i; simp [killing_complexify, permutationTags, dotProduct, mulVec]
  exact ⟨fun j => ⟨complexify_mem_iff_mem_real.2 (m j).1, complexify_mem_iff_mem_real.2 (m j).2⟩, fun a b => ⟨this (fun a b => (e a b).1) a b, this (fun a b => (e a b).2) a b⟩⟩
theorem killing_form_involution_symm (x z : Vec2 D.n ℝ) : x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ z = (twistMatrix D.L y *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z := by
  simp only [involution_mulVec_eq, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, killing_ad_mulVec_left, neg_neg]
theorem exists_complex_dual_basis2 (t : D.TorsionMatrixCompatibility U y) : ∃ (k : ℕ) (b : Fin k → Vec2 D.n ℝ), (∀ j, b j ∈ project2 U) ∧
    IsKillingDualPair U (fun j => permutationTags (-(twistMatrix D.L y *ᵥ b j))) fun j => permutationTags (b j) := by
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (project2 U), ∀ x z, B x z = x.1 ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ -(twistMatrix D.L y *ᵥ z) :=
    ⟨(Matrix.toBilin' (killingMatrix2 D.L ℝ * -twistMatrix D.L y)).restrict _, fun x z => (Matrix.toBilin'_apply' _ x.1 z.1).trans (by
      rw [← mulVec_mulVec, neg_mulVec])⟩
  obtain ⟨k, b, h⟩ := exists_orthonormal_basis_repr B (fun x z => by rw [hB, hB, mulVec_neg, mulVec_neg, dotProduct_neg, dotProduct_neg, killing_form_involution_symm, killing_symm])
    fun x n => by rw [hB, mulVec_neg, dotProduct_neg, neg_pos]; exact killing_twist_neg_definite t.1 fun o => n (Subtype.ext o)
  have e : ∀ a ∈ project2 U, ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ -(twistMatrix D.L y *ᵥ b j)) • (b j).1 = a := fun a m => by
    simpa only [h, hB, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨a, m⟩)
  have tt : ∀ x, twistMatrix D.L y *ᵥ twistMatrix D.L y *ᵥ x = x := fun x => by rw [mulVec_mulVec, involution_mul_self (mem_periodPoints2 t.1).1, one_mulVec]
  refine ⟨k, fun j => b j, fun j => (b j).2, dualPair_of_real_killing_dual (fun j => ⟨neg_mem (involution_mem_of_adapted t _ (b j).2), (b j).2⟩) fun a m =>
    ⟨?_, e _ (cast_mem_realSpan m)⟩⟩
  simpa only [mulVec_sum, mulVec_smul, tt, mulVec_neg, dotProduct_neg, ← killing_form_involution_symm, neg_smul, smul_neg] using
    congrArg (twistMatrix D.L y *ᵥ ·) (e _ (involution_mem_of_adapted t _ (cast_mem_realSpan m)))
structure KillingProjectionData (U : RationalSubspace D.n) (p k : SquareMatrix D.n ℚ) : Prop where
  m : ∀ x, p *ᵥ x ∈ U
  fix : ∀ x ∈ U, p *ᵥ x = x
  ad : ∀ x ∈ U, ∀ z, x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ p *ᵥ z = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ z
  inv : killingMatrix2 D.L ℚ * k = 1
theorem dualPair_of_rational_grading {p k : SquareMatrix D.n ℚ} (h : KillingProjectionData U p k) :
    IsKillingDualPair U (fun j => permutationTags (countable_algebraicClosure_rat (p *ᵥ Pi.single j 1))) fun j => permutationTags (countable_algebraicClosure_rat (p *ᵥ k *ᵥ Pi.single j 1)) := by
  have c : ∀ {x x' : Fin D.n → Vec2 D.n ℚ} {a}, ∑ j, (a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x' j) • x j = a →
      ∑ j, (countable_algebraicClosure_rat a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ countable_algebraicClosure_rat (x' j)) • countable_algebraicClosure_rat (x j) = countable_algebraicClosure_rat a := fun e => by
    conv_rhs => rw [← e]
    ext i; simp [killingMatrix_eq_cast ℝ, countable_algebraicClosure_rat, dotProduct, mulVec]
  refine dualPair_of_real_killing_dual (fun j => ⟨cast_mem_realSpan (h.m _), cast_mem_realSpan (h.m _)⟩) fun a m => ⟨c ?_, c ?_⟩ <;>
    simp only [h.ad a m, ← mulVec_smul, ← mulVec_sum]
  · simp only [mulVec_mulVec, h.inv, one_mulVec, dotProduct_single_one, ← pi_eq_sum_univ', h.fix a m]
  · simp only [killing_symm a, single_one_dotProduct, ← pi_eq_sum_univ']
    rw [mulVec_mulVec a, mul_eq_one_comm.1 h.inv, one_mulVec, h.fix a m]
theorem bracket_compat_span {ι : Type} [Fintype ι] {R : Vec2 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {s : Set (Vec2 D.n ℂ)}
    (h : ∀ x ∈ s, ∀ z ∈ s, R (monoElt D.L ℂ x z) = R x * R z - R z * R x) :
    ∀ x ∈ Submodule.span ℂ s, ∀ z ∈ Submodule.span ℂ s, R (monoElt D.L ℂ x z) = R x * R z - R z * R x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    exact LinearMap.eqOn_span' (f := R ∘ₗ (ad D.L ℂ x).mulVecLin)
      (g := (LinearMap.mulLeft ℂ (R x) - LinearMap.mulRight ℂ (R x)) ∘ₗ R) (fun z c => h x a z c) b
  | zero => simp [monoElt, ad_zero]
  | add _ _ _ _ p q =>
    rw [monoElt] at p q ⊢; rw [ad_add, add_mulVec, map_add, map_add, p, q, add_mul, mul_add]; abel
  | smul c _ _ p =>
    rw [monoElt] at p ⊢; rw [ad_smul, smul_mulVec, map_smul, map_smul, p, smul_sub, Matrix.smul_mul, Matrix.mul_smul]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Vec2 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
theorem matrixCast_injective (K : Type) [Field K] [CharZero K] {a b : Type} : Function.Injective (castRatMatrix (a := a) (b := b) K) :=
  Matrix.map_injective Rat.cast_injective
theorem complexExtension_ratVec (x : Vec2 D.n ℚ) : guardedPhi X ℂ (permutationTags (countable_algebraicClosure_rat x)) = castRatMatrix ℂ (X x) := by rw [complexify_ratCast2, linearExtension_ratCast]
theorem complex_rep_bracket (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) :
    ∀ x ∈ degreeBlock U, ∀ z ∈ degreeBlock U, guardedPhi X ℂ (monoElt D.L ℂ x z) = guardedPhi X ℂ x * guardedPhi X ℂ z - guardedPhi X ℂ z * guardedPhi X ℂ x := bracket_compat_span (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← complexify_ad, ad_cast_mulVec_cast, complexExtension_ratVec, complexExtension_ratVec, complexExtension_ratVec, r x a z b, ← ratEmbed_mul, ← ratEmbed_mul]; exact Matrix.map_sub _ Rat.cast_sub _ _)
def combinedFactorialBound (n m : ℕ) := n * (quinticFactorialBound m * n.factorial ^ 2 * (quinticFactorialBound n).factorial) * m.factorial
theorem exists_integral_projection_onto_kernel (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.IsMinimalLie U y) (d : D.shiftDerivation U = U) {a : Vec2 D.n ℝ}
    (a1 : a ∈ project2 U) (a2 : ∀ x ∈ project2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {p k : SquareMatrix D.n ℚ} (h : KillingProjectionData U p k)
    (r : ∀ x ∈ U, ∀ z ∈ U, X (ad D.L ℚ x *ᵥ z) = X x * X z - X z * X x) {H : Matrix ι ι ℝ} (hp : H.PosDef)
    (hH : ∀ x ∈ project2 U, (guardedPhi X ℝ x)ᵀ * H = -(H * guardedPhi X ℝ (twistMatrix D.L y *ᵥ x))) (Γ : Subring ℚ)
    (u : ∀ a : ℕ, a ≤ combinedFactorialBound D.n (Fintype.card ι) → (a : ℚ)⁻¹ ∈ Γ)
    (m : ∀ j, X (p *ᵥ Pi.single j 1) ∈ Γ.matrix ∧ X (p *ᵥ k *ᵥ Pi.single j 1) ∈ Γ.matrix) :
    ∃ π ∈ Γ.matrix, (∀ x ∈ U, X x * π = 0) ∧ ∀ ψ, (∀ x ∈ U, ψ ᵥ* X x = 0) → ψ ᵥ* π = ψ := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ j, X (p *ᵥ Pi.single j 1) * X (p *ᵥ k *ᵥ Pi.single j 1) := ⟨_, rfl⟩
  have f := dualPair_of_rational_grading h
  have rc := complex_rep_bracket r
  have hTSpec := complexBlock_isLieSub t.1.2.1
  have c1 : castRatMatrix ℂ C = ∑ j, guardedPhi X ℂ (permutationTags (countable_algebraicClosure_rat (p *ᵥ Pi.single j 1))) * guardedPhi X ℂ (permutationTags (countable_algebraicClosure_rat (p *ᵥ k *ᵥ Pi.single j 1))) := by
    simp only [hC, complexExtension_ratVec, ← ratEmbed_mul]; exact map_sum (Rat.castHom ℂ).mapMatrix _ _
  have hX := complexExtension_ratVec (X := X)
  replace hH : ∀ x ∈ project2 U, (guardedPhi X ℂ (permutationTags x))ᴴ * complexifyMatrixHom H = complexifyMatrixHom H * guardedPhi X ℂ (permutationTags (-(twistMatrix D.L y *ᵥ x))) := fun x b => by
    rw [linearExtension_complexify, linearExtension_complexify, map_neg]
    exact (congrArg (· * _) (conjTranspose_complexify (guardedPhi X ℝ x))).trans (by rw [← map_mul, hH x b, ← mul_neg, map_mul]; rfl)
  replace hp := posDef_complexify hp
  generalize guardedPhi X ℂ = R, complexifyMatrixHom H = G at rc c1 hX hH hp
  obtain ⟨l, b, hBSpec, g⟩ := exists_complex_dual_basis2 t.1
  have c2 : G * castRatMatrix ℂ C = ∑ j, (R (permutationTags (b j)))ᴴ * G * R (permutationTags (b j)) := by
    rw [c1.trans (f.swapLabel g ((LinearMap.mul ℂ _).compl₁₂ R R) (A := id) (B := id) (fun _ a => ⟨a, a⟩) killing_symm),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hH _ (hBSpec j), mul_assoc]; rfl
  have hKerSub : ∀ v, castRatMatrix ℂ C *ᵥ v = 0 → ∀ x ∈ degreeBlock U, R x *ᵥ v = 0 := fun v z x e => by
    have : ∑ j, star (R (permutationTags (b j)) *ᵥ v) ⬝ᵥ G *ᵥ R (permutationTags (b j)) *ᵥ v = 0 := by
      simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, ← dotProduct_sum, ← sum_mulVec, ← c2]
      rw [← mulVec_mulVec, z, mulVec_zero, dotProduct_zero]
    have o : ∀ j, R (permutationTags (b j)) *ᵥ v = 0 := fun j => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg _).1 this j (Finset.mem_univ _))
    rw [← (g.e x e).2]
    simp only [map_sum, map_smul, sum_mulVec, smul_mulVec, o, smul_zero, Finset.sum_const_zero]
  have hAdjComm : (castRatMatrix ℂ C)ᴴ * G = G * castRatMatrix ℂ C := by
    rw [← hp.1.eq, ← conjTranspose_mul, hp.1.eq, c2]
    simp only [conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose, hp.1.eq, mul_assoc]
  have hRComm : ∀ z ∈ degreeBlock U, R z * castRatMatrix ℂ C = castRatMatrix ℂ C * R z := fun z e => by
    have := f.swapLabel f ((LinearMap.mul ℂ _).compl₁₂ R R) (A := monoElt D.L ℂ z) (B := fun x => -monoElt D.L ℂ z x)
      (fun x a => ⟨hTSpec z e x a, neg_mem (hTSpec z e x a)⟩) fun a b => by rw [monoElt, monoElt, killing_ad_mulVec_left, neg_dotProduct, killing_symm]
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg, rc z e _ (f.m _).1, rc z e _ (f.m _).2, neg_sub, sub_mul,
      mul_sub, mul_assoc, Finset.sum_sub_distrib, sub_left_inj] at this
    simpa only [c1, Finset.mul_sum, Finset.sum_mul, mul_assoc] using this
  have q0 : castRatMatrix ℂ (0 : Matrix ι ι ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have col : ∀ {A B w : Matrix ι ι ℚ}, (∀ v, castRatMatrix ℂ A *ᵥ v = 0 → castRatMatrix ℂ B *ᵥ v = 0) → A * w = 0 → B * w = 0 := fun {A B w} s z =>
    matrixCast_injective ℂ (ext_of_mulVec_single fun i => by
      rw [ratEmbed_mul, ← mulVec_mulVec, s _ (by rw [mulVec_mulVec, ← ratEmbed_mul, z, q0, zero_mulVec]), q0, zero_mulVec])
  obtain ⟨w, hWidth, hGeo, hWSpec⟩ := exists_inverse_on_image (x := C) (fun l v v0 e => by
      obtain ⟨P, p1, p2⟩ := consequence_of_common_and_shared (Module.End.eigenspace (castRatMatrix ℂ C).toLin' l)
      have q := trace_mul_neg p1 p2
      simp only [Module.End.mem_eigenspace_iff, toLin'_apply] at p1 p2
      have st : ∀ x, ∀ z ∈ degreeBlock U, R x * P * (R z * P) = R x * R z * P := fun x z e => ext_of_mulVec_single fun i => by
        simp only [← mulVec_mulVec]
        rw [p2 _ (by rw [mulVec_mulVec, ← hRComm z e, ← mulVec_mulVec, p1, mulVec_smul])]
      have := algebraic_of_fiber_relation fx t d a1 a2 f (R := LinearMap.mulRight ℂ P ∘ₗ R) fun x a z b => by
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ a, st _ _ b, rc x a z b, sub_mul]
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, st _ _ (f.m _).2, ← Finset.sum_mul, ← c1] at this
      rw [show castRatMatrix ℂ C * P = l • P from ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, p1, smul_mulVec], trace_smul, q] at this
      exact boundedDenom_factorial_scale this (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((Submodule.ne_bot_iff _).2
        ⟨v, Module.End.mem_eigenspace_iff.2 e, v0⟩))) (by simpa using Submodule.finrank_le (Module.End.eigenspace (castRatMatrix ℂ C).toLin' l)))
    (by positivity) (fun w z => col (A := C * C) (fun v e => by_contra fun n => (hp.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hAdjComm, ← mulVec_mulVec, mulVec_mulVec v, ← ratEmbed_mul, e]; simp))
      (by rw [mul_assoc, z])) Γ (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2) u
  refine ⟨1 - w * C, sub_mem (one_mem _) (mul_mem hWidth (hC ▸ sum_mem fun j _ => mul_mem (m j).1 (m j).2)),
    fun x e => col (fun v z => hX x ▸ hKerSub v z _ (complexify_mem_iff_mem_real.2 (cast_mem_realSpan e))) hWSpec, fun ψ z => ?_⟩
  rw [commute_of_mem_adjoin hGeo (by rintro _ rfl; rfl), vecMul_sub, vecMul_one, ← vecMul_vecMul, hC]
  simp only [vecMul_sum, ← vecMul_vecMul, z _ (h.m _), zero_vecMul, Finset.sum_const_zero, sub_zero]

end PureShimura2.HasPermutationExpansion
