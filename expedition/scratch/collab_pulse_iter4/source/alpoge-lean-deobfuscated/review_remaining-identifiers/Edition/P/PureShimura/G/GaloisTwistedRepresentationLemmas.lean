/- Reading edition
Develops cast lemmas for rational, real and complex matrices, Galois conjugation of
matrices, diagonal projections and reflections, and Galois-twisted representations with
intertwining, injectivity and skew-adjointness properties.
-/

import P.PureShimura.H.HodgeRepresentationAssemblyStatements
import P.PureShimura.T.ToolkitAndPeriodRepresentations
import P.PureShimura.G.GaloisTwistedMatrixTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.LieFrameReduction.S
open Matrix Complex PureShimura2.L PureShimura2.LT.M
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData FrameworkConditions)
open SubdataAndModularForms (hMem8 complexRho Intertwining2)
open LT.A (IsIntegralAutomorph Place2)
open Top.U (padicVal hqMem3)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : TriBits} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ}
  {z : SquareMatrix m ℝ} {n : IsIntegralAutomorph → ℤ} {K : GaloisTraceDual E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : IsIntegralAutomorph → weights5 ι} {c : SquareMatrix m ℂ}

section
variable (u v : SquareMatrix m ℚ) (u' v' : SquareMatrix m ℝ)
theorem complexMatrix_mul : hMem8 (u * v) = hMem8 u * hMem8 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexCast_add : hMem8 (u + v) = hMem8 u + hMem8 v := Matrix.map_add _ Rat.cast_add _ _
theorem complexCast_sub : hMem8 (u - v) = hMem8 u - hMem8 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem complexCast_zero : hMem8 (0 : SquareMatrix m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem complexCast_transpose : hMem8 uᵀ = (hMem8 u)ᵀ := rfl
theorem complexMatrix_injective : Function.Injective (hMem8 : SquareMatrix m ℚ → _) := map_injective Rat.cast_injective
def local_rules : SquareMatrix m ℝ →+* SquareMatrix m ℂ := ofRealHom.mapMatrix
theorem localRules_injective : Function.Injective (local_rules : SquareMatrix m ℝ → _) := map_injective ofReal_injective
theorem realToComplex_realCast : local_rules (realSquareMatrix u) = hMem8 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem localRules_transpose : local_rules u'ᵀ = (local_rules u')ᵀ := rfl
theorem realToComplex_trace : (local_rules u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem complexCast_linear_combination (x : Vec2 D.n ℚ) : hMem8 (∑ k, x k • ϱ k) = complexRho ϱ (padicVal ℂ x) := by ext; simp [hMem8, complexRho, padicVal, Matrix.sum_apply]
theorem localRules_sum_eq_complexRho (x : Vec2 D.n ℝ) : local_rules (∑ k, x k • realSquareMatrix (ϱ k)) = complexRho ϱ (permutationTags x) := by ext; simp [local_rules, hMem8, realSquareMatrix, complexRho, permutationTags, Matrix.sum_apply]
theorem complexRho_single (i) : complexRho ϱ (Pi.single i 1) = hMem8 (ϱ i) := by simp [complexRho, Pi.single_apply]
theorem ratToComplex_single {k : ℕ} (i : Fin k) : padicVal ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [padicVal, Pi.single_apply, apply_ite]
theorem galois_comp_ratVector {k : ℕ} (σ : IsIntegralAutomorph) (x : Vec2 k ℚ) : σ ∘ padicVal ℂ x = padicVal ℂ x := funext fun _ => map_ratCast σ _
theorem galois_comp_ratMatrix_mulVec {k l : ℕ} (σ : IsIntegralAutomorph) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (hMem8 t *ᵥ x) = hMem8 t *ᵥ σ ∘ x := Top.U.signMatrix σ x
theorem complexCast_mulVec_ratVector {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : hMem8 t *ᵥ padicVal ℂ x = padicVal ℂ (t *ᵥ x) := Top.U.ratCastMatrix_mulVec t x
theorem permutationTags_map {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : permutationTags (reindexRat t x) = hMem8 t *ᵥ permutationTags x :=
  funext fun i => by simp [permutationTags, reindexRat, hMem8, mulVec, dotProduct]
def matrixRingEquiv (σ : IsIntegralAutomorph) : weights5 ι ≃+* weights5 ι := σ.mapMatrix
theorem matrix_map_eq_galoisMatrix (σ : IsIntegralAutomorph) (Y : weights5 ι) : Y.map σ = matrixRingEquiv σ Y := rfl
theorem galoisMatrix_smul (σ : IsIntegralAutomorph) (w : ℂ) (Y : weights5 ι) : matrixRingEquiv σ (w • Y) = σ w • matrixRingEquiv σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem galoisMatrix_apply_symm (σ : IsIntegralAutomorph) (Y : weights5 ι) : matrixRingEquiv σ (matrixRingEquiv σ.symm Y) = Y := (matrixRingEquiv σ).apply_symm_apply Y
theorem galoisMatrix_symm_apply (σ : IsIntegralAutomorph) (Y : weights5 ι) : matrixRingEquiv σ.symm (matrixRingEquiv σ Y) = Y := (matrixRingEquiv σ).symm_apply_apply Y
theorem galoisMatrix_diagonal (σ : IsIntegralAutomorph) (d : ι → ℂ) : matrixRingEquiv σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem galoisMatrix_blockProjection (σ : IsIntegralAutomorph) (U : Finset ι) : matrixRingEquiv σ (blockProjectionMatrix U) = blockProjectionMatrix U := by simp [blockProjectionMatrix, galoisMatrix_diagonal, apply_ite σ]
theorem galoisMatrix_degreeDiagonal (σ : IsIntegralAutomorph) (d : ι → ℤ) : matrixRingEquiv σ (degree4 d) = degree4 d := by simp [degree4, galoisMatrix_diagonal]
theorem galoisMatrix_trace (σ : IsIntegralAutomorph) (Y : weights5 ι) : (matrixRingEquiv σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem star_map_smul_one (w : ℂ) : (w • (1 : weights5 ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem blockProjection_idempotent (U : Finset ι) : blockProjectionMatrix U * blockProjectionMatrix U = blockProjectionMatrix U := by
  rw [blockProjectionMatrix, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem totalVariationDistance_eq (U : Finset ι) : totalVariationDistance U = 1 - (blockProjectionMatrix U + blockProjectionMatrix U) := by
  rw [totalVariationDistance, blockProjectionMatrix, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem reflection_mul_self (U : Finset ι) : totalVariationDistance U * totalVariationDistance U = 1 := by
  rw [totalVariationDistance, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem commute_tvd_iff_commute_projection {U : Finset ι} {Y : weights5 ι} : Y * totalVariationDistance U = totalVariationDistance U * Y ↔ Y * blockProjectionMatrix U = blockProjectionMatrix U * Y := by
  rw [totalVariationDistance_eq, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem blockProjection_entries_mem (U : Finset ι) : IsIntegralMatrix2 E (blockProjectionMatrix U) := fun p q => by
  rw [blockProjectionMatrix, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem intertwines_blockProjection {U : Finset ι} {e : SquareMatrix m ℚ} (r : Intertwines β (blockProjectionMatrix U) e) : Q β (fun _ => blockProjectionMatrix U) (hMem8 e) := (Q.embed2 r).congr fun σ => galoisMatrix_blockProjection σ U
variable (ρ) in
def bracket2 (σ : IsIntegralAutomorph) (x : Vec2 D.n ℂ) : weights5 ι := matrixRingEquiv σ (ρ (σ.symm ∘ x))
theorem galoisTwist_eq_sum (σ : IsIntegralAutomorph) (x) : bracket2 ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [bracket2, ← matrix_map_eq_galoisMatrix, map_eq_sum_single ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem intertwines_galoisTwist (r : ∀ k, Intertwines β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => bracket2 ρ σ x) (complexRho ϱ x) :=
  (Q.sum2 (fun k => Q.embed2 (r k)) x).congr fun σ => (galoisTwist_eq_sum σ x).symm
section
variable (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ)
include R
theorem digitLinearCombo_ad (σ x y) : bracket2 ρ σ (ad D.L ℂ x *ᵥ y) = bracket2 ρ σ x * bracket2 ρ σ y - bracket2 ρ σ y * bracket2 ρ σ x := by
  simp only [bracket2, comp_ad_mulVec, R.lie, map_sub, map_mul]
theorem eq_of_galoisTwist_eq {x y} (e : ∀ σ, bracket2 ρ σ x = bracket2 ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((matrixRingEquiv σ.symm).injective (e σ.symm)))
theorem ratVector_eq_of_rho_eq {x y} (e : ρ (padicVal ℂ x) = ρ (padicVal ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (eq_of_galoisTwist_eq R (x := padicVal ℂ x) (y := padicVal ℂ y) fun σ => by rw [bracket2, bracket2, galois_comp_ratVector, galois_comp_ratVector, e]) k)
theorem galoisTwist_skew_adjoint (δ : ℂ) (σ x) : (bracket2 ρ (postcomposeConjugation σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * bracket2 ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.fiberPerm (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.partitionEntropy _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [galoisTwist_eq_sum, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, postcomposeConjugation σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem mem_iff_commute_digitLinearCombo {σ : IsIntegralAutomorph} {C : weights5 ι} : fiberTranslationCentralizer 𝔪 (matrixRingEquiv σ.symm C) ↔ ∀ x, C * bracket2 ρ σ x = bracket2 ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, galoisMatrix_apply_symm] using! congrArg (matrixRingEquiv σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [bracket2, symm_comp_comp, map_mul, galoisMatrix_symm_apply] using congrArg (matrixRingEquiv σ.symm) (k (σ ∘ x))
theorem index_nonempty2 : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure AlgebraicTermData : Prop where
  hFinMod : termModel J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.Frame2 β γ K
  auxWidth : Q β (fun σ => σ α • 1) (hMem8 a)
  hOrderAux : hMem8 ψ = ReducedFourVertexData β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : IsIntegralAutomorph, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : IsIntegralAutomorph) p, star (σ (δ * h p)) = -σ (δ * h p)
  scaledMem2 : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : IsIntegralAutomorph) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem codeBit_closed (M : termModel J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : GaloisTraceDual E), ∃ γ α δ, AlgebraicTermData J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, hScaledNOneLe, hANOneLeCapacity, hIndexCardLe, hCostLeSize, hSizeLeTwoPow, hFirstBound, hSecondBound, hBBound, hCw, c1, c2, hFinitenessBranch⟩ := M.fr
  have s := M.hControl5.1.mem.2.1.2.2
  have k := M.hControl5.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨hScaledNOneLe, hANOneLeCapacity, hIndexCardLe, hCostLeSize⟩, (Q.embed2 hFirstBound).congr fun σ => (galoisMatrix_smul σ _ _).trans (by rw [map_one]),
    hSizeLeTwoPow.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨hSecondBound, hCw⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem hBBound (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem hBBound (k p).1, hFinitenessBranch⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (hScaledNOneLe q p)).2]
  rfl
namespace AlgebraicTermData
variable (k : AlgebraicTermData J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem realMatrix (x) : Q β (fun σ => bracket2 ρ σ x) (complexRho ϱ x) := intertwines_galoisTwist k.hFinMod.rho2 x
theorem evalMatrix : Q β (fun σ => I • degree4 fun p => 2 * n σ + 1 - 2 * ν σ p) (local_rules (matrix_point_norm_two_sided ϱ z J)) := fun σ => (k.hFinMod.isImagEigen σ).2
theorem exists_imaginary_scalar_relation : ∃ w : IsIntegralAutomorph → ℝ, Q β (fun σ => (I * w σ) • 1) (local_rules z) := by
  choose w e using fun σ => (k.hFinMod.isImagEigen σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem commute_of_scalar_relation {w : IsIntegralAutomorph → ℂ} {b : SquareMatrix m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem cast_finrank_pos (σ : IsIntegralAutomorph) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem complexRho_ad (x y) : complexRho ϱ (ad D.L ℂ x *ᵥ y) = complexRho ϱ x * complexRho ϱ y - complexRho ϱ y * complexRho ϱ x :=
  k.f.ext (k.realMatrix _) (((k.realMatrix x).mul (k.realMatrix y)).sub2 ((k.realMatrix y).mul (k.realMatrix x))) fun σ => digitLinearCombo_ad k.hFinMod.hControl5.1 σ x y
theorem fiberPerm (x) : (complexRho ϱ x)ᵀ * hMem8 ψ + hMem8 ψ * complexRho ϱ x = 0 := by
  rw [k.hOrderAux]; exact galoisForm_skew (k.realMatrix x) fun σ => galoisTwist_skew_adjoint k.hFinMod.hControl5.1 δ σ x
theorem countable_algebraicClosure_rat (e : c * hMem8 a = hMem8 a * c) : ∃ X, Q β X c := ⟨_, k.f.stabilizer_proj_eq_of_cond_indep k.pr k.auxWidth e⟩
theorem exists_scalar_of_commute (u : Q β X c) (e : ∀ x, c * complexRho ϱ x = complexRho ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.hFinMod.hControl5.2 _ ((mem_iff_commute_digitLinearCombo k.hFinMod.hControl5.1).2 fun x => k.f.inj (u.mul (k.realMatrix x)) ((k.realMatrix x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← galoisMatrix_apply_symm σ (X σ), q, galoisMatrix_smul, map_one]⟩
theorem rational_projector_properties {U : Finset ι} {e : SquareMatrix m ℚ} (r : Intertwines β (blockProjectionMatrix U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := intertwines_blockProjection r
  refine ⟨complexMatrix_injective ((complexMatrix_mul _ _).trans (k.f.ext (q.mul q) q fun _ => blockProjection_idempotent U)), complexMatrix_injective ?_, complexMatrix_injective (by
    rw [complexMatrix_mul, complexMatrix_mul, k.commute_of_scalar_relation k.auxWidth q])⟩
  rw [complexMatrix_mul, complexMatrix_mul, complexCast_transpose, k.hOrderAux, ← mul_one (_ * ReducedFourVertexData _ _ _), transpose_mul_form_mul .one2 q, ← one_mul (ReducedFourVertexData β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), transpose_mul_form_mul q .one2]
  simp [blockProjectionMatrix, mul_comm]
end AlgebraicTermData
end PureShimura2.LieFrameReduction.S
