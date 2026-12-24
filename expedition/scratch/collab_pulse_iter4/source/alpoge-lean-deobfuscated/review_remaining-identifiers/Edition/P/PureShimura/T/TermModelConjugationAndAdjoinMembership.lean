/- Reading edition
Shows term models are stable under suitable conjugation, that a Galois-determined
eigenvalue forces membership in a rational adjoin algebra, and derives a bound proposition
from the cut hypotheses.
-/

import P.PureShimura.G.GaloisTwistedRepresentationLemmas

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

theorem termModel_conj (M : termModel J E h ν 𝔪 ρ β ϱ ψ a z n) {G G' : weights5 ι} (o : IsAdmissibleConjugator E h ν 𝔪 G G') (R : IsRootOfBoundedPoly D J E h ν 𝔪 (powAct ρ G G')) :
    termModel J E h ν 𝔪 (powAct ρ G G') (G' * β) ϱ ψ a z n := by
  obtain ⟨K, γ, α, δ, hbMem11, hbSpec17, hFirstCardLe, hFirstCostLe, hFirstSizeLe, hFirstBound, hSecondBound⟩ := M.fr
  obtain ⟨i, hOmegaMem12, hInvProp2, hOneLeCo⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  refine ⟨⟨R, M.hControl5.2⟩, ⟨K, γ * G, α, δ, mul_mem_of_entries_mem2 hInvProp2 hbMem11, mul_mem_of_entries_mem2 hbSpec17 hOmegaMem12, fun t u => ?_, ?_, ?_, ?_, hSecondBound⟩, fun j => ?_, fun σ =>
    ⟨(M.isImagEigen σ).1.imp fun c e => ?_, ?_⟩, M.killingMatrix2⟩
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), hFirstCardLe]
    split_ifs with d
    · rw [d, one_mul, matrix_map_eq_galoisMatrix, matrix_map_eq_galoisMatrix, ← map_mul, i', map_one]
    · simp
  · rwa [Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · have : G'ᴴ * diagonal (δ • h) * G' = diagonal (δ • h) := by
      rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
      conv_lhs => rw [← hOneLeCo, ← mul_assoc, ← mul_assoc, ← conjTranspose_mul, mul_assoc _ G, i, conjTranspose_one, one_mul, mul_one]
    rwa [conjTranspose_mul, Matrix.mul_assoc βᴴ, ← Matrix.mul_assoc _ G', Matrix.mul_assoc βᴴ, this]
  · rw [Intertwines, Matrix.mul_assoc, hFirstBound]; simp
  · rw [Intertwines, Matrix.mul_assoc, M.rho2 j, show powAct ρ G G' _ = G' * (ρ (Pi.single j 1) * G) from rfl, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc G, i, Matrix.one_mul]
  · rw [Matrix.map_mul, Matrix.mul_assoc, e, Matrix.mul_smul]
  · have u : G' * degree4 (ν σ) = degree4 (ν σ) * G' := by
      linear_combination (norm := noncomm_ring) i' * degree4 (ν σ) * G' - G' * degree4 (ν σ) * i - G' * o.stabilizer_proj_eq_of_cond_indep σ * G'
    rw [Matrix.map_mul, Matrix.mul_assoc, (M.isImagEigen σ).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    ext p q
    have := congrArg σ (congrFun₂ u p q)
    simp only [degree4, ← diagonal_smul, mul_diagonal, diagonal_mul, map_mul, map_intCast, map_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢
    push_cast
    linear_combination -2 * I * this
theorem mem_adjoin_of_galois_determined_eigen (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ) (K : GaloisTraceDual E) {ω ω' : SquareMatrix D.n ℚ} {f f' : ℂ} (b : ∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x)
    (b' : ∀ x, ρ (hMem8 ω' *ᵥ x) = f' • ρ x) (u : f ∈ E) (u' : f' ∈ E) (e : ∀ σ τ : IsIntegralAutomorph, σ f = τ f → σ f' = τ f') :
    ω' ∈ Algebra.adjoin ℚ {ω} := by
  obtain ⟨p, k⟩ := exists_interpolating_poly fun t u => e (K.s t) (K.s u)
  refine dual_apply_sum_mul_eval (p := p) (ext_iff_mulVec.2 fun x => eq_of_galoisTwist_eq R fun σ => show bracket2 ρ σ (hMem8 ω' *ᵥ x) = bracket2 ρ σ (p.aeval (hMem8 ω) *ᵥ x) from ?_)
  obtain ⟨t, d⟩ := K.cast_val_of_dvd σ
  rw [bracket2, galois_comp_ratMatrix_mulVec, b', galoisMatrix_smul, d _ u', ← k, ← d _ u, ← bracket2]
  clear k
  induction p using Polynomial.induction_on generalizing x with
  | C w => rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, bracket2, bracket2, comp_smul2, map_smul, galoisMatrix_smul,
      σ.apply_symm_apply, Polynomial.eval_C]
  | add p q v w => rw [Polynomial.eval_add, add_smul, v, w, map_add, add_mulVec]; simp only [galoisTwist_eq_sum, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  | monomial j w v => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec, ← v, bracket2, bracket2, galois_comp_ratMatrix_mulVec, b, galoisMatrix_smul,
      smul_smul, Polynomial.eval_mul_X]
theorem derive_bound_from_cut (lieCenter : IntegralPreimagesAndRealScalarGenerators) (cut : EquationHeightBound) : TermModelProperties := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M => by
  obtain ⟨K, γ, α, δ, k⟩ := codeBit_closed M
  have R := M.hControl5.1
  have s := R.mem.2.1.2.2
  have := R.mem.2.1.1
  have := index_nonempty2 R
  obtain ⟨w, exists_imaginary_scalar_relation⟩ := k.exists_imaginary_scalar_relation
  obtain ⟨-, c1, c2⟩ := lieCenter D J E ι h ν 𝔪 ρ R
  obtain ⟨ω, hOmegaMem12, hInvProp2⟩ := c2 _ (mul_mem k.al.1 k.al.1) (by rw [star_mul', k.al.2, neg_mul_neg])
  have hConjNeg : ∀ σ, postcomposeConjugation σ α = -σ α := fun σ => (s σ α k.al.1).2.symm.trans (by rw [k.al.2, map_neg])
  refine ⟨fun G G' o => termModel_conj M o ((cut D J E ι h ν 𝔪 ρ R).1 G G' o), fun _ => k.f.exists_rat_matrix_intertwining, fun i j => ⟨complexMatrix_injective ?_, complexMatrix_injective ?_, complexMatrix_injective ?_⟩,
    ⟨complexMatrix_injective ?_, fun d => ?_, complexMatrix_injective ?_, (k.f.irreducible_minpoly k.al.1 k.pr k.auxWidth).1, localRules_injective ?_, ?_, ω, hOmegaMem12, fun i => complexMatrix_injective ?_, fun ω' o => ?_⟩,
    fun d => ?_, fun c u v => ?_, k.f.posDef_mul_exp_half_pi ((realToComplex_realCast ψ).trans k.hOrderAux) k.sd k.evalMatrix k.sg⟩
  · rw [complexCast_sub, complexMatrix_mul, complexMatrix_mul, complexCast_linear_combination, ← complexRho_single, ← complexRho_single, ← k.complexRho_ad]
    exact congrArg _ (funext fun l => (ad_single_single i j l).trans (Rat.cast_intCast _).symm)
  · rw [complexCast_add, complexMatrix_mul, complexMatrix_mul, complexCast_transpose, complexCast_zero, ← complexRho_single, k.fiberPerm]
  · rw [complexMatrix_mul, complexMatrix_mul, ← complexRho_single, k.commute_of_scalar_relation k.auxWidth (k.realMatrix _)]
  · rw [show hMem8 ψᵀ = (hMem8 ψ)ᴴ from Matrix.ext fun _ _ => (star_ratCast _).symm, show hMem8 (-ψ) = -hMem8 ψ from
      Matrix.map_neg _ Rat.cast_neg _, k.hOrderAux, galoisForm_conjTranspose, ← add_eq_zero_iff_eq_neg, galoisForm_add]
    simp only [ReducedFourVertexData, diagonal_conjTranspose, diagonal_add, Pi.star_apply, k.sd, neg_add_cancel, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul, Finset.sum_const_zero]
  · have := congrArg det (k.f.galoisForm_inverse (X := fun σ => diagonal fun p => (σ (δ * h p))⁻¹) (Y := fun σ => diagonal fun p => σ (δ * h p))
      fun σ => by simp only [diagonal_mul_diagonal, inv_mul_cancel₀ (k.cast_finrank_pos σ _), diagonal_one])
    rw [← k.hOrderAux, det_mul, show (hMem8 ψ).det = _ from ((Rat.castHom ℂ).map_det ψ).symm, d] at this
    simp at this
  · rw [complexCast_add, complexMatrix_mul, complexMatrix_mul, complexCast_transpose, complexCast_zero, k.hOrderAux]
    exact galoisForm_skew k.auxWidth fun σ => by simp [hConjNeg]
  · rw [map_add, map_mul, map_mul, localRules_transpose, realToComplex_realCast, map_zero, k.hOrderAux]
    exact galoisForm_skew exists_imaginary_scalar_relation fun σ => by
      rw [k.f.real_ceiling_bound exists_imaginary_scalar_relation σ, show (((I * w σ) • (1 : weights5 ι)).map star)ᵀ = _ from conjTranspose_smul (I * w σ) (1 : weights5 ι)]; simp
  · obtain ⟨p, e⟩ := k.f.exists_poly_of_scalar k.pr k.auxWidth exists_imaginary_scalar_relation fun t => ⟨_, rfl⟩
    exact dual_apply_sum_mul_eval (p := p) (e.trans (congrArg (p.aeval ·) (realToComplex_realCast a).symm))
  · rw [complexCast_linear_combination, complexMatrix_mul, complexMatrix_mul, ← complexRho_single]
    refine k.f.ext (k.realMatrix _) ((k.auxWidth.mul k.auxWidth).mul (k.realMatrix _)) fun σ => ?_
    rw [show (padicVal ℂ fun l => ω l i) = hMem8 ω *ᵥ Pi.single i 1 from (mulVec_single_one (hMem8 ω) i).symm, bracket2, bracket2, galois_comp_ratMatrix_mulVec, hInvProp2, galoisMatrix_smul]
    simp [smul_smul]
  · obtain ⟨f, f1, f2, hFSpec⟩ := c1 ω' o
    refine mem_adjoin_of_galois_determined_eigen R K hInvProp2 hFSpec (mul_mem k.al.1 k.al.1) f1 fun σ τ e => ?_
    rw [map_mul, map_mul, mul_self_eq_mul_self_iff, ← hConjNeg] at e
    exact e.elim (k.pr _ _ · f f1) fun e => (k.pr _ _ e f f1).trans ((s τ f f1).2.symm.trans (congrArg τ f2))
  · obtain ⟨b, hbMem11, hbSpec17⟩ := R.mem.2.1.2.1
    have : α = 0 := (smul_eq_zero.1 (k.f.inj k.auxWidth .topPath ((congrArg hMem8 d).trans complexCast_zero) (.refl ℂ))).resolve_right one_ne_zero
    exact hbSpec17 (conj_eq_iff_im.1 (k.pr starRingAut (.refl ℂ) (by simp [this]) b hbMem11))
  · obtain ⟨X, q⟩ := k.countable_algebraicClosure_rat (c := hMem8 c) (by rw [← complexMatrix_mul, u, complexMatrix_mul])
    obtain ⟨p, e⟩ := k.f.exists_poly_of_scalar k.pr k.auxWidth q fun t => k.exists_scalar_of_commute q (fun x => by
      simp only [complexRho, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← complexMatrix_mul, v]) _
    exact dual_apply_sum_mul_eval e
end PureShimura2.LieFrameReduction.S
