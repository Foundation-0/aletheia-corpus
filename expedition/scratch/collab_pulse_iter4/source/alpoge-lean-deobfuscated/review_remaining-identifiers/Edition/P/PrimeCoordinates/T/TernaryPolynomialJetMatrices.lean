/- Reading edition
Maps ternary polynomials into bivariate polynomials with degree-bounded coefficients,
defines jet coefficient matrices and block submodule systems, and shows linear-form
multiples land in prescribed block subobjects.
-/

module
public import P.PrimeCoordinates.T.TernarySymmetricPowerMatrices
public import P.PrimeCoordinates.C.CodimensionProfileInequalities
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ}

def jets (H : Matrix (Fin 3) (Fin 3) K) : TernaryPolynomial K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem jets_linear_form (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : jets H (ratio_scalar_descends l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [jets, ratio_scalar_descends, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add]
  ring

private theorem natDegree_coeff_mul_le {P Q : K[X][X]} (hP : ∀ d, (P.coeff d).natDegree ≤ d)
    (hQ : ∀ d, (Q.coeff d).natDegree ≤ d) (d : ℕ) : ((P * Q).coeff d).natDegree ≤ d := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x hx => natDegree_mul_le.trans
    ((add_le_add (hP _) (hQ _)).trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx).le)
theorem natDegree_jets_coeff_le (H : Matrix (Fin 3) (Fin 3) K) (F : TernaryPolynomial K) (d : ℕ) :
    ((jets H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d
  next a =>
    simp only [jets, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  next p q hp hq => rw [map_add, coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hp d) (hq d))
  next p i hp =>
    rw [map_mul]; refine natDegree_coeff_mul_le hp (fun e => ?_) d
    rcases e with _ | _ | e <;> simp [jets]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

abbrev JetCoeffIndex (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def jetCoeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → TernaryPolynomial K) : Matrix (JetCoeffIndex q) ι K := fun a j =>
  ((jets H (f j)).coeff a.1).coeff a.2
def monomialJetMatrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (JetCoeffIndex q) (WittMultiIndex n) K := jetCoeffMatrix H q fun m => ternaryMonomial K m.1

theorem monomialJetMatrix_mul_coeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → TernaryPolynomial K}
    (hf : ∀ j, (f j).IsHomogeneous n) : monomialJetMatrix H q n * coefficientMatrix f n = jetCoeffMatrix H q f := by
  ext a j
  conv_rhs => rw [jetCoeffMatrix, homogeneous_expansion (hf j)]
  simp only [Matrix.mul_apply, monomialJetMatrix, jetCoeffMatrix, coefficientMatrix, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

def blockOfSubmodules (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (JetCoeffIndex q) :=
  Truncation.blockProduct (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : JetCoeffIndex q)) fun d => A (d + 1)

theorem mem_jet_blocks_iff {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (blockOfSubmodules q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 :=
  Truncation.mem_blockProduct _

theorem jet_blocks_value_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    codim2 (blockOfSubmodules q A) = ∑ d ∈ Finset.range q, codim2 (A (d + 1)) := by
  rw [blockOfSubmodules, codim_block_product (f := fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : JetCoeffIndex q)) Function.bijective_id]
  exact Fin.sum_univ_eq_sum_range (fun d => codim2 (A (d + 1))) q

theorem iInf_jet_blocks {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, blockOfSubmodules q (A v) = blockOfSubmodules q fun e => ⨅ v, A v e := by
  simp only [blockOfSubmodules, Truncation.blockProduct, FiniteRankModel.comap_iInf2]; exact iInf_comm

theorem jets_coeff_linear_pow_factor {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : TernaryPolynomial K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (jets H (ratio_scalar_descends l ^ j * F)).coeff d = linearForm g 0 ^ j * f := by
  have hPolyEq : jets H (ratio_scalar_descends l) = X * C (C c * linearForm g 0) := by
    rw [jets_linear_form, hl]; show _ = X * C (C c * (C (g 0 0) * X + C (g 0 1))); simp; ring
  rw [map_mul, _root_.map_pow, hPolyEq, mul_pow, ← C_pow, mul_pow, ← C_pow, mul_assoc, coeff_X_pow_mul', coeff_C_mul]
  split_ifs with hjBound2
  · refine ⟨C (c ^ j) * (jets H F).coeff (d - j), PolynomialAction.degree_lt_of_natDegree_lt ?_, by ring⟩
    exact (natDegree_C_mul_le _ _).trans_lt (by have := natDegree_jets_coeff_le H F (d - j); omega)
  · exact ⟨0, by simp, by simp⟩

theorem map_monomialJetMatrix_le_jet_blocks {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (transformedStepSubmodule g z R n).map (monomialJetMatrix H q n) ≤ blockOfSubmodules q (PolynomialAction.transformedFamily g' fun j => z.step (R - j)) := by
  rw [transformedStepSubmodule, SubmoduleModel.Sub.map_map2, symPow_eq_coefficientMatrix, monomialJetMatrix_mul_coeffMatrix H q fun m => rowFormProduct_homogeneous g m]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (mem_sigmaTensor_iff _ x).1 hx
  have hsum : act2 M.W (jetCoeffMatrix H q fun m : WittMultiIndex n => rowFormProduct g m.1) x =
      ∑ m, fun a => jetCoeffMatrix H q (fun m : WittMultiIndex n => rowFormProduct g m.1) a m • x m := by
    funext a; rw [arithmeticAction_apply, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun m _ => mem_jet_blocks_iff.2 fun d => ?_
  obtain ⟨f, hf, hcoeff⟩ := jets_coeff_linear_pow_factor hl (m.1 0) (ratio_scalar_descends (g 1) ^ m.1 1 * ratio_scalar_descends (g 2) ^ m.1 2) d
  have hSmulFunEq : (fun i : Fin (d + 1) => jetCoeffMatrix H q (fun m : WittMultiIndex n => rowFormProduct g m.1) ⟨d, i⟩ m • x m) =
      PolynomialAction.coeffSmulVector ((d : ℕ) + 1) (linearForm g' 0 ^ m.1 0 * f) (x m) := by
    funext i; simp only [jetCoeffMatrix, PolynomialAction.coeffSmulVector, rowFormProduct, Fin.prod_univ_three, mul_assoc, hcoeff]
  rw [hSmulFunEq]
  refine PolynomialAction.linear_form_pow_mul_mem hg' _ (fun r hr => SubmoduleModel.Sub.le_iff_pointwise.1 (z.anti ?_) (hx' m)) hf
  linarith [(by exact_mod_cast hr : (m.1 0 : ℝ) ≤ r)]

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
