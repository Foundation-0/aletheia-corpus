/- Reading edition
Proves evalRow and ker_trunc_inv_sym_pow identities, then bounds monomial shift spans
and, for invertible g and shift-stable exact-comap families, shiftMatrix meets.
-/

module

public import P.Auxiliary.E.EvaluationBoundsForGradedFamilies
public import P.Auxiliary.T.TruncatedSymmetricPowerKernels
import P.Auxiliary.M.MatrixExactnessInSubmoduleSystems

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace MonotoneStepFamilies
open SubmoduleModel.Sub FiniteRankModel PolynomialTruncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem mult_matrix_add (p q : K[X]) (e e' : ℕ) : multMatrix (p + q) e e' = multMatrix p e e' + multMatrix q e e' := by
  ext i j
  simp [multMatrix, add_mul]

theorem mult_matrix_C_mul (c : K) (p : K[X]) (e e' : ℕ) : multMatrix (C c * p) e e' = c • multMatrix p e e' := by
  ext i j
  simp [multMatrix, mul_assoc]

theorem homogeneous_val_X_pow (p : K × K) {d j : ℕ} (h : j ≤ d) : PolynomialAction2.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [PolynomialAction2.val_eq_sum_coeff, Finset.sum_eq_single ⟨j, by omega⟩ (fun i _ hi => ?_) (by simp)]
  · simp
  · rw [coeff_X_pow, ite_eq_right fun h' => hi (Fin.ext h'), mul_zero]

theorem eval_row_mul_mult_matrix (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    evalRow p e' * multMatrix q e e' = PolynomialAction2.val p m q • evalRow p e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  obtain rfl : e' = m + d + 1 := by omega
  have hj : (j : ℕ) ≤ d := Nat.lt_succ_iff.1 j.2
  have h := PolynomialAction2.val_mul p hq ((natDegree_X_pow_le (j : ℕ)).trans hj)
  rw [PolynomialAction2.val_eq_sum_coeff, homogeneous_val_X_pow p hj] at h
  exact h

theorem exists_monomial_val_ne_zero {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, PolynomialAction2.val p m (X ^ j) ≠ 0 := by
  by_cases h : p.1 = 0
  · refine ⟨0, m.zero_le, ?_⟩
    rw [homogeneous_val_X_pow p m.zero_le, pow_zero, one_mul]
    exact pow_ne_zero _ fun h₂ => hp (Prod.ext h h₂)
  · exact ⟨m, le_rfl, by simp [homogeneous_val_X_pow p le_rfl, h]⟩

theorem exists_linear_form_decomposition {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = linearForm g 0 * u + C c * linearForm g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := PolynomialAction2.exists_symPowMatrix_preimage hg (PolynomialAction2.coeffVector (n + 2) p)
  rw [PolynomialAction2.symPowMatrix_mulVec_eq_coeffVector] at hy
  have deg : p.degree < (n + 2 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  refine ⟨_, y 0, natDegree_le_iff_degree_le.2
    (Order.le_of_lt_succ (PolynomialAction2.degree_symPow_expansion_lt g fun j : Fin (n + 1) => y j.succ)), ?_⟩
  rw [PolynomialAction2.eq_of_coeffVector_eq deg (PolynomialAction2.degree_symPow_expansion_lt g y) hy, Fin.sum_univ_succ, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show n + 2 - 1 - (j + 1) = n + 1 - 1 - j by omega]
    ring
  · simp

theorem ker_trunc_inv_sym_pow {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q m : ℕ) :
    comap2 (truncInvSymPow g q (m + q)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (multMatrix (linearForm g 0 ^ q) m (m + q)) := by
  refine comap_bot_eq_map_top_of_exact ?_ fun x hx => ?_
  · ext i j
    exact congrFun (PolynomialAction2.truncInvSymPow_linearForm_mul_eq_zero hg q (PolynomialAction2.degree_X_pow_fin_lt j)) i
  · obtain ⟨f, hf, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector x
    obtain ⟨u, hu, rfl⟩ := PolynomialAction2.factor_of_truncInvSymPow_eq_zero hg hf hx
    exact ⟨_, PolynomialAction2.multMatrix_mulVec_coeffVector _ hu _⟩

section GeneratedSubmodules
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem generated_iInf (h : ∀ j, SubmoduleModel.Generated 𝒰 ι (A j)) : SubmoduleModel.Generated 𝒰 ι (⨅ j, A j : M.Sub ι) :=
  Finset.inf_univ_eq_iInf A ▸ SubmoduleModel.Generated.finset_inf _ fun j _ => h j

theorem generated_iSup (h : ∀ j, SubmoduleModel.Generated 𝒰 ι (A j)) : SubmoduleModel.Generated 𝒰 ι (⨆ j, A j : M.Sub ι) :=
  Finset.sup_univ_eq_iSup A ▸ SubmoduleModel.Generated.finset_sup2 _ fun j _ => h j
end GeneratedSubmodules

variable {e e' e'' : ℕ}

def monomialShiftSpan (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (multMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem shift_span_le (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (multMatrix (X ^ i) e e') ≤ B) : monomialShiftSpan A e' ≤ B :=
  iSup_le fun i => h i (by have := i.2; omega)

theorem map_mult_matrix_le_shift_span {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (multMatrix p e e') ≤ monomialShiftSpan A e' := by
  have sum : multMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • multMatrix (X ^ i) e e' := by
    ext i j
    conv_lhs => rw [multMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, multMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [sum]
  refine map_sum_le2 _ _ fun i hi => (map_smul_matrix_le _ _ _).trans ?_
  exact le_iSup_of_le (α := M.Sub _) ⟨i, by have := Finset.mem_range.1 hi; omega⟩ le_rfl

theorem shift_span_self (A : M.Sub (Fin e)) : monomialShiftSpan A e = A := by
  refine le_antisymm (shift_span_le le_rfl fun i hi => ?_) ?_
  · rw [show i = 0 by omega, pow_zero, mulMatrix_one, SubmoduleModel.Sub.map_one2]
  · simpa [mulMatrix_one] using map_mult_matrix_le_shift_span (A := A) (p := 1) (e' := e) (by simp)

theorem shift_span_bot (e e' : ℕ) : monomialShiftSpan (⊥ : M.Sub (Fin e)) e' = ⊥ := by simp [monomialShiftSpan]

theorem shift_span_mono {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : monomialShiftSpan A e' ≤ monomialShiftSpan B e' :=
  iSup_mono fun _ => map_mono2 _ h

theorem shift_span_le_of_shift_stable {a : GradedSubspaceFamily M} (ha : a.IsShiftStable) (he : e ≤ e') : monomialShiftSpan (a e) e' ≤ a e' :=
  shift_span_le he fun i hi => map_poly_le_of_stable ha fun j hj => by rw [natDegree_X_pow]; omega

theorem map_shift_span_mult_matrix_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (monomialShiftSpan A e').map (multMatrix q e' e'') ≤ monomialShiftSpan A e'' := by
  refine map_le_iff_le_comap2.2 (shift_span_le he fun i hi => map_le_iff_le_comap2.1 ?_)
  rw [map_map2, mulMatrix_mul_mulMatrix q (by simpa using hi)]
  exact map_mult_matrix_le_shift_span (by have := natDegree_mul_X_pow_le q i; omega)

theorem shift_span_le_iterated (he : e ≤ e') (hMidLe : e' ≤ e'') : monomialShiftSpan A e'' ≤ monomialShiftSpan (monomialShiftSpan A e') e'' := by
  refine shift_span_le (he.trans hMidLe) fun i hi => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, i = b + a ∧ a + e ≤ e' ∧ b + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  rw [pow_add, ← mulMatrix_mul_mulMatrix _ (e' := e') (by simpa using ha), ← map_map2]
  exact (map_mono2 _ (map_mult_matrix_le_shift_span (by simpa using ha))).trans (map_mult_matrix_le_shift_span (by simpa using hb))

theorem map_shift_span_eval_row {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (monomialShiftSpan A e').map (evalRow p e') = A.map (evalRow p e) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
  apply le_antisymm
  · refine map_le_iff_le_comap2.2 (shift_span_le he fun i hi => map_le_iff_le_comap2.1 ?_)
    rw [map_map2, eval_row_mul_mult_matrix p (m := m) (by rw [natDegree_X_pow]; omega) rfl]
    exact map_smul_matrix_le _ _ _
  · obtain ⟨j, hj, val⟩ := exists_monomial_val_ne_zero hp m
    rw [← map_smul_of_isUnit val.isUnit, ← eval_row_mul_mult_matrix p (by simpa using hj) rfl, ← map_map2]
    exact map_mono2 _ (map_mult_matrix_le_shift_span (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem shift_span_succ_le_sup (j : ℕ) : monomialShiftSpan A (e + j + 1) ≤
    (monomialShiftSpan A (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (multMatrix (linearForm g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine shift_span_le (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, eq⟩ := exists_linear_form_decomposition hg (p := X ^ i) (n := j) (by rw [natDegree_X_pow]; omega)
  rw [eq, mult_matrix_add, mult_matrix_C_mul]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ (map_smul_matrix_le _ _ _))
  rw [← mulMatrix_mul_mulMatrix _ (e' := e + j) (by omega), ← map_map2, shiftMatrix_eq_multMatrix]
  exact map_mono2 _ (map_mult_matrix_le_shift_span (by omega))

theorem comap_linear_pow_shift_range_le (n : ℕ) :
    comap2 (multMatrix (linearForm g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) e) := by
  have hp : firstRowKernelVector g ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₁, neg_eq_zero.1 h₀])
  have ker : ∀ d, (⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) d) = comap2 (evalRow (firstRowKernelVector g) (d + 1)) ⊥ := fun d => by
    rw [comap_evalRow_bot_eq_map_shiftMatrix hp, firstRowKernelVector, neg_neg]
  have val : PolynomialAction2.val (firstRowKernelVector g) n (linearForm g 1 ^ n) ≠ 0 := by
    rw [PolynomialAction2.val_linearForm_pow]
    refine pow_ne_zero _ fun h => hg ?_
    rw [Matrix.det_fin_two]
    simp only [firstRowKernelVector] at h
    linear_combination h
  rw [ker, ker, comap_comap2, eval_row_mul_mult_matrix _ (PolynomialAction2.natDegree_linear_form_pow_le g 1 n) (by omega),
    comap_smul_of_isUnit val.isUnit]

theorem shift_span_inf_shift_le {a : GradedSubspaceFamily M} (ha : a.IsShiftStable) (sat : ExactPolynomialComap a (linearForm g 1) 1) (e j : ℕ) :
    monomialShiftSpan (a e) (e + j + 1) ⊓ (a (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (monomialShiftSpan (a e) (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) := by
  have hl : (g 0 0, g 0 1) ≠ 0 := fun h => hg (by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁])
  have low := map_mono2 (shiftMatrix (g 0 0) (g 0 1) (e + j)) (shift_span_le_of_shift_stable ha (Nat.le_add_right e j))
  refine (inf_le_inf_right _ (shift_span_succ_le_sup hg j)).trans ((sup_inf_assoc_of_le _ low).trans_le (sup_le le_rfl ?_))
  rcases e with _ | d
  · rw [eq_of_isEmpty (a 0) ⊥, SubmoduleModel.Sub.map_bot2, bot_inf_eq]
    exact bot_le
  rintro _ ⟨⟨f, hf, rfl⟩, f₁, hf₁, e₁⟩
  have deg := PolynomialAction2.natDegree_linear_form_pow_le g 1
  have hForm0DegLe := PolynomialAction2.natDegree_linear_form_le_one g 0
  have hForm1DegLe := PolynomialAction2.natDegree_linear_form_le_one g 1
  obtain ⟨f₂, -, rfl⟩ : f ∈ ((⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) d)).1 := by
    have := comap_linear_pow_shift_range_le (M := M) hg (e := d) (j + 1)
    rw [show d + (j + 1) = d + 1 + j by omega] at this
    exact this (mem_comap2.2 ⟨f₁, mem_top2 _, e₁⟩)
  have comm : multMatrix (linearForm g 1 ^ (j + 1)) (d + 1) (d + 1 + j + 1) * shiftMatrix (g 0 0) (g 0 1) d =
      shiftMatrix (g 0 0) (g 0 1) (d + 1 + j) * multMatrix (linearForm g 1 ^ (j + 1)) d (d + 1 + j) := by
    rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ (by have := natDegree_linear_le_one (g 0 0) (g 0 1); omega),
      mulMatrix_mul_mulMatrix _ (by have := deg (j + 1); omega), mul_comm]
  rw [matrixAction_comp_apply, comm, ← matrixAction_comp_apply] at e₁ ⊢
  have e₂ : f₁ = matrixAction M.W (multMatrix (linearForm g 1 ^ (j + 1)) d (d + 1 + j)) f₂ :=
    sub_eq_zero.1 (mem_bot2.1 ((GradedSaturation.comap_shiftMatrix_bot hl _).le (mem_comap2.2 (mem_bot2.2 (by rw [map_sub, e₁, sub_self])))))
  have hf₂ : f₂ ∈ (a d).1 := ((sat.pow (j + 1)).comap_eq d _ (by omega)).le (mem_comap2.2 (e₂ ▸ hf₁))
  refine ⟨_, ?_, rfl⟩
  rw [pow_succ, ← mulMatrix_mul_mulMatrix _ (e' := d + 1) (by omega), ← matrixAction_comp_apply]
  exact map_mult_matrix_le_shift_span (by have := deg j; omega) ⟨_, (sat.comap_eq d _ rfl).ge hf₂, rfl⟩
end Pair

end MonotoneStepFamilies
end LocalModels
end AuxiliaryTheory
