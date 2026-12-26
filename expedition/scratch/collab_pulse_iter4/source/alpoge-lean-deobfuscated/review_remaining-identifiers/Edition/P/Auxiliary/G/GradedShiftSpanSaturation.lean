/- Reading edition
Develops multiplication matrices by polynomials and the shift span of graded submodules,
with additivity, scaling, monotonicity, transitivity and evaluation compatibility, plus a
saturation result for intersections with shifted images.
-/

module
public import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.K.KernelsOfTruncatedSymmetricPowers
import P.Auxiliary.M.MatrixSplittingsAndSubmoduleExactness

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Determinant2
open SubmoduleModel.Sub FiniteRankModel Truncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem mult_matrix_add (p q : K[X]) (e e' : ℕ) : multMatrix (p + q) e e' = multMatrix p e e' + multMatrix q e e' := by
  ext r i
  simp [multMatrix, add_mul]

theorem mult_matrix_C_mul (c : K) (p : K[X]) (e e' : ℕ) : multMatrix (C c * p) e e' = c • multMatrix p e e' := by
  ext r i
  simp [multMatrix, mul_assoc]

theorem homogeneous_val_X_pow (p : K × K) {d j : ℕ} (h : j ≤ d) : PolynomialAction2.val p d (X ^ j) = p.1 ^ j * p.2 ^ (d - j) := by
  rw [PolynomialAction2.val_eq_sum_coeff,
    Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * (X ^ j : K[X]).coeff i)]
  simp [coeff_X_pow, Nat.lt_succ_of_le h]

theorem eval_row_mul_mult_matrix (p : K × K) {q : K[X]} {m e e' : ℕ} (hq : q.natDegree ≤ m) (he : e' = e + m) :
    evalRow p e' * multMatrix q e e' = PolynomialAction2.val p m q • evalRow p e := by
  subst he
  ext u ⟨i, hi⟩
  have key := PolynomialAction2.mem_and_val_mul p hq (f' := X ^ i) (d' := e - 1) (by rw [natDegree_X_pow]; omega)
  rw [homogeneous_val_X_pow p (by omega : i ≤ e - 1), PolynomialAction2.val_eq_sum_coeff p (m + (e - 1)) (q * X ^ i),
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r),
    show m + (e - 1) + 1 = e + m by omega] at key
  simp only [Matrix.mul_apply, evalRow, multMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [show e + m - 1 = m + (e - 1) by omega,
    Fin.sum_univ_eq_sum_range (fun r : ℕ => p.1 ^ r * p.2 ^ (m + (e - 1) - r) * (q * X ^ i : K[X]).coeff r), ← key]

theorem exists_monomial_val_ne_zero {p : K × K} (hp : p ≠ 0) (m : ℕ) : ∃ j ≤ m, PolynomialAction2.val p m (X ^ j) ≠ 0 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    exact ⟨m, le_rfl, by simp [homogeneous_val_X_pow, h1]⟩
  · exact ⟨0, Nat.zero_le m, by rw [homogeneous_val_X_pow p (Nat.zero_le m)]; simp [h2]⟩

theorem exists_linear_form_decomposition {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∃ (u : K[X]) (c : K), u.natDegree ≤ n ∧ p = linearForm g 0 * u + C c * linearForm g 1 ^ (n + 1) := by
  obtain ⟨y, hy⟩ := PolynomialAction2.exists_symPowMatrix_preimage hg (PolynomialAction2.conjugationEndomorphism (n + 2) p)
  rw [PolynomialAction2.symPowMatrix_mulVec_eq_coeffVector] at hy
  have hpd : p.degree < (n + 2 : ℕ) :=
    (degree_le_of_natDegree_le hp).trans_lt (by norm_cast; omega)
  have hp' := PolynomialAction2.eq_of_coeffVector_eq hpd (PolynomialAction2.degree_symPow_expansion_lt g y) hy
  refine ⟨∑ j : Fin (n + 1), C (y j.succ) * (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (n - j)), y 0, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := PolynomialAction2.natDegree_linear_form_pow_le g 0 j
    have := PolynomialAction2.natDegree_linear_form_pow_le g 1 (n - j)
    omega
  · rw [hp', Fin.sum_univ_succ, Finset.mul_sum, add_comm (C (y 0) * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, show n + 2 - 1 - ((j : ℕ) + 1) = n - j by omega, pow_succ]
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

section CMFieldProperties2
variable {𝒰 : Set (M.Sub Unit)} {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}

theorem generated_iInf (h : ∀ j, SubmoduleModel.Generated 𝒰 ι (A j)) : SubmoduleModel.Generated 𝒰 ι (⨅ j, A j : M.Sub ι) := by
  rw [← Finset.inf_univ_eq_iInf]
  exact SubmoduleModel.Generated.finset_inf _ fun j _ => h j

theorem generated_iSup (h : ∀ j, SubmoduleModel.Generated 𝒰 ι (A j)) : SubmoduleModel.Generated 𝒰 ι (⨆ j, A j : M.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact SubmoduleModel.Generated.finset_sup2 _ fun j _ => h j
end CMFieldProperties2

section Maps
variable {ι κ J : Type} [Fintype ι] [Fintype κ]

private theorem map_add_le_sup (s t : Matrix κ ι K) (B : M.Sub ι) : B.map (s + t) ≤ B.map s ⊔ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

private theorem map_smul_le (c : K) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) ≤ B.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply]
  exact Submodule.smul_mem _ c ⟨x, hx, rfl⟩

private theorem map_smul_of_ne_zero {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) (B : M.Sub ι) : B.map (c • t) = B.map t :=
  le_antisymm (map_smul_le c t B) (by simpa [smul_smul, inv_mul_cancel₀ hc] using map_smul_le c⁻¹ (c • t) B)

private theorem comap_smul_bot_of_ne_zero {c : K} (hc : c ≠ 0) (t : Matrix κ ι K) :
    comap2 (c • t) (⊥ : M.Sub κ) = comap2 t ⊥ := by
  ext x
  simp only [mem_comap2, arithmeticAction_smul_apply, val_bot2, Submodule.mem_bot, smul_eq_zero, hc, false_or]

private theorem map_sum_le_of_forall_le (s : Finset J) (t : J → Matrix κ ι K) (B : M.Sub ι) {D : M.Sub κ}
    (h : ∀ j ∈ s, B.map (t j) ≤ D) : B.map (∑ j ∈ s, t j) ≤ D := by
  refine Finset.sum_induction _ (fun t => B.map t ≤ D) (fun _ _ h₁ h₂ => ?_) (by simp) h
  exact (map_add_le_sup _ _ _).trans (sup_le h₁ h₂)
end Maps

variable {e e' e'' : ℕ}

def shiftSpan (A : M.Sub (Fin e)) (e' : ℕ) : M.Sub (Fin e') :=
  ⨆ i : Fin (e' - e + 1), A.map (multMatrix (X ^ (i : ℕ)) e e')

variable {A : M.Sub (Fin e)}

theorem le_of_component_bounds (he : e ≤ e') {B : M.Sub (Fin e')}
    (h : ∀ i, i + e ≤ e' → A.map (multMatrix (X ^ i) e e') ≤ B) : shiftSpan A e' ≤ B :=
  iSup_le fun i => h i (by omega)

theorem map_mult_matrix_le_shift_span {p : K[X]} (hp : p.natDegree + e ≤ e') : A.map (multMatrix p e e') ≤ shiftSpan A e' := by
  have hmul : multMatrix p e e' = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • multMatrix (X ^ i) e e' := by
    ext r j
    simp only [multMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, coeff_C_mul]
  rw [hmul]
  refine map_sum_le_of_forall_le _ _ _ fun i hi => (map_smul_le _ _ _).trans ?_
  exact le_iSup_of_le (⟨i, by simp at hi; omega⟩ : Fin (e' - e + 1)) le_rfl

theorem shift_span_self (A : M.Sub (Fin e)) : shiftSpan A e = A := by
  refine le_antisymm (le_of_component_bounds le_rfl fun i hi => ?_) ?_
  · obtain rfl : i = 0 := by omega
    rw [pow_zero, mulMatrix_one, SubmoduleModel.Sub.map_one2]
  · simpa [mulMatrix_one] using map_mult_matrix_le_shift_span (A := A) (p := 1) (e' := e) (by simp)

theorem shift_span_bot (e e' : ℕ) : shiftSpan (⊥ : M.Sub (Fin e)) e' = ⊥ :=
  bot_unique (iSup_le fun _ => (SubmoduleModel.Sub.map_bot2 _).le)

theorem shift_span_mono {A B : M.Sub (Fin e)} (h : A ≤ B) (e' : ℕ) : shiftSpan A e' ≤ shiftSpan B e' :=
  iSup_mono fun _ => SubmoduleModel.Sub.map_mono2 _ h

theorem shift_span_le_of_shift_stable {a : StructuralData M} (ha : a.IsShiftStable) (he : e ≤ e') : shiftSpan (a e) e' ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  exact le_of_component_bounds he fun i hi => map_X_pow_le_of_stable ha e d i (by omega)

theorem map_shift_span_mult_matrix_le (he : e ≤ e') {q : K[X]} (hq : q.natDegree + e' ≤ e'') :
    (shiftSpan A e').map (multMatrix q e' e'') ≤ shiftSpan A e'' := by
  rw [shiftSpan, FiniteRankModel.map_iSup2]
  refine iSup_le fun i => ?_
  have hi : (X ^ (i : ℕ) : K[X]).natDegree + e ≤ e' := by rw [natDegree_X_pow]; omega
  rw [SubmoduleModel.Sub.map_map2, mulMatrix_mul_mulMatrix q hi]
  have := natDegree_mul_le (p := q) (q := X ^ (i : ℕ))
  exact map_mult_matrix_le_shift_span (by omega)

theorem shift_span_le_iterated (he : e ≤ e') (hOneLeE4 : e' ≤ e'') : shiftSpan A e'' ≤ shiftSpan (shiftSpan A e') e'' := by
  refine le_of_component_bounds (he.trans hOneLeE4) fun i hi => ?_
  obtain ⟨i₁, i₂, rfl, h₁, h₂⟩ : ∃ i₁ i₂, i = i₂ + i₁ ∧ i₁ + e ≤ e' ∧ i₂ + e' ≤ e'' :=
    ⟨min i (e' - e), i - min i (e' - e), by omega, by omega, by omega⟩
  have h₁' : (X ^ i₁ : K[X]).natDegree + e ≤ e' := by rwa [natDegree_X_pow]
  have h₂' : (X ^ i₂ : K[X]).natDegree + e' ≤ e'' := by rwa [natDegree_X_pow]
  rw [pow_add, ← mulMatrix_mul_mulMatrix _ h₁', ← SubmoduleModel.Sub.map_map2]
  exact (SubmoduleModel.Sub.map_mono2 _ (map_mult_matrix_le_shift_span h₁')).trans (map_mult_matrix_le_shift_span h₂')

theorem map_shift_span_eval_row {p : K × K} (hp : p ≠ 0) (he : e ≤ e') : (shiftSpan A e').map (evalRow p e') = A.map (evalRow p e) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  have hXPowDegreeLe : ∀ i ≤ d, (X ^ i : K[X]).natDegree ≤ d := fun i hi => by rwa [natDegree_X_pow]
  refine le_antisymm ?_ ?_
  · rw [shiftSpan, FiniteRankModel.map_iSup2]
    refine iSup_le fun i => ?_
    rw [SubmoduleModel.Sub.map_map2, eval_row_mul_mult_matrix p (hXPowDegreeLe i (by omega)) rfl]
    exact map_smul_le _ _ _
  · obtain ⟨j, hj, hJSpec⟩ := exists_monomial_val_ne_zero hp d
    rw [← map_smul_of_ne_zero hJSpec, ← eval_row_mul_mult_matrix p (hXPowDegreeLe j hj) rfl, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (map_mult_matrix_le_shift_span (by rw [natDegree_X_pow]; omega))

section Pair
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem shift_span_succ_le_sup (j : ℕ) : shiftSpan A (e + j + 1) ≤
    (shiftSpan A (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) ⊔ A.map (multMatrix (linearForm g 1 ^ (j + 1)) e (e + j + 1)) := by
  refine le_of_component_bounds (by omega) fun i hi => ?_
  obtain ⟨u, c, hu, hExpansion⟩ := exists_linear_form_decomposition hg (n := j) (p := X ^ i) (by rw [natDegree_X_pow]; omega)
  rw [hExpansion, mult_matrix_add, mult_matrix_C_mul]
  refine (map_add_le_sup _ _ _).trans (sup_le_sup ?_ (map_smul_le _ _ _))
  have hu' : u.natDegree + e ≤ e + j := by omega
  rw [← mulMatrix_mul_mulMatrix _ hu' (e + j + 1), ← SubmoduleModel.Sub.map_map2, shiftMatrix_eq_multMatrix]
  exact SubmoduleModel.Sub.map_mono2 _ (map_mult_matrix_le_shift_span hu')

theorem comap_linear_pow_shift_range_le (n : ℕ) :
    comap2 (multMatrix (linearForm g 1 ^ n) (e + 1) (e + n + 1)) ((⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) (e + n))) ≤
      (⊤ : M.Sub _).map (shiftMatrix (g 0 0) (g 0 1) e) := by
  have hz : ((-g 0 1, g 0 0) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have hr : ∀ k, (⊤ : M.Sub (Fin k)).map (shiftMatrix (g 0 0) (g 0 1) k) = comap2 (evalRow (-g 0 1, g 0 0) (k + 1)) ⊥ := by
    intro k
    rw [comap_evalRow_bot_eq_map_shiftMatrix hz]
    simp
  have hValEqDetPow : PolynomialAction2.val (-g 0 1, g 0 0) n (linearForm g 1 ^ n) = g.det ^ n := by
    rw [PolynomialAction2.val_linearForm_pow, Matrix.det_fin_two]; dsimp only; ring
  rw [hr, hr, comap_comap2, eval_row_mul_mult_matrix _ (PolynomialAction2.natDegree_linear_form_pow_le g 1 n) (by omega), hValEqDetPow,
    comap_smul_bot_of_ne_zero (pow_ne_zero n hg)]

private theorem exists_shift_preimage_of_mult_eq {k n : ℕ} (hk : k = e + n) {f : Fin (e + 1) → M.W} {f₁ : Fin k → M.W}
    (h : act2 M.W (multMatrix (linearForm g 1 ^ n) (e + 1) (k + 1)) f = act2 M.W (shiftMatrix (g 0 0) (g 0 1) k) f₁) :
    ∃ f₂, act2 M.W (shiftMatrix (g 0 0) (g 0 1) e) f₂ = f := by
  subst hk
  obtain ⟨f₂, -, hf₂⟩ := comap_linear_pow_shift_range_le hg n ⟨f₁, trivial, h.symm⟩
  exact ⟨f₂, hf₂⟩

theorem shift_span_inf_shift_le {a : StructuralData M} (ha : a.IsShiftStable) (sat : ExactPolynomialComap a (linearForm g 1) 1) (e j : ℕ) :
    shiftSpan (a e) (e + j + 1) ⊓ (a (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) ≤
      (shiftSpan (a e) (e + j)).map (shiftMatrix (g 0 0) (g 0 1) (e + j)) := by
  refine (inf_le_inf_right _ (shift_span_succ_le_sup hg (A := a e) j)).trans ?_
  rw [sup_inf_assoc_of_le _ (SubmoduleModel.Sub.map_mono2 _ (shift_span_le_of_shift_stable ha (Nat.le_add_right e j)))]
  refine sup_le le_rfl ?_
  rintro _ ⟨⟨f, -, rfl⟩, f₁, hmem, hy⟩
  refine ⟨f₁, ?_, hy⟩
  have hl : ((g 0 0, g 0 1) : K × K) ≠ 0 := by
    intro h
    simp_all [Prod.ext_iff, Matrix.det_fin_two]
  have inj : ∀ {k : ℕ}, Function.Injective (act2 M.W (shiftMatrix (g 0 0) (g 0 1) k)) := by
    intro k x y h
    have hm : x - y ∈ (comap2 (shiftMatrix (g 0 0) (g 0 1) k) (⊥ : M.Sub _)).1 := by
      rw [mem_comap2, map_sub, h, sub_self]; exact zero_mem _
    rwa [LinearProducts.comap_shiftMatrix_bot hl, val_bot2, Submodule.mem_bot, sub_eq_zero] at hm
  cases e with
  | zero =>
    obtain rfl : f₁ = 0 := inj (by rw [hy, Subsingleton.elim f 0, map_zero, map_zero])
    exact zero_mem _
  | succ e₀ =>
    obtain ⟨f₂, rfl⟩ := exists_shift_preimage_of_mult_eq hg (e := e₀) (k := e₀ + 1 + j) (n := j + 1) (by omega) hy.symm
    have h1 : (C (g 0 0) * X + C (g 0 1)).natDegree + e₀ ≤ e₀ + 1 := by
      have := natDegree_linear_le_one (g 0 0) (g 0 1); omega
    have h2 : (linearForm g 1 ^ (j + 1)).natDegree + e₀ ≤ e₀ + 1 + j := by
      have := PolynomialAction2.natDegree_linear_form_pow_le g 1 (j + 1); omega
    have h3 : (linearForm g 1).natDegree + e₀ ≤ e₀ + 1 := by
      have := PolynomialAction2.natDegree_linear_form_le_one g 1; omega
    have h4 : (linearForm g 1 ^ j).natDegree + (e₀ + 1) ≤ e₀ + 1 + j := by
      have := PolynomialAction2.natDegree_linear_form_pow_le g 1 j; omega
    have hMulMatrixProduct : multMatrix (linearForm g 1 ^ (j + 1)) (e₀ + 1) (e₀ + 1 + j + 1) * shiftMatrix (g 0 0) (g 0 1) e₀ =
        shiftMatrix (g 0 0) (g 0 1) (e₀ + 1 + j) * multMatrix (linearForm g 1 ^ (j + 1)) e₀ (e₀ + 1 + j) := by
      rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ h1, mulMatrix_mul_mulMatrix _ h2, mul_comm (linearForm g 1 ^ (j + 1))]
    have hf₁ : f₁ = act2 M.W (multMatrix (linearForm g 1 ^ j) (e₀ + 1) (e₀ + 1 + j))
        (act2 M.W (multMatrix (linearForm g 1) e₀ (e₀ + 1)) f₂) := by
      rw [arithmeticAction_comp_apply, mulMatrix_mul_mulMatrix _ h3, ← pow_succ]
      exact inj (by rw [hy, arithmeticAction_comp_apply, arithmeticAction_comp_apply, hMulMatrixProduct])
    rw [hf₁] at hmem ⊢
    have hImageMem : act2 M.W (multMatrix (linearForm g 1) e₀ (e₀ + 1)) f₂ ∈ (a (e₀ + 1)).1 := by
      rwa [← (sat.pow j).comap_eq (e₀ + 1) (e₀ + 1 + j) rfl]
    exact map_mult_matrix_le_shift_span (A := a (e₀ + 1)) h4 ⟨_, hImageMem, rfl⟩
end Pair

end Determinant2
end LocalModels
end AuxiliaryTheory
