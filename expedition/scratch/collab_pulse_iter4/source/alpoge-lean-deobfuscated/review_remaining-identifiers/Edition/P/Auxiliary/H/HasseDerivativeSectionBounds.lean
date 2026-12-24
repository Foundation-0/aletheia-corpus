/- Reading edition
Studies Hasse derivatives of polynomials multiplied by linear factors, defines scaled
Hasse derivative maps with degree bounds, and uses them to bound product sections and jet
spaces by sigma tensors of shifted steps.
-/

module
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies
import P.Auxiliary.F.FrobeniusPullbackOfProductSections

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem hasseDeriv_succ_X_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · simp
  · rintro ⟨a, b⟩ h hNonzero
    have ha : a ≠ 0 := by rintro rfl; simp_all [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [hasseDeriv_X (k := a + 1) (by omega), zero_mul]
  · simp

theorem hasseDeriv_succ_linear_mul (α β : K) (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_add, map_smul, map_smul,
      hasseDeriv_succ_X_mul]
  simp only [smul_eq_C_mul]; ring

theorem linear_pow_dvd_hasseDeriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    obtain ⟨a, ha⟩ := ih (j + 1)
    obtain ⟨b, hb⟩ := ih j
    rw [show (C α * X + C β) ^ (i + 1) * f = (C α * X + C β) * ((C α * X + C β) ^ i * f) by ring,
      hasseDeriv_succ_linear_mul]
    generalize C α * X + C β = l at *
    exact ⟨a + C α * b, by linear_combination l * ha + l * C α * hb⟩

def scaledHasseDeriv (D : Data2 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem scaledHasseDeriv_apply (D : Data2 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    scaledHasseDeriv D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degree_scaledHasseDeriv_lt (D : Data2 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ}
    (hf : f.degree < e) :
    (scaledHasseDeriv D v₀ j f).degree < (e + j * (k - 2) : ℕ) := by
  rw [scaledHasseDeriv_apply]
  set P := ∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0
  refine degree_lt_of_nonzero_natDegree_lt fun hNonzero => ?_
  have h1 : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hNonzero
  have h2 : j ≤ f.natDegree := not_lt.1 fun h => h1 (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h3 := (natDegree_lt_iff_degree_lt fun h => h1 (by simp [h])).2 hf
  have h5 : P.natDegree ≤ k - 1 := (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ 1 fun v _ => natDegree_linear_form_le_one _ _).trans
        (by simp [Finset.card_erase_of_mem])
  have := (natDegree_mul_le (p := P ^ j)).trans
    (add_le_add (natDegree_pow_le_of_le j h5) (natDegree_hasseDeriv_le f j))
  have hJMulPredEq : j * (k - 1) = j * (k - 2) + j := by rw [← Nat.mul_succ]; congr; omega
  omega

section Normal
variable (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem productSections_map_le (j e : ℕ) :
    (D.sectionSubmodule e).map (coeffMatrix (scaledHasseDeriv D v₀ j) e (e + j * (k - 2))) ≤ D.sectionSubmodule (e + j * (k - 2)) := by
  rw [productSections_eq_iInf, productSections_eq_iInf]
  refine le_iInf fun v => (SubmoduleModel.Sub.map_mono2 _ (iInf_le _ v)).trans ?_
  refine map_transformed_family_le_of_factor _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_
  have hT := degree_scaledHasseDeriv_lt D hk v₀ j (degree_transformed_monomial_lt (D.g v) hi)
  by_cases hWitness : v = v₀
  · subst hWitness
    have hc : D.g v 0 1 ≠ 0 := fun h => D.det v (by simp [Matrix.det_fin_two, h₀, h])
    have hl : linearForm (D.g v) 0 = C (D.g v 0 1) := by simp [linearForm, h₀]
    refine ⟨C ((D.g v 0 1)⁻¹ ^ i) * scaledHasseDeriv D v j (transformedMonomial (D.g v) e i), ?_, ?_⟩
    · rw [degree_C_mul (pow_ne_zero _ (inv_ne_zero hc))]
      have hb : (transformedMonomial (D.g v) e i).degree < (e - i : ℕ) :=
        degree_mul_lt_of_natDegree_le (by rw [hl, ← C_pow, natDegree_C]) (degree_second_form_pow_lt (D.g v) hi) le_rfl
      simpa [show e - i + j * (k - 2) = e + j * (k - 2) - i by omega] using degree_scaledHasseDeriv_lt D hk v j hb
    · show _ = linearForm (D.g v) 0 ^ i * _
      rw [hl, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc]
      simp
  · have hα : D.g v 0 0 ≠ 0 := fun h => D.pairwise_first_rows_independent hWitness (by rw [h, h₀]; ring)
    obtain ⟨w, hw⟩ : linearForm (D.g v) 0 ^ i ∣ linearForm (D.g v) 0 ^ j * hasseDeriv j (transformedMonomial (D.g v) e i) :=
      linear_pow_dvd_hasseDeriv _ _ i j _
    set Q := ∏ u ∈ (Finset.univ.erase v₀).erase v, linearForm (D.g u) 0
    have hP : scaledHasseDeriv D v₀ j (transformedMonomial (D.g v) e i) = linearForm (D.g v) 0 ^ i * (Q ^ j * w) := by
      rw [scaledHasseDeriv_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hWitness, Finset.mem_univ v⟩)]
      linear_combination Q ^ j * hw
    refine ⟨Q ^ j * w, degree_lt_of_nonzero_natDegree_lt fun hNonzero => ?_, hP⟩
    rw [hP] at hT
    have hl : linearForm (D.g v) 0 ^ i ≠ 0 :=
        pow_ne_zero _ fun h => hα (by simpa [linearForm] using congrArg (coeff · 1) h)
    have := (natDegree_lt_iff_degree_lt (mul_ne_zero hl hNonzero)).2 hT
    rw [natDegree_mul hl hNonzero, natDegree_pow, linearForm, natDegree_linear hα] at this
    simp only [id]; omega

theorem sections_le_step_sum_of_identity (hoff : D.IsAdapted (0, 1)) (e : ℕ) :
    D.sectionSubmodule e ≤ productSub fun j : Fin e => (D.sectionSubmodule (e + j * (k - 2))).map (evalRow (0, 1) _) := by
  intro x hx
  refine (mem_sigmaTensor_iff _ _).2 fun j => ?_
  set c := eval 0 (∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0)
  have hc : c ≠ 0 := by
    simp only [c, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by simpa [linearForm, Data2.ratio_scalar_descends] using hoff.2 v
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  set y := act2 M.W (coeffMatrix (scaledHasseDeriv D v₀ j) e (e + j * (k - 2))) x
  have h0 : y ⟨0, hpos⟩ = c ^ (j : ℕ) • x j := by
    simp only [y, arithmeticAction_apply, coeffMatrix, scaledHasseDeriv_apply, mul_coeff_zero, hasseDeriv_coeff, coeff_X_pow]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero, eval_pow]
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [ite_eq_right_iff.2 fun h => (hij (Fin.ext h.symm)).elim, mul_zero, zero_smul])
      (by simp)]
    simp [c]
  refine ⟨(c ^ (j : ℕ))⁻¹ • y, Submodule.smul_mem _ _ (productSections_map_le D hk h₀ j e ⟨x, hx, rfl⟩),
      ?_⟩
  funext u
  rw [arithmeticAction_apply, Finset.sum_eq_single ⟨0, hpos⟩ (fun i _ hi => by
    simp [evalRow, zero_pow fun h : (i : ℕ) = 0 => hi (Fin.ext h)]) (by simp)]
  simp [evalRow, h0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc)]
end Normal

private theorem map_product_le_of_entrywise_le {A : ℕ → M.Sub Unit} {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ r j, T r j ≠ 0 → A j ≤ A r) : (productSub fun j : Fin e => A j).map T ≤ productSub fun r :
        Fin e' => A r := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff _ _).2 fun r => ?_
  have : (fun _ : Unit => act2 M.W T x r) = ∑ j, T r j • fun _ : Unit => x j := by
    funext u; simp [arithmeticAction_apply, Finset.sum_apply]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases eq_or_ne (T r j) 0 with h | h
  · simp [h]
  · exact Submodule.smul_mem _ _ (hT r j h ((mem_sigmaTensor_iff _ _).1 hx j))

theorem shiftSpan_le_transformed (D : Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e')
        (h : D.sectionSubmodule e ≤ productSub fun j : Fin e => A j) :
    D.shiftSpan e e' ≤ transformedFamily g A e' := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hX (r : ℕ) : linearForm g 0 ^ r * C ((g 0 0)⁻¹ ^ r) = X ^ r := by
    rw [linearForm, h₁, C_0, add_zero, mul_pow, mul_right_comm, ← C_pow, ← C_mul, ← mul_pow,
      mul_inv_cancel₀ hc]
    simp
  have hfl : (productSub fun r : Fin e' => A r) ≤ transformedFamily g A e' := by
    intro x hx
    have hx' : x = ∑ r : Fin e', coeffSmulVector e' (linearForm g 0 ^ (r : ℕ) * C ((g 0 0)⁻¹ ^ (r : ℕ))) (x r) := by
      funext s
      simp only [hX, coeffSmulVector, Finset.sum_apply, coeff_X_pow]
      simp [Fin.val_inj]
    rw [hx']
    exact Submodule.sum_mem _ fun r _ => linear_form_pow_mul_mem hg A
        (fun s hs => hA hs ((mem_sigmaTensor_iff _ _).1 hx r))
      (degree_C_le.trans_lt (by norm_cast; omega))
  rw [Data2.shiftSpan]
  refine iSup_le fun i => ((SubmoduleModel.Sub.map_mono2 _ h).trans (map_product_le_of_entrywise_le fun r j hrj => hA ?_)).trans hfl
  by_contra
  refine hrj ?_
  simp only [multMatrix, ← pow_add, coeff_X_pow]
  exact if_neg (by omega)

theorem transformed_map_le {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {q e : ℕ} (h : q ≤ e) :
    (transformedFamily g A e).map (truncInvSymPow g q e) ≤ productSub fun j : Fin q => A j := by
  rw [transformedFamily, SubmoduleModel.Sub.map_map2, truncInvSymPow, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_symPowMatrix_ne_zero hg e).isUnit,
    Matrix.mul_one]
  exact map_product_le_of_entrywise_le fun r j hrj => (congrArg A (not_not.1 fun h => hrj (if_neg h))).ge

theorem stepIndex_totalRadius_sub (D : Data2 M k) {β : ℝ} (h : D.stepIndex β ≠ 0) (n : ℕ) : D.stepIndex (β - n) = D.stepIndex β + n := by
  simp only [Data2.stepIndex, Int.ceil_sub_natCast] at *
  omega

variable [Infinite K]
theorem jets_step_le_vertical (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
    (hoff : D.IsAdapted (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) :
        (D.supportFiltration.step β).jets g q ≤
      productSub fun j : Fin q => (D.supportFiltration.eval2 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h => hg (by simp [Matrix.det_fin_two, h, h₁])
  have hz : D.IsAdapted (kernelVector g) :=
    ⟨by simp [kernelVector, h₁, hc], fun v => by simpa [Data2.ratio_scalar_descends, kernelVector, h₁, hc] using hoff.2 v⟩
  have hKSubTwoNonneg : (0 : ℝ) ≤ k - 2 := by rw [sub_nonneg]; exact_mod_cast hk
  have hA : Monotone fun j : ℕ => (D.supportFiltration.eval2 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) :=
      fun i j hij =>
    (D.supportFiltration.eval2 (0, 1)).anti (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) hKSubTwoNonneg) β)
  have hE : D.sectionSubmodule (D.stepIndex β) ≤
      productSub fun j : Fin (D.stepIndex β) => (D.supportFiltration.eval2 (0, 1)).step (β - ((j : ℕ) : ℝ) * (k - 2 : ℝ)) := by
    refine (sections_le_step_sum_of_identity D hk h₀ hoff _).trans (sigmaTensor_mono fun j => le_of_eq ?_)
    have e1 : β - ((j : ℕ) : ℝ) * (k - 2 : ℝ) = β - ((j * (k - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hk]; ring
    rw [e1, SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
    change _ = (D.generatedFamily (D.stepIndex _)).eval2 (0, 1)
    rw [D.eval_generatedFamily_off_support _ hoff, stepIndex_totalRadius_sub D (by have := j.2; omega)]
  rw [show D.supportFiltration.step β = D.generatedFamily (D.stepIndex β) from rfl, ← D.map_shiftSpan_eq_jets hg hz _ q q le_rfl]
  exact (SubmoduleModel.Sub.map_mono2 _
      (shiftSpan_le_transformed D hg h₁ hA (by omega) hE)).trans (transformed_map_le hg _ (by omega))

theorem jets_step_le_kernel (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (kernelVector g)) (β : ℝ) (q : ℕ) : (D.supportFiltration.step β).jets g q ≤
      productSub fun j : Fin q => (D.supportFiltration.eval2 (kernelVector g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  obtain ⟨v₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨γ, hGammaTopLeft, hGammaTopRight, hGammaBottomLeft, hGammaBottomRight⟩ : ∃ γ : Matrix (Fin 2) (Fin 2) K, γ 0 0 = -D.g v₀ 0 1 ∧ γ 0 1 =
      -g 0 1 ∧
      γ 1 0 = D.g v₀ 0 0 ∧ γ 1 1 = g 0 0 := ⟨!![-D.g v₀ 0 1, -g 0 1; D.g v₀ 0 0, g 0 0], by simp⟩
  have hGammaDetNeZero : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    rw [Matrix.det_fin_two, hGammaTopLeft, hGammaTopRight, hGammaBottomLeft, hGammaBottomRight] at h
    simp only [Data2.ratio_scalar_descends, kernelVector]; linear_combination -h)
  let γ' : GL (Fin 2) K :=
      ⟨γ, γ⁻¹, Matrix.mul_nonsing_inv _ hGammaDetNeZero.isUnit, Matrix.nonsing_inv_mul _ hGammaDetNeZero.isUnit⟩
  let D' : Data2 M k := { D with
    g := fun v => D.g v * γ
    det := fun v => by simp [D.det v, hGammaDetNeZero]
    pairwise_first_rows_independent := fun v w hvw h => D.pairwise_first_rows_independent hvw <| sub_eq_zero.1 <| by
      refine (mul_eq_zero.1 ?_).resolve_right hGammaDetNeZero
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
      linear_combination h }
  have hTransformedPairEq : D'.supportFiltration.eval2 (0, 1) = D.supportFiltration.eval2 (kernelVector g) := by
    rw [support_genericFiber_changeCoordinates D D' γ hGammaDetNeZero (fun _ => rfl) rfl (0, 1)]
    simp [kernelVector, hGammaTopRight, hGammaBottomRight]
  rw [← SaturatedFamily.jets_change_coordinates _ γ' g q, ← support_step_changeCoordinates D D' γ' (fun _ => rfl) rfl β, ← hTransformedPairEq]
  refine jets_step_le_vertical D' hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩ ?_ ?_ β q
  · simp only [D', Matrix.mul_apply, Fin.sum_univ_two, hGammaTopLeft, hGammaBottomLeft]; ring
  · convert hoff.2 v using 1
    simp only [Data2.ratio_scalar_descends, D', kernelVector, Matrix.mul_apply, Fin.sum_univ_two, hGammaTopRight, hGammaBottomRight]; ring
  · rw [Matrix.det_mul]; exact mul_ne_zero hg hGammaDetNeZero
  · show (g * γ) 0 1 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hGammaTopRight, hGammaBottomRight]; ring

end PolynomialAction
end LocalModels
end AuxiliaryTheory
