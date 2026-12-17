/- Reading edition
Proves entries of symmetric power matrices are divisible by powers of the off-diagonal
entry, gives explicit truncated formulas, and computes dimensions of branch subspaces
built from filtration steps and their intersections.
-/

module

public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.L.LatticeExpressionNormalForms
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open LocalModels SubmoduleModel.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem pow_dvd_coeff_linear_pow (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem pow_entry_dvd_symPowMatrix (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ symPowMatrix g e i j := by
  unfold symPowMatrix linearForm
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (pow_dvd_coeff_linear_pow _ _ _ _)

theorem symPowMatrix_eq_zero_of_upper_zero (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : symPowMatrix g e i j = 0 := by
  have hdvd := pow_entry_dvd_symPowMatrix (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem symPowMatrix_triangular_apply (a c : A) (j i : Fin e) :
    symPowMatrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [symPowMatrix, linearForm]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def truncSymPowTriangular (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * symPowMatrix !![1, a; 0, c] e

private theorem trunc_eq_selectionMatrix {q : ℕ} (h : q ≤ e) : trunc A q e = selectionMatrix A (Fin.castLE h) := by
  ext j i
  simp only [trunc, selectionMatrix, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem trunc_mul_apply {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc_eq_selectionMatrix h, Matrix.mul_apply, selectionMatrix]

theorem truncSymPow_apply {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    truncSymPowTriangular a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [truncSymPowTriangular, trunc_mul_apply h, symPowMatrix_triangular_apply]
  rfl

theorem cast_truncSymPow {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    intMatrixCast ℚ (truncSymPowTriangular (a : ℤ) c q e) = truncSymPowTriangular (a : ℚ) c q e := by
  ext j i
  simp [intMatrixCast, truncSymPow_apply h]

theorem pow_dvd_truncSymPow_mul_symPow {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncSymPowTriangular a c q e * symPowMatrix g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [truncSymPowTriangular, Matrix.mul_assoc, ← symPowMatrix_mul, trunc_mul_apply h, ← hg]
  exact pow_entry_dvd_symPowMatrix (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_const_product_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (productSub U).map t ≤ productSub V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff V _).2 fun k => ?_
  simp only [arithmeticAction_apply]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((mem_sigmaTensor_iff U x).1 hx i))

def stepProductSub (z : M.F) (R e : ℕ) : M.Sub (Fin e) := productSub fun j : Fin e => z.step (R - j)
def branchSpace (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (stepProductSub z R e).map (symPowMatrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem branchSpace_one : branchSpace 1 z R e = stepProductSub z R e := by
  simp [branchSpace, symPowMatrix_one]

theorem branchSpace_le_of_first_row_proportional (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    branchSpace g' z R e ≤ branchSpace g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold branchSpace
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), symPowMatrix_mul,
    ← SubmoduleModel.Sub.map_map2]
  exact SubmoduleModel.Sub.map_mono2 _ (map_const_product_le fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (symPowMatrix_eq_zero_of_upper_zero hτ hlt))) _))

theorem branchSpace_eq_of_first_row_proportional (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    branchSpace g' z R e = branchSpace g z R e :=
  le_antisymm (branchSpace_le_of_first_row_proportional hg h) (branchSpace_le_of_first_row_proportional hg' (by linear_combination -h))

theorem comap_branchSpace_mul (hγ : γ.det ≠ 0) : (branchSpace (g * γ) z R e).comap2 (symPowMatrix γ e) = branchSpace g z R e := by
  have hu : IsUnit (symPowMatrix γ e).det := isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hγ e)
  unfold branchSpace
  rw [symPowMatrix_mul, ← SubmoduleModel.Sub.map_map2,
    SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    SubmoduleModel.Sub.comap_comap2, Matrix.nonsing_inv_mul _ hu, SubmoduleModel.Sub.comap_one]

theorem stepSpace_eq_comap_trunc (hz : IsIntegerStep z R) (he : 2 * R ≤ e) :
    stepProductSub z R e = (jetStepSpace z R).comap2 (trunc K (2 * R) e) := by
  ext x
  rw [trunc_eq_selectionMatrix he, SubmoduleModel.Sub.mem_comap_reindex, jetStepSpace, mem_sigmaTensor_iff, stepProductSub, mem_sigmaTensor_iff]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem branchSpace_eq_comap_jet {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : IsIntegerStep z R) (he : 2 * R ≤ e) :
    branchSpace g z R e = (jetStepSpace z R).comap2 (truncSymPowTriangular a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have hDetMulNeZero : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [truncSymPowTriangular, ← comap_branchSpace_mul (g := g) hγ, branchSpace_eq_of_first_row_proportional (g := 1) (by simp) hDetMulNeZero (by rw [h0]; simp),
    branchSpace_one, stepSpace_eq_comap_trunc hz he, SubmoduleModel.Sub.comap_comap2]

variable {k : ℕ} {D D' : Data2 M k}

theorem sections_eq_iInf_branchSpace (D : Data2 M k) (e : ℕ) : D.sectionSubmodule e = ⨅ v, branchSpace (D.g v) (D.z v) (D.R v) e := rfl

theorem sections_eq_of_first_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.sectionSubmodule e = D.sectionSubmodule e := by
  rw [sections_eq_iInf_branchSpace, sections_eq_iInf_branchSpace, hz, hR]
  exact iInf_congr fun v => branchSpace_eq_of_first_row_proportional (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem adapted_eval_eq_of_first_rows_eq (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.IsAdapted p) : D'.IsAdapted p ∧ D'.eval2 p = D.eval2 p := by
  have hoff : D'.IsAdapted p :=
    ⟨hp.1, fun v => by simpa only [Data2.ratio_scalar_descends, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.stepIndex = D.stepIndex := funext fun a => by simp only [Data2.stepIndex, Data2.degree2, hR]
  refine ⟨hoff, Filtration2.ext (funext fun a => ?_)⟩
  rw [D'.eval_step_eq_map hoff, D.eval_step_eq_map hp, hidx, sections_eq_of_first_rows_eq hg hz hR]

theorem sections_eq_inf_last_branchSpace (D : Data2 M (k + 1)) (D₀ : Data2 M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.sectionSubmodule e = D₀.sectionSubmodule e ⊓ branchSpace (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, branchSpace (D₀.g v) (D₀.z v) (D₀.R v) e =
      branchSpace (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact branchSpace_eq_of_first_row_proportional (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [sections_eq_iInf_branchSpace, sections_eq_iInf_branchSpace]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem mass_sections_of_twice_radius_le (D : Data2 M k) (he : 2 * D.degree2 ≤ e) :
    FiniteRankModel.size2 (D.sectionSubmodule e) = (e - 2 * D.degree2) * M.mass2 + ∑ v, ((D.z v).mean2 + D.R v * M.mass2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.dim_sections_shift d]
  push_cast
  ring

theorem mass_jetStepSpace (hz : IsIntegerStep z R) : FiniteRankModel.size2 (jetStepSpace z R) = z.mean2 + R * M.mass2 := by
  rw [hz.state_comparison_of_same_subset, jetStepSpace, rank_sigmaTensor, Finset.sum_range]

end FourPointHeights
end AuxiliaryTheory
