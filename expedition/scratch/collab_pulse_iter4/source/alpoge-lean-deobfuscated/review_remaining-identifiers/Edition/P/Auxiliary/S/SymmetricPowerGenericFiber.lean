/- Reading edition
Relates shift and symmetric power matrices to integer step filtrations of generic fibers,
computing their means, radius bounds and a squared-norm identity from codimension sums.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
import P.Analytic.P.PairedImportBundleE
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub

theorem exists_left_inverse_shiftMatrix {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * shiftMatrix α β e = 1 := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := shiftMatrix α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, shiftMatrix]
    · intro i j hij
      simp only [U, m, shiftMatrix, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, shiftMatrix]
    · intro i j hij
      simp only [L, m, shiftMatrix, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let polyGenerators : Matrix (Fin e) (Fin (e + 1)) ℤ := coordinateMatrix ℤ Fin.succ
  let castSuccMatrix : Matrix (Fin e) (Fin (e + 1)) ℤ := coordinateMatrix ℤ Fin.castSucc
  have hCoordMulEqU : polyGenerators * m = U := coordinateMatrix_mul _ _
  have hPL : castSuccMatrix * m = L := coordinateMatrix_mul _ _
  refine ⟨(x • U.adjugate) * polyGenerators + (y • L.adjugate) * castSuccMatrix, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hCoordMulEqU, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

theorem symPowMatrix_adjugate_mul {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    symPowMatrix g.adjugate e * symPowMatrix g e = 1 := by
  rw [← symPowMatrix_mul, Matrix.mul_adjugate, hg, one_smul, symPowMatrix_one]

theorem cast_evalRow_rat (p : ℤ × ℤ) (e : ℕ) : intMatrixCast ℚ (evalRow p e) = evalRow (intPairToRat p) e :=
  map_evalRow (Int.castRingHom ℚ) p e

theorem cast_shiftMatrix_rat (α β : ℤ) (e : ℕ) : intMatrixCast ℚ (shiftMatrix α β e) = shiftMatrix (α : ℚ) β e :=
  map_shiftMatrix (Int.castRingHom ℚ) α β e

theorem cast_symPowMatrix_rat (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : intMatrixCast ℚ (symPowMatrix g e) = symPowMatrix (intMatrixCast ℚ g) e :=
  map_symPowMatrix (Int.castRingHom ℚ) g e

theorem arithmeticAction_mem_of_terms {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => act2 M.W t x i) ∈ N.1 := by
  have hx : (fun _ : Unit => act2 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticAction_apply]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_smul_one {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [arithmeticAction_apply]⟩

variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem cast_u_eq_eval (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.ratio_scalar_descends v (intPairToRat p) := by
  simp [IntegralSupportData.u, LocalModels.Data2.ratio_scalar_descends, E.cast v, intPairToRat]

theorem u_ne_zero_of_adapted (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← cast_u_eq_eval, h, Int.cast_zero])

theorem eval_kernel_eq_shift_image (hp : E.IsAdapted (intPairToRat p)) (j : ℕ) :
    infKer (evalRow p (j + 1)) (E.sectionSubmodule (j + 1)) = mapIntMatrix (shiftMatrix p.2 (-p.1) j) (E.sectionSubmodule j) := by
  have hneg : E.IsAdapted (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [intPairToRat, Prod.ext_iff, h.1, h.2]
    · simp only [LocalModels.Data2.ratio_scalar_descends, intPairToRat] at h ⊢
      linear_combination -h
  have hm : intMatrixCast ℚ (shiftMatrix p.2 (-p.1) j) = shiftMatrix (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [cast_shiftMatrix_rat, Int.cast_neg]
  rw [infKer, mapIntMatrix, cast_evalRow_rat, hm, comap_evalRow_bot_eq_map_shiftMatrix hp.1, ← LocalModels.Data2.sections_comap_linear E.toData2 hneg j,
      map_comap_eq2, inf_comm]
  rfl

theorem eval_image_eq_step (hp : E.IsAdapted (intPairToRat p)) (j : ℕ) :
    mapIntMatrix (evalRow p (j + 1)) (E.sectionSubmodule (j + 1)) = (E.eval2 (intPairToRat p)).step (E.degree2 - j) := by
  have hidx : E.stepIndex ((E.degree2 : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.degree2 : ℝ) - j)⌉ = (E.degree2 : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.degree2 : ℤ) - j)
    simp only [LocalModels.Data2.stepIndex, hc]
    omega
  rw [LocalModels.Data2.eval_step_eq_map E.toData2 hp, hidx, mapIntMatrix, cast_evalRow_rat]

theorem supportFiltration_eval_boundedBy (hp : E.IsAdapted (intPairToRat p)) : IsIntegerStep (E.eval2 (intPairToRat p)) E.degree2 :=
  LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hp ▸ LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hp.1

theorem supportFiltration_degree_eq_sum (hp : E.IsAdapted (intPairToRat p)) : (E.eval2 (intPairToRat p)).mean2 = ∑ v, (E.z v).mean2 :=
  LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hp ▸ LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hp.1

theorem sum_Ioc_eq_sum_range_reverse (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem sum_rank_steps_eq {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step (R - j)) = R + y.mean2 := by
  rw [← hy.state_comparison_of_same_subset, A.mass, mul_one, add_comm]

theorem sum_range_partial_sums (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_section_dim_sub_eq_norm_sq_sub (hp : E.IsAdapted (intPairToRat p)) :
    ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E.sectionSubmodule j) - j * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j))) =
      norm2 (E.eval2 (intPairToRat p)) ^ 2 - E.degree2 ^ 2 := by
  have hl (j : ℕ) :
      FiniteRankModel.size2 (E.sectionSubmodule j) = ∑ i ∈ Finset.range j, FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - i)) := by
    rw [LocalModels.Data2.dim_product_eq_sum_steps E.toData2 hp.1 j, LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hp]
  have hn := (supportFiltration_eval_boundedBy E hp).norm_sq_eq_weighted_step_sum
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, sum_range_partial_sums]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem abs_degree_le {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) : |y.mean2| ≤ R := by
  have hs := sum_rank_steps_eq hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => FiniteRankModel.dim_nonneg _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), FiniteRankModel.size2 (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (FiniteRankModel.dim_mono le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem norm_truncation_le {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) : norm2 y.center2 ≤ R := by
  have hw : y.SupportedIn R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass y).trans
      (hw.norm_le_of_boundedBy (Nat.cast_nonneg R) A.mass.le)

end IntegralEvaluation
end AuxiliaryTheory
