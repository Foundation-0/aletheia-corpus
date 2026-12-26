/- Reading edition
Builds a real parameter chart for block symmetric period matrices assembled from τ, z and
w, proving block extraction, injectivity, real part bounds, and surjectivity onto suitably
reduced matrices.
-/

import P.AdditionalResults.C.ControlledAnalyticFunctions
import P.AdditionalResults.T.ThetaGraphParametrizationConstruction
import P.SpecialSubvarieties.A.AlgebraicReparametrizationOfCharts
import P.SpecialSubvarieties.S.SymmetrizedExtendedPeriodMatrix

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ZilberPink3.C.BoundedFrobeniusPrime
open Siegel2 GrowthBounds GrowthBounds.GraphParametrization Matrix Complex Finset
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
open MixedShimura2 (siegelBlockMatrices tau2 traceOrthogonalCenter lowerUnit hSignSq)
open BoundedResidueBasisDegree (sym_coords_of_is_symm)
variable {g r : ℕ}

def scaledBoxBudget (τ : CoordinateFamily g) (z : Matrix (Fin g) (Fin r) ℂ) (w : CoordinateFamily r) : CoordinateFamily (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem assembleBlocks_extract (τ : CoordinateFamily g) (z : Matrix (Fin g) (Fin r) ℂ) (w : CoordinateFamily r) :
    tau2 (scaledBoxBudget τ z w) = τ ∧ traceOrthogonalCenter (scaledBoxBudget τ z w) = z ∧ lowerRightBlock (scaledBoxBudget τ z w) = w :=
  ⟨by ext i j; simp [tau2, scaledBoxBudget], by ext i j; simp [traceOrthogonalCenter, scaledBoxBudget], by ext i j; simp [lowerRightBlock, scaledBoxBudget]⟩

theorem from_blocks_eq_of_is_symm {T : CoordinateFamily (g + r)} (h : T.IsSymm) : scaledBoxBudget (tau2 T) (traceOrthogonalCenter T) (lowerRightBlock T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [scaledBoxBudget, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem assembleBlocks_entry_pred {X : Type} {P : (X → ℂ) → Prop} {τ : X → CoordinateFamily g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → CoordinateFamily r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => scaledBoxBudget (τ x) (z x) (w x) i j := by
  simp only [scaledBoxBudget, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem sym_injective {u v : Point3 g} (e : sym u = sym v) : u = v :=
  funext fun p => (sym_norm_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_norm_le _ p.2))
theorem is_symm_sym (v : Point3 g) : (sym v).IsSymm := IsSymm.ext fun _ _ => sym_symm _ _ _
theorem signMatrix_mem_domain (t : GraphParametrization.KernelTestBounds g → ℝ) : signMatrix t ∈ LevelFunction g := (mem_domain_of_mem_small_ball (Metric.mem_closedBall_self (by positivity))).1

theorem abs_mul_entry_le_of_right_le_one {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  abs_sum_le_card_mul3 univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem abs_entry_le_of_im_sym_mul_bound {v : Point3 g} (hWitness : v ∈ LevelFunction g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (levelBoundConstant g : ℝ) ^ 2 * (g * ε) :=
  abs_coord_le_of_mulVec_small (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(towerConstant_bounds g).2.2.2]) hWitness.1 hWitness.2.2.1 (fun i => h i j) i

abbrev BlockParamIndex (g r : ℕ) := GraphParametrization.KernelTestBounds g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ GraphParametrization.KernelTestBounds r
def upperLeftBlockCoords (x : BlockParamIndex g r → ℝ) : Point3 g := signMatrix (tanCoordinates (x ∘ .inl))
def scaledRealBlock (x : BlockParamIndex g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * shiftedCentralBlock (x (.inr (.inl (.inr (i, j)))))
def upperRightBlockParam (x : BlockParamIndex g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * shiftedCentralBlock (x (.inr (.inl (.inl (i, j))))), ((sym (upperLeftBlockCoords x)).map im * scaledRealBlock x) i j⟩
def lowerRightBlockCoords (x : BlockParamIndex g r → ℝ) : Point3 r := fun p => ⟨(g + 2) ^ 2 * shiftedCentralBlock (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def paramToPeriodMatrix (x : BlockParamIndex g r → ℝ) : CoordinateFamily (g + r) := scaledBoxBudget (sym (upperLeftBlockCoords x)) (upperRightBlockParam x) (sym (lowerRightBlockCoords x))

theorem abs_re_sym_le_three_quarters (i j : Fin g) (x : BlockParamIndex g r → ℝ) : |(sym (upperLeftBlockCoords x) i j).re| ≤ 3 / 4 :=
  property_sym_entry (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := upperLeftBlockCoords) (fun p x => by
    simp only [upperLeftBlockCoords, periodPoint_re, realCoord_reparam]; exact abs_scaled_sigmoid_le (by norm_num) _) i j x

theorem bounded_witt_index_param (x : BlockParamIndex g r → ℝ) : BoundedWittIndex (paramToPeriodMatrix x) := by
  obtain ⟨e1, e2, -⟩ := assembleBlocks_extract (sym (upperLeftBlockCoords x)) (upperRightBlockParam x) (sym (lowerRightBlockCoords x))
  have hStepAux5 : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : BlockParamIndex g r → ℝ), |(upperRightBlockParam x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    abs_scaled_sigmoid_le (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := property_sym_entry (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := lowerRightBlockCoords (g := g) (r := r)) fun p x =>
    abs_scaled_sigmoid_le (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := assembleBlocks_entry_pred (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (upperLeftBlockCoords x)) (z := upperRightBlockParam)
    (w := fun x => sym (lowerRightBlockCoords x)) (fun i j x => (abs_re_sym_le_three_quarters i j x).trans (by nlinarith)) a1 a2
  have hImEq6 : (upperRightBlockParam x).map im = (sym (upperLeftBlockCoords x)).map im * scaledRealBlock x := Matrix.ext fun _ _ => rfl
  have hSymm12 : (fromBlocks (sym (upperLeftBlockCoords x)) (upperRightBlockParam x) (upperRightBlockParam x)ᵀ (sym (lowerRightBlockCoords x))).IsSymm := .fromBlocks (is_symm_sym _) rfl (is_symm_sym _)
  refine ⟨hSymm12.submatrix _, ?_, fun i j => a3 i j x, scaledRealBlock x,
    fun i j => abs_scaled_sigmoid_le (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [paramToPeriodMatrix, e1, e2, hImEq6]⟩
  rw [paramToPeriodMatrix, e1]
  refine ⟨is_symm_sym _, fun i j => abs_re_sym_le_three_quarters i j x, of fun a b => nu2 a b (tanCoordinates (x ∘ .inl)), fun k => inverseDiagonal k (tanCoordinates (x ∘ .inl)),
    (wittVariables _).one, (wittVariables _).zero, fun i j l => ?_, (inverse_diagonal_bounds _).pos, (inv_cumProd_reparam_ratio_bounds _).1, (inv_cumProd_reparam_ratio_bounds _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, centralEntry_reparam l]; exact abs_scaled_sigmoid_le (by norm_num) _
  · rw [transpose_diag_mul_apply_eq_gramForm]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (abs_imag_sub_le_of_mem_ball (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : BlockParamIndex g r → ℝ} (e : paramToPeriodMatrix x = paramToPeriodMatrix y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := assembleBlocks_extract (sym (upperLeftBlockCoords x)) (upperRightBlockParam x) (sym (lowerRightBlockCoords x))
  obtain ⟨hLeftSym, b2, hRightSym⟩ := assembleBlocks_extract (sym (upperLeftBlockCoords y)) (upperRightBlockParam y) (sym (lowerRightBlockCoords y))
  have e1 : upperLeftBlockCoords x = upperLeftBlockCoords y := sym_injective (a1.symm.trans ((congrArg tau2 e).trans hLeftSym))
  have e2 : upperRightBlockParam x = upperRightBlockParam y := a2.symm.trans ((congrArg traceOrthogonalCenter e).trans b2)
  have e3 : lowerRightBlockCoords x = lowerRightBlockCoords y := sym_injective (a3.symm.trans ((congrArg lowerRightBlock e).trans hRightSym))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (reparam_injective (eq_of_real_imag_coords_eq (fun p => (periodPoint_re _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (periodPoint_re _ p)))
      fun i j h => (periodPoint_im _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (periodPoint_im _ ⟨(i, j), h⟩)))) l
  · exact sigmoid_injective (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := abs_entry_le_of_im_sym_mul_bound (signMatrix_mem_domain (tanCoordinates (y ∘ .inl))) (A := scaledRealBlock x - scaledRealBlock y) (ε := 0) (fun i j => by
      have : ((sym (upperLeftBlockCoords x)).map im * scaledRealBlock x) i j = ((sym (upperLeftBlockCoords y)).map im * scaledRealBlock y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, upperLeftBlockCoords] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact sigmoid_injective (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact sigmoid_injective (mul_left_cancel₀ c (congrArg re (congrFun e3 p)))
  · exact congrArg im (congrFun e3 p)

theorem complex_degree_bound_param_entry {L : List (PfaffianCounting.hasGraphSizeBound (BlockParamIndex g r))} (hL : ∀ l, (fun x : BlockParamIndex g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    ComplexDegreeBound L (3 * g + 9) fun x => paramToPeriodMatrix x i j := by
  have a := property_sym_entry (P := ComplexDegreeBound L (3 * g + 2 + 2)) (w := upperLeftBlockCoords) fun p =>
    ⟨by simp only [upperLeftBlockCoords, periodPoint_re, realCoord_reparam]; exact PfaffianCounting.A.up (by omega) (scaled_sigmoid_mem_pow_two hL _ (.inl (.inl p))),
      by simp only [upperLeftBlockCoords, periodPoint_im]; exact imag_entry_reparam_mem_pow hL _ _ _⟩
  refine assembleBlocks_entry_pred (fun i j => complexDegreeBound_mono_degree (a i j) (by omega)) (fun i j => ⟨PfaffianCounting.A.up (by omega) (scaled_sigmoid_mem_pow_two hL _ _), ?_⟩)
    (property_sym_entry (w := lowerRightBlockCoords) fun p => ⟨PfaffianCounting.A.up (by omega) (scaled_sigmoid_mem_pow_two hL _ _),
      PfaffianCounting.A.up (by omega) ((pow_one (PfaffianCounting.W L)).ge (PfaffianCounting.A.coord_mem_span2 _))⟩) i j
  have e : (fun x => (upperRightBlockParam x i j).im) =
      ∑ k, (fun x => (sym (upperLeftBlockCoords x) i k).im) * fun x : BlockParamIndex g r → ℝ => 3 / 2 * shiftedCentralBlock (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => PfaffianCounting.A.up (by omega) (PfaffianCounting.A.mul_mem_pow_add3 (a i k).2 (scaled_sigmoid_mem_pow_two hL _ _))

theorem block_re_bounds_of_reduced {T : CoordinateFamily (g + r)} (h : JordanSl2Decomposition T) : (∀ i j, |(traceOrthogonalCenter T i j).re| ≤ g + 1) ∧ ∀ i j, |(lowerRightBlock T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(traceOrthogonalCenter T i j).re| ≤ g + 1 := fun i j => by
    have hReDiffLeOne : |(traceOrthogonalCenter T i j).re - ((tau2 T).map re * (((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have hProductBound := abs_mul_entry_le_of_right_le_one (A := (tau2 T).map re) (B := ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (traceOrthogonalCenter T i j).re (((tau2 T).map re * (((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, lowerUnit T (.inr k) i * (traceOrthogonalCenter T k j).re| ≤ g * (g + 1) := fun i j => abs_sum_le_card_mul3 univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : hSignSq T i j = lowerRightBlock T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (lowerUnit T (.inr k) i : ℂ) * traceOrthogonalCenter T k j + ∑ k, (lowerUnit T (.inr k) j : ℂ) * traceOrthogonalCenter T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [hSignSq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (traceOrthogonalCenter T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem exists_param_of_controlled_approx {b : ℕ} (hb : slotDegree 3 (g + 8) ≤ b) {T : CoordinateFamily (g + r)} (h : IsBoundedApproximation b T) : ∃ x, paramToPeriodMatrix x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := block_re_bounds_of_reduced hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, hImEq6, hSymm12, hDataAux, a7⟩, hEntryBound, -⟩ := hS
  obtain ⟨-, hParameterBound, hDegreeBound, hPeriod⟩ := towerConstant_bounds g
  have hConstPos : (0 : ℝ) < levelBoundConstant g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have hStepAux5 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ levelBoundConstant g := by nlinarith
  have hFourMulLeConst : 4 * (g + 1 : ℝ) ≤ levelBoundConstant g := by nlinarith
  have e0 : 0 < 1 / (levelBoundConstant g : ℝ) ^ 4 := by positivity
  have e2 : (levelBoundConstant g : ℝ) ^ 2 * ((levelBoundConstant g : ℝ) ^ 2 * (1 / (levelBoundConstant g : ℝ) ^ 4)) = 1 := by field_simp
  have e3 : 1 / (levelBoundConstant g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have hConstPowLe : levelBoundConstant g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.level_constant_bounds g).2.2.2.trans ((tower_mono_height (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos hConstPos 4) (by exact_mod_cast hConstPowLe))
  generalize 1 / (levelBoundConstant g : ℝ) ^ 4 = ε at h e0 e2 e3
  have hSqMulEpsPos : 0 < (levelBoundConstant g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : UnitTriangular ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have huAux := pivot_eq_of_exact u hImEq6 fun i j _ => rfl
  obtain ⟨t0, -, b2, -⟩ := exists_param_of_gram_approx (Y := weightedGramEntry ν d) (η := 0) 0 (fun _ => by simp) a1 a3 hImEq6 hSymm12 hDataAux (fun i => by linarith [hImEq6 i])
    fun i j h => by simp [huAux i j h]
  have dl : ∀ i, 8 * (levelBoundConstant g * ε) ≤ d i := fun i => by
    have := (inverse_diagonal_bounds t0).one i
    simp only [b2, huAux i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ hConstPos
    nlinarith [mul_le_mul_of_nonneg_right cN (hImEq6 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (levelBoundConstant g : ℝ) ^ 2 by nlinarith) hSqMulEpsPos.le]
  have η := mul_le_mul_of_nonneg_right hParameterBound e0.le
  have sp : sym (upperTriangularCoords (tau2 T)) = tau2 T := sym_coords_of_is_symm t2.1
  obtain ⟨x1, c1, hxAux⟩ := exists_reparam_of_gram_approx (Y := coordFunction (upperTriangularCoords (tau2 T))) (fun q => (upperTriangularCoords (tau2 T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 hImEq6 hSymm12 hDataAux dl fun i j h => (abs_pivot_sub_le_of_approx u dl (by positivity) e0.le (fun i j _ => by
      rw [coordFunction, sp, ← transpose_diag_mul_apply_eq_gramForm, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos hConstPos e0])) i j h).trans η
  have e := periodPoint_eq_of_coords c1 hxAux
  have m1 := mul_nonsing_inv_cancel_left ((tau2 T).map im) ((traceOrthogonalCenter T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((tau2 S).map im) ((traceOrthogonalCenter S).map im) s1'.2.det_pos.ne'.isUnit
  have hInvImMulBound : ∀ i j, |(((tau2 S).map im)⁻¹ * (traceOrthogonalCenter S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (hEntryBound (.inr i) j)
  generalize ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im = α at m1
  generalize ((tau2 S).map im)⁻¹ * (traceOrthogonalCenter S).map im = β at m0 hInvImMulBound
  have hDiffBound := abs_entry_le_of_im_sym_mul_bound (e ▸ signMatrix_mem_domain (tanCoordinates x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (tau2 T).map im * (α - β) = (traceOrthogonalCenter T).map im - (traceOrthogonalCenter S).map im - ((tau2 T).map im - (tau2 S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (abs_mul_entry_le_of_right_le_one (fun _ _ => hi _ _) hInvImMulBound i j))
  choose coordsRe h2 using fun p : Fin g × Fin r => exists_scaled_sigmoid_eq (c := (g + 2) ^ 2) (u := (traceOrthogonalCenter T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) e3.le) (by nlinarith)))
  choose alphaCoords h3 using fun p : Fin g × Fin r => exists_scaled_sigmoid_eq (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (levelBoundConstant g : ℝ) ^ 2 by nlinarith) hSqMulEpsPos.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), hInvImMulBound p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from hDiffBound p.1 p.2])
  choose wordRe h4 using fun p : IsSplitGadget r => exists_scaled_sigmoid_eq (c := (g + 2) ^ 2) (u := (lowerRightBlock T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) e3.le) (by nlinarith)))
  let x : BlockParamIndex g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim coordsRe alphaCoords) (Sum.elim wordRe fun p => (lowerRightBlock T p.1.1 p.1.2).im))
  have f1 : sym (upperLeftBlockCoords x) = tau2 T := (congrArg sym e).trans sp
  have f2 : scaledRealBlock x = α := Matrix.ext fun i j => h3 (i, j)
  have hActionMatrixEq : upperRightBlockParam x = traceOrthogonalCenter T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (upperLeftBlockCoords x)).map im * scaledRealBlock x) i j = _
    rw [f1, f2, m1]; rfl)
  have hCoordinateEq : lowerRightBlockCoords x = upperTriangularCoords (lowerRightBlock T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [paramToPeriodMatrix, f1, hActionMatrixEq, hCoordinateEq, sym_coords_of_is_symm (p := lowerRightBlock T) (t1.submatrix _), from_blocks_eq_of_is_symm t1]⟩

theorem selectCoordinateBlock : BoundedFrobeniusPrime := fun g r => by
  have hL : ∀ l, (fun x : BlockParamIndex g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ inverseSqrtGenerators (BlockParamIndex g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : BlockParamIndex g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (BlockParamIndex g r)
  refine ⟨BlockParamIndex g r, inferInstance, this, paramToPeriodMatrix, ?_, hasBoundedPartials_sqrt_inv hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, complex_degree_bound_param_entry hL, bounded_witt_index_param, fun b hb T => exists_param_of_controlled_approx hb⟩
  have := card_upperPairs_le g
  have := card_upperPairs_le r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end ZilberPink3.C.BoundedFrobeniusPrime
