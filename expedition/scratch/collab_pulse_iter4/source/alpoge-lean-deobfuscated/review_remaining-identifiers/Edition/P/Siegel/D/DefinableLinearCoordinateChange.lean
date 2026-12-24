/- Reading edition
Builds a rescaled coordinate change for lattice-point families, checks how copies,
corrected zeta coordinates and block defects transform, and proves the resulting
exponential and polynomial outputs stay in the definable class.
-/

import P.AdditionalResults.M.ModularChartFrameConstruction
import P.AdditionalResults.Q.QExpansionModelledFunctions
import P.AdditionalResults.R.RationalLinearAlgebraAndGridBounds
import P.AdditionalResults.R.RepresentableFunctionClosureProperties
import P.Siegel.F.FrameReductionAndEventualConstancy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Siegel2.Count2.LatticeCoordinateRescaling

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction ModularFiniteness.PointCountReduction.ModularChartConstruction ModularFiniteness.F.RepresentableClosure ModularFiniteness.GL.QExpansion2

def ratMatrixLinearMap {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rational_linear_map_apply {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    ratMatrixLinearMap κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem affine_first_coord_definable {N ℓ : ℕ} {T : ℕ → ℝ} {S : SetSequence N ℓ} (hT : Tendsto T PointCountHypotheses atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : isModelledFunction T S (fun m y => a m + L m y.1) := by
  classical
  refine modelled_add closedUnderAdd_holds hT (modelled_const representable_smul_seq representable_const_and_coords hT a) ?_
  refine modelled_of_eq (modelled_sum closedUnderAdd_holds representable_smul_seq representable_const_and_coords hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => modelled_const_mul representable_smul_seq hT _ (modelled_coord representable_const_and_coords hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem analytic_exp_comp_definable {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : ModularFiniteness.GL.baseMultiplicity T) {S : SetSequence N ℓ} (hB : Base T S)
    (zeta7 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => hIdem4 (zeta7 m j)) PointCountHypotheses (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      On2 S (fun m x => BoxInputIndex T m < ((zeta7 m + (L x.1 + ratMatrixLinearMap κ' x.2)) j).im)) :
    isModelledFunction T S (fun m x => φ (expMap (zeta7 m + (L x.1 + ratMatrixLinearMap κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : PointFamilyParameters ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else hIdem4 (zeta7 m j) - qs j
      c := fun m i => hIdem4 (zeta7 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      neZero3 := fun _ _ => Complex.exp_ne_zero _
      tendsto2 := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * hIdem4 (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, hEtaSpec⟩ := hB
    have hLogTendsto2 : Tendsto (fun m => Real.log (T m)) PointCountHypotheses atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hEtaSpec, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      hLogTendsto2.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hBoundEv hIm hErrLe14
    intro x hx
    have hOneLeT19 : 1 ≤ T m := hT.2 m
    have hTPos : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hTPos.le _)]
    intro i
    show ‖hIdem4 (zeta7 m (e.symm i).1) * hIdem4 (ratMatrixLinearMap κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← expTwoPiI_add, norm_expTwoPiI2, Real.rpow_def_of_pos hTPos, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hBoundEv x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT19 (by linarith))
    have hImLeNorm : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hImBound := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, BoxInputIndex] at hImBound
    exact neg_two_pi_mul_le_mul_neg _ _ _ _ _ _ (norm_nonneg _) hImLeNorm hErrLe14 (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, expTwoPiI_zero]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (analyticAt_expTwoPiI_linear_tail ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact analyticAt_characterValues _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (analyticAt_lam_coord _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show hIdem4 (zeta7 m j + (L y.1 j + ratMatrixLinearMap κ' y.2 j)) =
      (if h : P j then π.nu2 m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * hIdem4 (L y.1 j)
    rw [expTwoPiI_add, expTwoPiI_add]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [PointFamilyParameters.nu2, π, Equiv.symm_apply_apply, rational_linear_map_apply]
      ring
    · rw [dif_neg h]
      simp [π, h, rational_linear_map_apply, (h1 j h).1, expTwoPiI_zero]

structure ZetaApproximationData (M : ImportedModel) (β L : Type) where
  T : ℕ → ℝ
  g : IntegerMatrixFamily M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  HasLocalFactorNetwork : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace ZetaApproximationData

variable {M : ImportedModel} {β L : Type} [Fintype β] [Fintype L] (cd : ZetaApproximationData M β L) (x0 : ℕ → X M.K 0)

abbrev LayeredIndex : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def bigN : ℕ := Fintype.card cd.LayeredIndex

def indexEquivFin : cd.LayeredIndex ≃ Fin cd.bigN := Fintype.equivFin _

def zetaCoordinate : cd.LayeredIndex → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ratMatrixLinearMap cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (ratMatrixLinearMap cd.μ' x.1) l

def copyIndex (m : ℕ) (x : X M.K 0) : X cd.bigN cd.ℓ :=
  (fun q => cd.zetaCoordinate (cd.indexEquivFin.symm q) m x - cd.zetaCoordinate (cd.indexEquivFin.symm q) m (x0 m), ratMatrixLinearMap cd.μ' x.1)

def muCoordinateProjection : (Fin cd.bigN → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.indexEquivFin (Sum.inr (Sum.inl i))

def hOrderAux : (Fin cd.bigN → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.indexEquivFin (Sum.inr (Sum.inr i))

def rescaledLatticeCoord (m : ℕ) (y : X cd.bigN cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.indexEquivFin (Sum.inl e))

def baseZeta (m : ℕ) : Fin M.K → ℂ := ratMatrixLinearMap cd.κ (ratMatrixLinearMap cd.μ (x0 m).1)

def linearPart3 : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((ratMatrixLinearMap cd.κ).comp cd.muCoordinateProjection).comp (LinearMap.fst ℂ _ _) + (ratMatrixLinearMap cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.bigN cd.ℓ) : Fin M.K → ℂ :=
  cd.baseZeta x0 m + (ratMatrixLinearMap cd.κ (cd.muCoordinateProjection y.1) + ratMatrixLinearMap cd.κ' y.2)

def hLin2 (m : ℕ) : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.hOrderAux.comp (LinearMap.fst ℂ _ _)

def projective_height_properties (m : ℕ) : Fin cd.r → ℂ := cd.B m (ratMatrixLinearMap cd.μ' (x0 m).1)

def correctedZeta (m : ℕ) (t : Fin cd.bigN → ℂ) : Fin M.K → ℂ :=
  cd.baseZeta x0 m + ratMatrixLinearMap cd.κ' (cd.ρ m (cd.projective_height_properties x0 m)) +
    (ratMatrixLinearMap cd.κ (cd.muCoordinateProjection t) + ratMatrixLinearMap cd.κ' (cd.ρ m (cd.hOrderAux t)))

def hScaledFixed : M.ι ⊕ β ⊕ L → ℕ → X cd.bigN cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.rescaledLatticeCoord x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.rescaledLatticeCoord x0 m y) (cd.correctedZeta x0 m y.1)) (cd.HasLocalFactorNetwork m l)

def Frame2 : ReductionData2 M where
  bigN := cd.bigN
  ℓ := cd.ℓ
  numRelations := cd.r
  add7 := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.copyIndex x0
  basePoint11 := cd.rescaledLatticeCoord x0
  zeta := cd.zeta x0
  f := fun q => cd.hScaledFixed x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.hLin2
  eg := fun e => cd.indexEquivFin (Sum.inl e)
  hStepAux5 := fun m => cd.g m (x0 m)
  SymplecticGrowth := cd.μ'

omit [Fintype β] [Fintype L]

theorem block_defect_apply (m : ℕ) (y : X cd.bigN cd.ℓ) : cd.hLin2 m y = cd.B m y.2 - cd.hOrderAux y.1 := rfl

theorem rescaled_coord_of_copy (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.rescaledLatticeCoord x0 m (cd.copyIndex x0 m x) = hBoxCompat (cd.g m x) := by
  funext e
  have hExpand16 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [rescaledLatticeCoord, copyIndex, Equiv.symm_apply_apply, zetaCoordinate, hBoxCompat]
  field_simp
  ring

theorem first_block_of_copy (m : ℕ) (x : X M.K 0) :
    cd.muCoordinateProjection (cd.copyIndex x0 m x).1 = ratMatrixLinearMap cd.μ x.1 - ratMatrixLinearMap cd.μ (x0 m).1 := by
  funext i
  simp [muCoordinateProjection, copyIndex, zetaCoordinate, LinearMap.funLeft_apply]

theorem second_block_of_copy (m : ℕ) (x : X M.K 0) :
    cd.hOrderAux (cd.copyIndex x0 m x).1 = cd.B m (ratMatrixLinearMap cd.μ' x.1) - cd.projective_height_properties x0 m := by
  funext i
  simp [hOrderAux, copyIndex, zetaCoordinate, projective_height_properties, LinearMap.funLeft_apply]

theorem zeta_of_copy (hDecomp : ∀ z, ratMatrixLinearMap cd.κ (ratMatrixLinearMap cd.μ z) + ratMatrixLinearMap cd.κ' (ratMatrixLinearMap cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.copyIndex x0 m x) = x.1 := by
  rw [zeta, first_block_of_copy, baseZeta, map_sub]
  conv_rhs => rw [← hDecomp x.1]
  show _ + (_ + ratMatrixLinearMap cd.κ' (ratMatrixLinearMap cd.μ' x.1)) = _
  abel

theorem block_defect_of_copy (m : ℕ) (x : X M.K 0) : cd.hLin2 m (cd.copyIndex x0 m x) = cd.projective_height_properties x0 m := by
  rw [block_defect_apply, second_block_of_copy]
  show cd.B m (ratMatrixLinearMap cd.μ' x.1) - _ = _
  abel

theorem zeta_eq_corrected_of_defect (m : ℕ) (y : X cd.bigN cd.ℓ) (hh : cd.hLin2 m y = cd.projective_height_properties x0 m) :
    cd.zeta x0 m y = cd.correctedZeta x0 m y.1 + ratMatrixLinearMap cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [correctedZeta, zeta, ← hh, block_defect_apply]
  simp only [map_sub]
  abel

theorem corrected_zeta_of_copy (hDecomp : ∀ z, ratMatrixLinearMap cd.κ (ratMatrixLinearMap cd.μ z) + ratMatrixLinearMap cd.κ' (ratMatrixLinearMap cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.correctedZeta x0 m (cd.copyIndex x0 m x).1 = x.1 + ratMatrixLinearMap cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.zeta_eq_corrected_of_defect x0 m _ (cd.block_defect_of_copy x0 m x)
  rw [cd.zeta_of_copy x0 hDecomp] at e1
  generalize cd.copyIndex x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem rescaled_coord_definable (hT : Tendsto cd.T PointCountHypotheses atTop) (S : SetSequence cd.bigN cd.ℓ) (e : M.ι) :
    isModelledFunction cd.T S (fun m y => cd.rescaledLatticeCoord x0 m y e) :=
  modelled_add closedUnderAdd_holds hT (modelled_const representable_smul_seq representable_const_and_coords hT _)
    (modelled_const_mul representable_smul_seq hT _ (modelled_coord representable_const_and_coords hT _))

theorem corrected_zeta_definable (hT : Tendsto cd.T PointCountHypotheses atTop) (S : SetSequence cd.bigN cd.ℓ) (j : Fin M.K) :
    isModelledFunction cd.T S (fun m y => cd.correctedZeta x0 m y.1 j) := by
  refine modelled_of_eq (affine_first_coord_definable hT (fun m => (cd.baseZeta x0 m + ratMatrixLinearMap cd.κ' (cd.ρ m (cd.projective_height_properties x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((ratMatrixLinearMap cd.κ).comp cd.muCoordinateProjection + ((ratMatrixLinearMap cd.κ').comp (cd.ρ m)).comp cd.hOrderAux))) ?_
  funext m y
  simp only [correctedZeta, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem polynomial_output_definable (hT : Tendsto cd.T PointCountHypotheses atTop) (S : SetSequence cd.bigN cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.HasLocalFactorNetwork m l).totalDegree ≤ δ) (l : L) :
    isModelledFunction cd.T S (cd.hScaledFixed x0 (Sum.inr (Sum.inr l))) := by
  refine modelled_of_eq (modelled_mvpoly_eval closedUnderAdd_holds closedUnderMul_holds representable_smul_seq representable_const_and_coords hT
    (fun k m y => Sum.elim (cd.rescaledLatticeCoord x0 m y) (cd.correctedZeta x0 m y.1) k) ?_ (fun m => cd.HasLocalFactorNetwork m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.rescaled_coord_definable x0 hT S e
  · exact cd.corrected_zeta_definable x0 hT S j

theorem exists_affine_decomposition_polyBound (hT : Tendsto cd.T PointCountHypotheses atTop) : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin M.K → ℂ)
    (projMap3 : X cd.bigN cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = zeta7 + projMap3 x) ∧
      ∀ x, ‖projMap3 x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.linearPart3‖] with m hm
  refine ⟨cd.baseZeta x0 m, cd.linearPart3, fun x => by simp [zeta, linearPart3], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.linearPart3).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem torsion_card_eq_of_base_change (hOneLeT19 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', ratMatrixLinearMap cd.κ u + ratMatrixLinearMap cd.κ' E = ratMatrixLinearMap cd.κ u' + ratMatrixLinearMap cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.bigN cd.ℓ) (hh : cd.hLin2 m y = cd.hLin2 m y₀)
    (hg : cd.rescaledLatticeCoord x0 m y = cd.rescaledLatticeCoord x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have hExpand16 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hOneLeT19 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.indexEquivFin.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold rescaledLatticeCoord at this
    exact mul_left_cancel₀ hExpand16 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.block_defect_apply, cd.block_defect_apply, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.bigN cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.hLin2 m y - cd.hLin2 m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.hOrderAux (y.1 - y'.1) + (cd.hLin2 m y - cd.hLin2 m y') := by
    rw [cd.block_defect_apply, cd.block_defect_apply, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem snd_eq_dual_of_zeta (hInverse8 : ∀ u E, ratMatrixLinearMap cd.μ' (ratMatrixLinearMap cd.κ u + ratMatrixLinearMap cd.κ' E) = E) (m : ℕ) (y : X cd.bigN cd.ℓ) :
    y.2 = ratMatrixLinearMap cd.μ' (cd.zeta x0 m y) := by
  have := hInverse8 (ratMatrixLinearMap cd.μ (x0 m).1 + cd.muCoordinateProjection y.1) y.2
  rw [map_add (ratMatrixLinearMap cd.κ), add_assoc] at this
  exact this.symm

theorem analytic_exp_zeta_definable (hTGrowth : ModularFiniteness.GL.baseMultiplicity cd.T) (hDecomp : ∀ z, ratMatrixLinearMap cd.κ (ratMatrixLinearMap cd.μ z) + ratMatrixLinearMap cd.κ' (ratMatrixLinearMap cd.μ' z) = z)
    (S : SetSequence cd.bigN cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (hUpperHalf : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (hEventuallyMem4 : ∀ᶠ m in PointCountHypotheses, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in PointCountHypotheses, BoxInputIndex cd.T m < ((x0 m).1 j).im) ∧
      On2 S (fun m y => BoxInputIndex cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (expMap '' 𝔉), AnalyticAt ℂ φ q) :
    isModelledFunction cd.T S (fun m y => φ (expMap (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => expMap (x0 m).1) PointCountHypotheses (𝓝 qs) := by
    have hEventuallyBall : ∀ᶠ m in PointCountHypotheses, expMap (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [hEventuallyMem4] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖hIdem4 ((x0 m).1 j)‖ ≤ 1
      rw [norm_expTwoPiI2, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (hUpperHalf _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => expMap (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr hEventuallyBall))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (expMap '' 𝔉) :=
    mem_closure_of_tendsto hqs (hEventuallyMem4.mono fun m hm => ⟨_, hm, rfl⟩)
  refine analytic_exp_comp_definable hTGrowth hbase (cd.baseZeta x0) ((ratMatrixLinearMap cd.κ).comp cd.muCoordinateProjection) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (hDecomp (x0 m).1) j
    rw [Pi.add_apply, rational_linear_map_apply cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show hIdem4 ((x0 m).1 j) = hIdem4 (ratMatrixLinearMap cd.κ (ratMatrixLinearMap cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have hLogTendsto2 : Tendsto (fun m => BoxInputIndex cd.T m) PointCountHypotheses atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp hTGrowth.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp hLogTendsto2)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖hIdem4 ((x0 m).1 j)‖ ≤ Real.exp (-BoxInputIndex cd.T m)
    rw [norm_expTwoPiI2, Real.exp_le_exp]
    nlinarith [box_input_index_nonneg cd.T m, Real.pi_gt_three]

end ZetaApproximationData

theorem local_form_near_constant {K : ℕ} {T : ℕ → ℝ} (hOneLeT19 : ∀ m, 1 ≤ T m) {S : SetSequence K 0} {c : ℝ}
    (hReEq9 : On2 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ ModularFiniteness.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have hRpowLower2 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hOneLeT19 m) hη.le
  have hL : μ ∈ ModularFiniteness.GL.nearlyConstantImDirections T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, hReEq9] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have hReEq9 : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have hImPos8 : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hRpowLower2 m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [hReEq9, hImPos8]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := hRpowLower2 m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem exists_subdatum_large_imaginary {K : ℕ} {T : ℕ → ℝ} (hT : ModularFiniteness.GL.baseMultiplicity T) {S : SetSequence K 0} (hSpecialLinear2 : EventuallyPowerLowerBound T S)
    (hMax : ModularFiniteness.GL.isLocStable T S) (hImPos8 : On2 S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : SetSequence K 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ ModularFiniteness.GL.Loc T S →
        On2 S' (fun m x => BoxInputIndex T m < (x.1 j).im) := by
  classical
  let imSignPattern : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (BoxInputIndex T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => imSignPattern m x = P)) hSpecialLinear2
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, imSignPattern m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ ModularFiniteness.GL.nearlyConstantImDirections T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [hImPos8] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ BoxInputIndex T m := by simpa [imSignPattern] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_sq_le_rpow5 η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [imSignPattern] using hP

def IsLinearizable {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : SetSequence K 0) (HasLocalFactorNetwork : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, ratMatrixLinearMap κ (ratMatrixLinearMap μ z) + ratMatrixLinearMap κ' (ratMatrixLinearMap μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c0, ∀ x ∈ S m, ‖ratMatrixLinearMap μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in PointCountHypotheses, ∃ c0, ∀ x ∈ S m, ‖B m (ratMatrixLinearMap μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in PointCountHypotheses, ∀ d ζ E, IsTranslationBound (HasLocalFactorNetwork m) d ζ → IsTranslationBound (HasLocalFactorNetwork m) d (ζ + ratMatrixLinearMap κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem exists_reduced_definable_family (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (hTGrowth : ModularFiniteness.GL.baseMultiplicity T)
    (hSpecialLinear2 : EventuallyPowerLowerBound T S) (hMax : ModularFiniteness.GL.isLocStable T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (HasLocalFactorNetwork : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (degBound4 : ℕ)
    (hUpperHalf : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (expMap '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (hDegLe33 : ∀ m l, (HasLocalFactorNetwork m l).totalDegree ≤ degBound4)
    (hIff7 : ∀ m d ζ, M.UniformPowerComparison m d ζ ↔ DefiningMatrices F (a m) ζ ∧ IsTranslationBound (HasLocalFactorNetwork m) d ζ)
    (hS : On2 S (fun m x => x.1 ∈ 𝔉 ∧ M.UniformPowerComparison m (hBoxCompat (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (hReduction44 : IsLinearizable T S HasLocalFactorNetwork Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (hDegBound22 : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (hPolyVanish2 : ∀ e, On2 S (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) :
    ∃ (S' : SetSequence M.K 0) (Frame2 : ReductionData2 M), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      D.FrameData Frame2 T S' g (ModularFiniteness.GL.Loc T S) Pm ∧
      (Q → Frame2.numRelations = Frame2.ℓ → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ x x' : X Frame2.bigN Frame2.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Frame2.h m x - Frame2.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', hsAux, hli, hSpanEq, hDualSpec, hErrorBound, hcomp, hInj⟩ :=
    ModularFiniteness.GL.LinearAlgebraToolkit.complementBasisDecomposition_holds M.K (ModularFiniteness.GL.Loc T S)
  have hOneLeT19 : ∀ m, 1 ≤ T m := hTGrowth.2
  have hTTendsto : Tendsto T PointCountHypotheses atTop := hTGrowth.1
  have hμ : ∀ i, μ i ∈ ModularFiniteness.GL.Loc T S := fun i => hSpanEq ▸ Submodule.subset_span ⟨i, rfl⟩
  have hDecomp : ∀ z, ratMatrixLinearMap κ (ratMatrixLinearMap μ z) + ratMatrixLinearMap κ' (ratMatrixLinearMap μ' z) = z := fun z =>
    funext fun j => decomposition_recovers_coord μ μ' κ κ' hDualSpec z j
  have hinj : ∀ u E u' E', ratMatrixLinearMap κ u + ratMatrixLinearMap κ' E = ratMatrixLinearMap κ u' + ratMatrixLinearMap κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @hInj 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [rational_linear_map_apply] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hInverse8 : ∀ u E, ratMatrixLinearMap μ' (ratMatrixLinearMap κ u + ratMatrixLinearMap κ' E) = E := fun u E => (hinj _ _ _ _ (hDecomp _)).2
  have hReEq9 : On2 S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    on_mono hS fun m x h j => (hUpperHalf _ h.1 j).2
  obtain ⟨r, B, ρ, hr, hBSpec, hinv, hQ⟩ := hReduction44 s' ℓ μ μ' κ κ' hDecomp (by
    choose C hC using fun i => local_form_near_constant hOneLeT19 hReEq9 (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have hExpand16 : 0 ≤ T m := by linarith [hOneLeT19 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hExpand16)
  obtain ⟨S1, hs1, hb1, hS1Spec⟩ := exists_subdatum_large_imaginary hTGrowth hSpecialLinear2 hMax (on_mono hS fun m x h j => (hUpperHalf _ h.1 j).1)
  let cd : ZetaApproximationData M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (expMap ζ), HasLocalFactorNetwork, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', hSubsetSpec, hLimitSpec, hConvSpec, hx0, hcb⟩ := ModularFiniteness.GL.LinearAlgebraToolkit.concentrateNearBasePoint_holds
    ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds ModularFiniteness.F.CharacterToolkit.coveringLargeSubfamily_holds (X M.K 0) T hTGrowth S1 cd.bigN
    (fun q => cd.zetaCoordinate (cd.indexEquivFin.symm q)) (by
      intro q η hη
      have hRpowLower2 : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hOneLeT19 m) hη.le
      generalize cd.indexEquivFin.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have hTPos2 : 0 < T m := by linarith [hOneLeT19 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hTPos2]
        exact ((div_le_one hTPos2).2 hb).trans (hRpowLower2 m)
      · obtain ⟨C, hC⟩ := local_form_near_constant hOneLeT19 hReEq9 (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, hBSpec.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (ratMatrixLinearMap μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (hRpowLower2 m))
    hb1
  have hsub : boundedSubdatumEmbedding S' S := fun m => (hSubsetSpec m).trans (hs1 m)
  have hS' := eventuallyOn_of_subfamily hS hsub
  have hMemImage3 : ∀ {m : ℕ} {y : X cd.bigN cd.ℓ}, y ∈ (cd.Frame2 x0).xLeft S' m ↔ ∃ x ∈ S' m, cd.copyIndex x0 m x = y :=
    fun {m y} => ModularFiniteness.PointCountReduction.FrameTransferLemmas.mem_coord_image_iff2 (Frame2 := cd.Frame2 x0)
  have hTransfer16 : ∀ {P : ℕ → X cd.bigN cd.ℓ → Prop}, On2 S' (fun m x => P m (cd.copyIndex x0 m x)) →
      On2 ((cd.Frame2 x0).xLeft S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := hMemImage3.1 hy
    exact hm x hx
  have hbase : Base T ((cd.Frame2 x0).xLeft S') := by
    refine ⟨η', hConvSpec, hTransfer16 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [hOneLeT19 m]) _)).2
      fun q => hm q x hx
  have hEventuallyMem4 : ∀ᶠ m in PointCountHypotheses, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have hFrameConv : ∀ G, isModelledFunction T ((cd.Frame2 x0).xLeft S') (cd.hScaledFixed x0 G) := by
    rintro (e | k | l)
    · exact modelled_mvpoly_eval closedUnderAdd_holds closedUnderMul_holds representable_smul_seq representable_const_and_coords hTTendsto _ (cd.rescaled_coord_definable x0 hTTendsto _) (Pm e) δ
        (hDegBound22 e)
    · refine modelled_sum closedUnderAdd_holds representable_smul_seq representable_const_and_coords hTTendsto Finset.univ
        (fun i m y => a m k i * F i (expMap (cd.zeta x0 m y)))
        fun i _ => modelled_const_mul representable_smul_seq hTTendsto (fun m => a m k i) ?_
      refine cd.analytic_exp_zeta_definable x0 hTGrowth hDecomp _ hbase 𝔉 (fun ζ h j => (hUpperHalf ζ h j).1) hEventuallyMem4
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ ModularFiniteness.GL.Loc T S)
        (fun j hj => (hErrorBound j).1 (not_not.1 hj)) (fun j hj => ⟨?_, hTransfer16 ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, hS1Spec j hj] with m h1 h2 using h2 _ (hSubsetSpec m h1)
      · filter_upwards [hS1Spec j hj] with m hm x hx
        rw [cd.zeta_of_copy x0 hDecomp]
        exact hm x (hSubsetSpec m hx)
    · exact cd.polynomial_output_definable x0 hTTendsto _ degBound4 hDegLe33 l
  have hFrameVanish : ∀ G, On2 S' (fun m x => cd.hScaledFixed x0 G m (cd.copyIndex x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 hPolyVanish2, hinv] with m h1 h2 h3 x hx
    have h4 := (hIff7 _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.rescaledLatticeCoord x0 m _) _ = 0
      rw [cd.rescaled_coord_of_copy x0 hOneLeT19]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.zeta_of_copy x0 hDecomp]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.rescaledLatticeCoord x0 m _) (cd.correctedZeta x0 m _)) (HasLocalFactorNetwork m l) = 0
      obtain ⟨E, e2⟩ := cd.corrected_zeta_of_copy x0 hDecomp m x
      rw [cd.rescaled_coord_of_copy x0 hOneLeT19, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.bigN cd.ℓ}, (∀ i, (cd.Frame2 x0).f i m y = 0) →
      ∀ G, cd.hScaledFixed x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [ZetaApproximationData.Frame2] using this
  refine ⟨S', cd.Frame2 x0, hsub, hLimitSpec, ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.copyIndex x0 m x = cd.copyIndex x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.zeta_of_copy x0 hDecomp m x, ← cd.zeta_of_copy x0 hDecomp m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      filtration3 := fun q => hFrameConv _
      definable := fun q => hTransfer16 (hFrameVanish _)
      embedding2 := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.hScaledFixed x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      firstMem := fun m x _ => cd.rescaled_coord_of_copy x0 hOneLeT19 m x
      decompMem := fun m x _ => cd.zeta_of_copy x0 hDecomp m x
      egInjective := fun e e' h => Sum.inl_injective (cd.indexEquivFin.injective h)
      applyEq := fun m x e => rfl
      cardLe3 := cd.exists_affine_decomposition_polyBound x0 hTTendsto
      coeff_operator_eigen_eq := fun m x => cd.snd_eq_dual_of_zeta x0 hInverse8 m x
      finrank_add_eq := by
        show ℓ + Module.finrank ℚ (ModularFiniteness.GL.Loc T S) = M.K
        rw [← hSpanEq, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      linearComboNotMem := fun point hκ hm => hκ (hcomp point hm)
      rankLe := hr
      separated2 := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := hMemImage3.1 hy
        obtain ⟨x', -, rfl⟩ := hMemImage3.1 hy'
        exact (cd.block_defect_of_copy x0 m x).trans (cd.block_defect_of_copy x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 hyPos hy0
        obtain ⟨x, -, rfl⟩ := hMemImage3.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.hLin2 m y = cd.projective_height_properties x0 m := hh.trans (cd.block_defect_of_copy x0 m x)
        refine (hIff7 _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show IsTranslationBound (HasLocalFactorNetwork m) (cd.rescaledLatticeCoord x0 m y) (cd.zeta x0 m y)
        rw [cd.zeta_eq_corrected_of_defect x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      torsion_card_eq_of_base_change := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.torsion_card_eq_of_base_change x0 hOneLeT19 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [hOneLeT19 m]) _)

end

end Siegel2.Count2.LatticeCoordinateRescaling
