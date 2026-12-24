/- Reading edition
Proves coefficient house bounds for products of linear forms, block diagonal matrix
identities, and invertibility and entry bounds for the vertex and flagged matrices,
identifying the torus conjugate subspace as an infimum of branches.
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.C.ConjugateBlockProducts
public import P.Auxiliary.P.PolynomialCoefficientMatrices
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.F.FilteredWindowShiftRelations

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

namespace TorusConjugateMatrices

variable {L : Type} [Field L] [NumberField L]

theorem house_neg (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem house_one6 : NumberField.house (1 : L) = 1 := by
  simpa using NumberField.house_pow (1 : L) 0

def CoeffHouseBoundedBy (c : ℝ) (F : (𝓞 L)[X]) : Prop :=
  ∀ n, NumberField.house (algebraMap (𝓞 L) L (F.coeff n)) ≤ c

theorem coeffHeightBound_one : CoeffHouseBoundedBy (L := L) 1 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split_ifs
  · simp [house_one6]
  · simp [NumberField.house]

theorem coeffHeightBound_linear_mul {c H : ℝ} {F : (𝓞 L)[X]} (hF : CoeffHouseBoundedBy c F) {a b : 𝓞 L}
    (ha : NumberField.house (algebraMap (𝓞 L) L a) ≤ H) (hb : NumberField.house (algebraMap (𝓞 L) L b) ≤ H) :
    CoeffHouseBoundedBy (2 * H * c) ((C a * X + C b) * F) := by
  have hc : 0 ≤ c := le_trans (NumberField.house_nonneg _) (hF 0)
  have hH : 0 ≤ H := le_trans (NumberField.house_nonneg _) ha
  have key : ∀ (x : 𝓞 L) (m : ℕ), NumberField.house (algebraMap (𝓞 L) L x) ≤ H →
      NumberField.house (algebraMap (𝓞 L) L (x * F.coeff m)) ≤ H * c := by
    intro x m hx
    rw [map_mul]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (hF m) (NumberField.house_nonneg _) hH)
  intro n
  rcases n with _ | n
  · have e : ((C a * X + C b) * F).coeff 0 = b * F.coeff 0 := by
      simp [add_mul, mul_assoc, coeff_C_mul]
    rw [e]; nlinarith [key b 0 hb]
  · have e : ((C a * X + C b) * F).coeff (n + 1) = a * F.coeff n + b * F.coeff (n + 1) := by
      simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [e, map_add]
    have h1 := key a n ha; have h2 := key b (n + 1) hb
    have := NumberField.house_add_le (algebraMap (𝓞 L) L (a * F.coeff n)) (algebraMap (𝓞 L) L (b * F.coeff (n + 1)))
    linarith

theorem coeffHeightBound_linearForm_pow_mul {c H : ℝ} {F : (𝓞 L)[X]} (hF : CoeffHouseBoundedBy c F) {g : Matrix (Fin 2) (Fin 2) (𝓞 L)}
    {i : Fin 2} (hg : ∀ j, NumberField.house (algebraMap (𝓞 L) L (g i j)) ≤ H) (n : ℕ) :
    CoeffHouseBoundedBy ((2 * H) ^ n * c) (LocalModels.linearForm g i ^ n * F) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have := coeffHeightBound_linear_mul ih (hg 0) (hg 1)
    have e1 : (2 * H) ^ (n + 1) * c = 2 * H * ((2 * H) ^ n * c) := by ring
    have e2 : LocalModels.linearForm g i ^ (n + 1) * F = (C (g i 0) * X + C (g i 1)) * (LocalModels.linearForm g i ^ n * F) := by
      rw [pow_succ', mul_assoc]
      rfl
    rw [e1, e2]
    exact this

end TorusConjugateMatrices

namespace TorusConjugateMatrices

theorem sum_coeff_mul_X_pow_eq_coeff_mul {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem multMatrix_mul_multMatrix3 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    LocalModels.multMatrix Q n n * LocalModels.multMatrix R n n = LocalModels.multMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, LocalModels.multMatrix]
  rw [sum_coeff_mul_X_pow_eq_coeff_mul Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem exists_multMatrix_right_inverse {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], LocalModels.multMatrix Q n n * LocalModels.multMatrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [multMatrix_mul_multMatrix3]
  have hQMulC : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [LocalModels.multMatrix, Matrix.one_apply]
  rw [hQMulC, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

variable {L : Type} [Field L] {k m : ℕ}

def matrixBlock (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_mul2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : matrixBlock f * matrixBlock g = matrixBlock fun v => f v * g v := by
  ext p p'
  simp only [matrixBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrix_block_one : matrixBlock (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [matrixBlock, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end TorusConjugateMatrices

namespace TorusConjugateMatrices

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem mappedLift_inv_eq_adjugate (E : h.ExpansionData k) (v : Fin k) : (E.mappedLift v)⁻¹ = (E.mappedLift v).adjugate := by
  rw [Matrix.inv_def, E.one v]
  simp

theorem house_mapped_lift_le (E : h.ExpansionData k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L (E.mappedLift v i j)) ≤ (E.H : ℝ) := by
  simpa using E.bound v i j

theorem house_mappedLift_inv_entry_le (E : h.ExpansionData k) (v : Fin k) (i j : Fin 2) :
    NumberField.house (algebraMap (𝓞 L) L ((E.mappedLift v)⁻¹ i j)) ≤ (E.H : ℝ) := by
  rw [mappedLift_inv_eq_adjugate, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [house_neg, house_mapped_lift_le]

theorem coeffHeightBound_prod_pow (E : h.ExpansionData k) (b : ℕ) (s : Finset (Fin k)) :
    CoeffHouseBoundedBy ((2 * (E.H : ℝ)) ^ (2 * b * s.card)) (∏ w ∈ s, shiftOverlap E w ^ (2 * b)) := by
  induction s using Finset.induction_on with
  | empty => simpa using coeffHeightBound_one (L := L)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := coeffHeightBound_linearForm_pow_mul ih (g := E.mappedLift a) (i := 0) (fun j => house_mapped_lift_le E a 0 j) (2 * b)
    rw [show 2 * b * (s.card + 1) = 2 * b + 2 * b * s.card by ring, pow_add]
    exact this

theorem one_le_two_mul_height (E : h.ExpansionData k) : (1 : ℝ) ≤ 2 * (E.H : ℝ) := by
  have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  linarith

theorem house_vertexProduct_entry_le (E : h.ExpansionData k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (expansionSize k b)) :
    NumberField.house (algebraMap (𝓞 L) L (vertexProduct E b p j)) ≤ (2 * (E.H : ℝ)) ^ expansionSize k b := by
  have h1 := coeffHeightBound_linearForm_pow_mul (coeffHeightBound_one (L := L)) (g := (E.mappedLift p.1)⁻¹) (i := 1)
    (fun j => house_mappedLift_inv_entry_le E p.1 1 j) (expansionSize k b - 1 - j)
  have h2 := coeffHeightBound_linearForm_pow_mul h1 (g := (E.mappedLift p.1)⁻¹) (i := 0) (fun j => house_mappedLift_inv_entry_le E p.1 0 j) j
  simp only [mul_one, ← pow_add] at h2
  refine (h2 p.2).trans (pow_le_pow_right₀ (one_le_two_mul_height E) ?_)
  have := j.2; omega

theorem house_flaggedBoxes_entry_le (E : h.ExpansionData k) (b : ℕ) (r : Fin (expansionSize k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house (algebraMap (𝓞 L) L (expansionCoeffMatrix E b r p)) ≤ (2 * (E.H : ℝ)) ^ expansionSize k b := by
  have h0 := coeffHeightBound_prod_pow E b (Finset.univ.erase p.1)
  have h1 := coeffHeightBound_linearForm_pow_mul h0 (g := E.mappedLift p.1) (i := 1) (fun j => house_mapped_lift_le E p.1 1 j) (2 * b - 1 - p.2)
  have h2 := coeffHeightBound_linearForm_pow_mul h1 (g := E.mappedLift p.1) (i := 0) (fun j => house_mapped_lift_le E p.1 0 j) p.2
  simp only [← mul_assoc, ← pow_add] at h2
  refine (h2 r).trans (pow_le_pow_right₀ (one_le_two_mul_height E) ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h2b := p.2.2; have hk := p.1.2
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold expansionSize; simp only [Nat.add_sub_cancel]
  rw [show 2 * (k' + 1) * b = 2 * b * k' + 2 * b by ring]
  generalize 2 * b * k' = t; omega

theorem blockProduct_map_eq_matrixBlock (E : h.ExpansionData k) (b : ℕ) :
    (ConjugateBlockProducts.blockDiagonalProduct E b).map (algebraMap (𝓞 L) L) =
      matrixBlock fun v => LocalModels.multMatrix ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ConjugateBlockProducts.blockDiagonalProduct, matrixBlock, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [LocalModels.multMatrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem vertex_mul_flagged_eq_matrixBlock (E : h.ExpansionData k) (b : ℕ) :
    (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) =
      matrixBlock fun v => LocalModels.multMatrix ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ConjugateBlockProducts.vertex_mul_flagged_eq_block, blockProduct_map_eq_matrixBlock]

theorem map_matrixBlock_multMatrix_le (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    SubmoduleModel.Sub.map (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) (stepTensor2 h z b) ≤ stepTensor2 h z b := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2]
  unfold stepTensor2 at hx ⊢
  rw [LocalModels.mem_sigmaTensor_iff] at hx ⊢
  intro p
  rw [arithmeticAction_apply]
  have e : (fun _ : Unit => ∑ p', (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (hx p')
  · have h0 : (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [matrixBlock, Matrix.of_apply, LocalModels.multMatrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

def expansionIndexEquiv (k b : ℕ) : Fin k × Fin (2 * b) ≃ Fin (expansionSize k b) :=
  finProdFinEquiv.trans (finCongr (by unfold expansionSize; ring))

theorem exists_step_preserving_middle_inverse (E : h.ExpansionData k) (b : ℕ) :
    ∃ D : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L,
      (∀ z : Fin k → h.W.M.F, SubmoduleModel.Sub.map D (stepTensor2 h z b) ≤ stepTensor2 h z b) ∧
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) * D * (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) = 1 := by
  choose R hR using fun v => exists_multMatrix_right_inverse ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ConjugateBlockProducts.erasedProduct_coeff_zero_ne_zero E b v))
    (2 * b)
  refine ⟨matrixBlock fun v => LocalModels.multMatrix (R v) (2 * b) (2 * b), fun z => map_matrixBlock_multMatrix_le z b R, ?_⟩
  have h1 : (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      ((toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) *
        matrixBlock fun v => LocalModels.multMatrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [← Matrix.mul_assoc, vertex_mul_flagged_eq_matrixBlock, block_mul2]
    simp only [hR]
    exact matrix_block_one
  exact (Matrix.mul_eq_one_comm_of_equiv (expansionIndexEquiv k b)).mp h1

theorem map_inv_of_det_one (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) :
    (g.map (algebraMap (𝓞 L) L))⁻¹ = g⁻¹.map (algebraMap (𝓞 L) L) := by
  have h1 : (g.map (algebraMap (𝓞 L) L)).det = 1 := by
    have := RingHom.map_det (algebraMap (𝓞 L) L) g
    rw [hg, map_one] at this
    exact this.symm
  rw [Matrix.inv_def, Matrix.inv_def, h1, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem action_vertexProduct_eq_symPow (E : h.ExpansionData k) (b : ℕ) (x : Fin (expansionSize k b) → h.W.M.W) (p : Fin k × Fin (2 * b))
    (hp : (p.2 : ℕ) < expansionSize k b) :
    act2 _ (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) x p = act2 _ (LocalModels.symPowMatrix (E.g p.1)⁻¹ (expansionSize k b)) x ⟨p.2, hp⟩ := by
  rw [arithmeticAction_apply, arithmeticAction_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [E.cast p.1, map_inv_of_det_one _ (E.one p.1), ← LocalModels.PolynomialAction2.map_symPowMatrix]
  rfl

end TorusConjugateMatrices

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)
variable {k : ℕ}

theorem house_vertexProduct_coe_le (E : h.ExpansionData k) (b : ℕ) (p : Fin k × Fin (2 * b)) (j : Fin (expansionSize k b)) :
    NumberField.house ((vertexProduct E b p j : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ expansionSize k b := by
  simpa using TorusConjugateMatrices.house_vertexProduct_entry_le E b p j

theorem house_flaggedBoxes_coe_le (E : h.ExpansionData k) (b : ℕ) (r : Fin (expansionSize k b)) (p : Fin k × Fin (2 * b)) :
    NumberField.house ((expansionCoeffMatrix E b r p : 𝓞 L) : L) ≤ (2 * (E.H : ℝ)) ^ expansionSize k b := by
  simpa using TorusConjugateMatrices.house_flaggedBoxes_entry_le E b r p

theorem vertexProduct_mulVec_injective (E : h.ExpansionData k) (b : ℕ) : Function.Injective (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L).mulVec := by
  obtain ⟨D, -, hDSpec2⟩ := TorusConjugateMatrices.exists_step_preserving_middle_inverse E b
  intro x y hxy
  have := congrArg (fun w => Matrix.mulVec ((toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) * D) w) hxy
  simpa [Matrix.mulVec_mulVec, hDSpec2] using this

theorem torusConjugate_eq_map_flagged (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) :
    indicatorWeight h E z b = SubmoduleModel.Sub.map (toF (expansionCoeffMatrix E b)) (stepTensor2 h z b) := by
  obtain ⟨D, hD, hDSpec2⟩ := TorusConjugateMatrices.exists_step_preserving_middle_inverse E b
  apply le_antisymm
  · calc indicatorWeight h E z b = SubmoduleModel.Sub.map ((toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) * D * (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L)) (indicatorWeight h E z b) := by
          rw [hDSpec2, SubmoduleModel.Sub.map_one2]
      _ = SubmoduleModel.Sub.map (toF (expansionCoeffMatrix E b)) (SubmoduleModel.Sub.map D (SubmoduleModel.Sub.map (toF (vertexProduct E b)) (indicatorWeight h E z b))) := by
          simp only [SubmoduleModel.Sub.map_map2, Matrix.mul_assoc]
      _ ≤ SubmoduleModel.Sub.map (toF (expansionCoeffMatrix E b)) (SubmoduleModel.Sub.map D (stepTensor2 h z b)) :=
          SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap2.mpr le_rfl))
      _ ≤ SubmoduleModel.Sub.map (toF (expansionCoeffMatrix E b)) (stepTensor2 h z b) := SubmoduleModel.Sub.map_mono2 _ (hD z)
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
    unfold indicatorWeight
    rw [SubmoduleModel.Sub.comap_comap2, ← SubmoduleModel.Sub.map_le_iff_le_comap2, TorusConjugateMatrices.vertex_mul_flagged_eq_matrixBlock]
    exact TorusConjugateMatrices.map_matrixBlock_multMatrix_le z b _

theorem torusConjugate_eq_iInf_branch (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (z v) b) :
    indicatorWeight h E z b = ⨅ v, localBranchSub E z v b (expansionSize k b) := by
  have hnd : ∀ v, localBranchSub E z v b (expansionSize k b) = SubmoduleModel.Sub.comap2 (LocalModels.symPowMatrix (E.g v)⁻¹ (expansionSize k b))
      (LocalModels.productSub fun i : Fin (expansionSize k b) => (z v).step ((b : ℝ) - (i : ℝ))) := by
    intro v
    unfold localBranchSub
    rw [LocalModels.BoundedSubmoduleSystem.map_symPow_eq_comap_inv (E.det v)]
    simp only [Int.cast_natCast]
  have htop : ∀ v (i : Fin (expansionSize k b)), 2 * b ≤ (i : ℕ) → (z v).step ((b : ℝ) - (i : ℝ)) = ⊤ := by
    intro v i hi
    apply top_unique
    rw [← (hz v).2.1]
    apply (z v).anti
    have : ((2 * b : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this
    linarith
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [hnd v, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    unfold indicatorWeight stepTensor2 at hx
    rw [SubmoduleModel.Sub.mem_comap2, LocalModels.mem_sigmaTensor_iff] at hx ⊢
    intro i
    by_cases hi : (i : ℕ) < 2 * b
    · have := hx (v, ⟨i, hi⟩)
      rw [TorusConjugateMatrices.action_vertexProduct_eq_symPow E b x (v, ⟨i, hi⟩) i.2] at this
      simpa using this
    · rw [htop v i (by omega), SubmoduleModel.Sub.val_top]
      exact Submodule.mem_top
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    have hMemAll : ∀ v, x ∈ (localBranchSub E z v b (expansionSize k b)).1 := fun v => SubmoduleModel.Sub.le_iff_pointwise.mp (iInf_le _ v) hx
    unfold indicatorWeight stepTensor2
    rw [SubmoduleModel.Sub.mem_comap2, LocalModels.mem_sigmaTensor_iff]
    intro p
    have hp : (p.2 : ℕ) < expansionSize k b := by
      have := p.2.2; have := p.1.2; unfold expansionSize; nlinarith
    have h3 := hMemAll p.1
    rw [hnd, SubmoduleModel.Sub.mem_comap2, LocalModels.mem_sigmaTensor_iff] at h3
    have h4 := h3 ⟨p.2, hp⟩
    rw [TorusConjugateMatrices.action_vertexProduct_eq_symPow E b x p hp]
    simpa using h4

end ZetaTheory.GridApproximation.Scatter
