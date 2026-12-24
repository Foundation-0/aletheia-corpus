/- Reading edition
Defines theta jet transformations and linear coordinates for evaluation points,
establishes properties of the Siegel domain, and derives uniform quadratic bounds and
compact containment for reduced points.
-/

import P.Periods.Q.QuadraticThetaJetsAndFrameFactorization
import P.Periods.T.ThetaFibreDerivativeDeterminants

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ}

def thetaJetWeight (e : Bool) (x : Fin g → ℂ) : ThetaColumnIndex g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def weightedThetaJetSeries (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g →
    ℂ) (b : RealCoordinatePair (Fin g))
    (t : ThetaColumnIndex g) : ℂ :=
  ∑' l, thetaJetWeight e (shiftedIndex3 b l) t * (expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z)) * term Ω b l)

def HasBlockDeterminantShape (c : ℂ) (B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧
    Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure ThetaJetTransformation (g M : ℕ) where
  left : BoundedCoordinatePair (Fin g) M → BoundedCoordinatePair (Fin g) M
  right : BoundedCoordinatePair (Fin g) M → BoundedCoordinatePair (Fin g) M
  phase : ThetaRowIndex g M → ℂ
  leftSurj2 : Function.Surjective left
  rightSurj2 : Function.Surjective right
  phasePow : ∀ r, phase r ^ (4 * M ^ 2) = 1
  map_covers : ∀ χ, CoversQuarterClasses χ → CoversQuarterClasses (left ∘ χ)

namespace ThetaJetTransformation

variable (s : ThetaJetTransformation g M)

noncomputable def transformedJetRow (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g M) : ThetaColumnIndex g → ℂ :=
  s.phase r • thetaJetEntry M P (r.map s.left s.right)

def HasTriangularJetRelation (c d : ℂ) (P Q : ThetaEvaluationPoint g) : Prop := ∃ B, HasBlockDeterminantShape c B ∧
  ∀ r, thetaJetEntry M P r = (if r.isRight then d else c) • s.transformedJetRow Q r ᵥ* B

def AffineCompatible (P Q : ThetaEvaluationPoint g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.HasTriangularJetRelation c d P Q

def IsBijectiveOnPeriods : Prop :=
  (∀ P, IsPeriodMatrix P.1 → ∃ Q, IsPeriodMatrix Q.1 ∧ s.AffineCompatible P Q) ∧ ∀ Q, IsPeriodMatrix Q.1 →
    ∃ P, IsPeriodMatrix P.1 ∧ s.AffineCompatible P Q

end ThetaJetTransformation

noncomputable def shiftedImaginaryQuadraticForm (P : ThetaEvaluationPoint g) (x : Fin g → ℝ) : ℝ :=
  imaginaryQuadForm P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure IsReducedThetaPoint (M : ℕ) (P : ThetaEvaluationPoint g) : Prop where
  reduced : IsSiegelReduced3 P.1
  reBound : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ shiftedImaginaryQuadraticForm P fun i => l i / M

structure ThetaPointLowerBound (M R : ℕ) (P : ThetaEvaluationPoint g) : Prop where
  imLowerBound : ImaginaryPartLowerBound (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ shiftedImaginaryQuadraticForm P fun i => l i / M

noncomputable def thetaPointOfCoords (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : ThetaEvaluationPoint g :=
  (periodMatrixOfCoords M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def thetaCoordinateShiftExponent (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem theta_point_of_coords_add_smul (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    thetaPointOfCoords M (ξ + t • v) = thetaPointOfCoords M ξ + t • thetaPointOfCoords M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change periodMatrixOfCoords M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [period_matrix_add_smul]
    ext i j
    simp only [thetaPointOfCoords, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [thetaPointOfCoords, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem theta_point_period_is_symm (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (thetaPointOfCoords M ξ).1.IsSymm := by
  exact (period_matrix_is_symm _).add (isSymm_diagonal _)

private noncomputable def thetaPointLinearMap (g M : ℕ) :
    (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] ThetaEvaluationPoint g where
  toFun := thetaPointOfCoords M
  map_add' ξ v := by simpa using theta_point_of_coords_add_smul ξ v 1
  map_smul' t v := by
    have h0 : thetaPointOfCoords M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [thetaPointOfCoords, periodMatrixOfCoords]
    simpa [h0] using theta_point_of_coords_add_smul (M := M) 0 v t

private theorem siegel_iff_imaginary_form_pos :
    IsPeriodMatrix (thetaPointOfCoords M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < imaginaryQuadForm (thetaPointOfCoords M ξ).1 x := by
  refine ⟨fun h x hx => by
    simpa [imaginaryQuadForm] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨theta_point_period_is_symm ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [imaginaryQuadForm] using h x hx
  exact isHermitian_iff_isSymm.2 ((theta_point_period_is_symm ξ).map _)

private theorem imaginary_form_add_const (t : ℂ) (x : Fin g → ℝ) :
    imaginaryQuadForm (thetaPointOfCoords M fun j => ξ j + t).1 x = imaginaryQuadForm (thetaPointOfCoords M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (thetaPointOfCoords M fun j => ξ j + t).1.map Complex.im = (thetaPointOfCoords M ξ).1.map Complex.im
    +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [thetaPointOfCoords, periodMatrixOfCoords, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [imaginaryQuadForm, imaginaryQuadForm, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem shifted_imaginary_form_add_const (t : ℂ) (x : Fin g → ℝ) :
    shiftedImaginaryQuadraticForm (thetaPointOfCoords M fun j => ξ j + t) x = shiftedImaginaryQuadraticForm (thetaPointOfCoords M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [shiftedImaginaryQuadraticForm, shiftedImaginaryQuadraticForm, imaginary_form_add_const]
  simp only [thetaPointOfCoords, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add,
    Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem coords_eq_zero_of_theta_point_zero (hM : M ≠ 0) (h : thetaPointOfCoords M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 :=
    fun i => by simpa [thetaPointOfCoords, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : periodMatrixOfCoords M (ξ ∘ .inl) = 0 := by simpa [thetaPointOfCoords, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (eq_zero_of_period_matrix_eq_zero hM h1) j
  · exact h2 i

theorem exists_theta_coords_of_is_symm (hM : M ≠ 0) {P : ThetaEvaluationPoint g} (h : P.1.IsSymm) :
    ∃ ξ, thetaPointOfCoords M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := exists_period_coords_of_is_symm hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [thetaPointOfCoords, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη,
    sub_add_cancel]

theorem is_open_siegel_coords :
    IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
    imaginaryQuadForm (thetaPointOfCoords M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
      (thetaPointOfCoords M z.1).1 :=
      ((thetaPointLinearMap g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < imaginaryQuadForm (thetaPointOfCoords M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (siegel_iff_imaginary_form_pos.1 h x (by
        rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine siegel_iff_imaginary_form_pos.2 fun x hx => ?_
  have hInvNormPos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [imaginaryQuadForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left hInvNormPos).1 ((mul_pos_iff_of_pos_left hInvNormPos).1 h3)

theorem is_preconnected_siegel_coords :
    IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => siegel_iff_imaginary_form_pos.2 fun x hx => ?_
  have e : (thetaPointOfCoords M (a • ξ + b • η)).1.map Complex.im =
      a • (thetaPointOfCoords M ξ).1.map Complex.im + b • (thetaPointOfCoords M η).1.map Complex.im := by
    have e1 : thetaPointOfCoords M (a • ξ + b • η) = (a : ℂ) • thetaPointOfCoords M ξ +
      (b : ℂ) • thetaPointOfCoords M η := by
      have := (thetaPointLinearMap g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [imaginaryQuadForm, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (siegel_iff_imaginary_form_pos.1 hξ x hx) (siegel_iff_imaginary_form_pos.1 hη x hx) ha hb
    hab

theorem is_compact_theta_point_preimage (hM : M ≠ 0) {K : Set (ThetaEvaluationPoint g)} (hK : IsCompact K) :
    IsCompact {ξ | thetaPointOfCoords M ξ ∈ K} := by
  exact ((thetaPointLinearMap g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => coords_eq_zero_of_theta_point_zero hM h)).isCompact_preimage hK

theorem siegel_add_const_of_im_nonneg (h : IsPeriodMatrix (thetaPointOfCoords M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    IsPeriodMatrix (thetaPointOfCoords M fun j => ξ j + t).1 := by
  refine siegel_iff_imaginary_form_pos.2 fun x hx => ?_
  rw [imaginary_form_add_const]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (siegel_iff_imaginary_form_pos.1 h x hx) (by positivity)

theorem ThetaPointLowerBound.isPeriodMatrix2 {R : ℕ} (hR : R ≠ 0) (h : ThetaPointLowerBound M R (thetaPointOfCoords M ξ)) :
    IsPeriodMatrix (thetaPointOfCoords M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine siegel_iff_imaginary_form_pos.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.imLowerBound x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ThetaPointLowerBound.double_radius {R : ℕ} (hR : R ≠ 0) {P : ThetaEvaluationPoint g} (h : ThetaPointLowerBound M R P) :
    ThetaPointLowerBound M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.imLowerBound x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem ThetaPointLowerBound.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B)
    (h : ThetaPointLowerBound M R (thetaPointOfCoords M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ThetaPointLowerBound M (2 * R) (thetaPointOfCoords M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x :=
    fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have hHalfSplit : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have hCont20 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by
      linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ imaginaryQuadForm (thetaPointOfCoords M ξ).1 x := h.imLowerBound x
    change _ ≤ imaginaryQuadForm _ x
    rw [imaginary_form_add_const]
    rw [one_div_mul_eq_div, hHalfSplit] at h7
    rw [add_zero] at hCont20
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have hSumLe : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have hCont20 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have hInvLeR : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, hHalfSplit] at h7
    rw [add_div] at hCont20
    rw [e, shifted_imaginary_form_add_const]
    push_cast
    linarith

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g} {s : ThetaJetTransformation g M}
    {c d : ℂ}

private theorem det_option_upper_triangular (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem ThetaJetTransformation.HasTriangularJetRelation.value2 (h : s.HasTriangularJetRelation c d P Q) (r : ThetaRowIndex g M)
    (e : Bool) :
    thetaJetEntry M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.transformedJetRow Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem ThetaJetTransformation.HasTriangularJetRelation.thetaFibreDeterminant_pow_four (h : s.HasTriangularJetRelation c d P Q) (f : Option (Fin g) →
    BoundedCoordinatePair (Fin g) M) :
    thetaFibreDeterminant M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) =>
        s.transformedJetRow Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) =>
    thetaJetEntry M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.transformedJetRow Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.transformedJetRow Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [ThetaJetTransformation.transformedJetRow, thetaJetEntry]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Fintype.sum_option, zero]
  rw [thetaFibreDeterminant, e, det_smul, det_mul, det_option_upper_triangular, mul_pow, mul_pow, hA,
    Fintype.card_option, Fintype.card_fin]
  ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem imaginary_quadratic_form_add (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    imaginaryQuadForm Ω (v + x) = imaginaryQuadForm Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + imaginaryQuadForm Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [imaginaryQuadForm, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem IsSiegelReduced3.abs_imaginary_mul_vec_le (h : IsSiegelReduced3 Ω) {v : Fin g → ℝ} {r : ℝ} (hWitness : ∀ i,
    |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (hWitness i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem exists_gap_between_powers {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e =>
    le_antisymm (key k k' e) (key k' k e.symm)

theorem exists_int_shift_reducing_quadForm (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSiegelReduced3 Ω → ∀ u : Fin g → ℝ,
    ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (imaginaryQuadForm Ω fun i => u i - n i) + (∑ i,
        (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ imaginaryQuadForm Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := exists_gap_between_powers L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := imaginary_quadratic_form_add h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i =>
    sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * imaginaryQuadForm Ω fun i => n i := h.hermite.form _
  have hSqSumLe : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.diagImLowerBound i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i =>
    u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.abs_imaginary_mul_vec_le (fun i => (hn i).1) j)
      (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.diagImLowerBound j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

theorem uniform_lower_bound_of_reduced (g : ℕ) : factorialPowerBound g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : ThetaEvaluationPoint g, IsReducedThetaPoint M P → ThetaPointLowerBound M (factorialPowerBound g) P := by
  have hρ := exists_int_shift_reducing_quadForm g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤
    factorialPowerBound g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize factorialPowerBound g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.four_point_height_bound x
    have b : 0 ≤ imaginaryQuadForm P.1 x := h.reduced.isPeriodMatrix.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.isPeriodMatrix.2.isUnit fun i => (P.2 i).im
  have form (x) : shiftedImaginaryQuadraticForm P x = imaginaryQuadForm P.1 (a + x) - imaginaryQuadForm P.1 a := by
    rw [imaginary_quadratic_form_add h.reduced.symm, ha, shiftedImaginaryQuadraticForm]
    ring
  have hApprox (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ shiftedImaginaryQuadraticForm P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i =>
      (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := hApprox 0
    have z : (n i : ℝ) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [shiftedImaginaryQuadraticForm, imaginaryQuadForm, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := hApprox l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem exists_compact_of_reduced_and_bounded (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (ThetaEvaluationPoint g), IsCompact K ∧
    (∀ P ∈ K, IsPeriodMatrix P.1) ∧ ∀ P, IsReducedThetaPoint M P → imaginaryTrace2 P.1 ≤ r → P ∈ K := by
  refine ⟨_, (isCompact_reduced_bounded_trace g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.isPeriodMatrix, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [shiftedImaginaryQuadraticForm, imaginaryQuadForm, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.diagImLowerBound i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.diagImLowerBound i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.reBound i) (abs_le.2 ⟨by
    linarith, by linarith⟩))

end Reduction24

end
