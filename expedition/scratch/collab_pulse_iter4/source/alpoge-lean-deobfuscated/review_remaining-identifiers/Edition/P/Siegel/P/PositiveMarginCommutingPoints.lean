/- Reading edition
Uses positive-definiteness margins for symplectic matrices to locate Siegel points whose
real part commutes with a given matrix, with trace bounds, uniqueness of commuting points,
and minimisation inside orbits.
-/

import P.Siegel.H.HodgeTraceMinimizationAndRigidity
import P.Siegel.K.KroneckerAdjointEntryBounds
import P.Siegel.P.PolynomialLatticeIndexBound

set_option autoImplicit false
noncomputable section
namespace Siegel2.ThetaAndLieBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {t : MatrixFamily g ℝ} {τ τ' : CoordinateFamily g}

def IsStrictlyPositiveForm (ε : ℝ) (t : MatrixFamily g ℝ) : Prop := 0 < ε ∧ (-(J (Fin g) ℝ * t) - ε • 1).PosSemidef
def CommutesWithRealPart (t : MatrixFamily g ℝ) (τ : CoordinateFamily g) : Prop := τ ∈ siegelProof g ∧ hcLe2 τ * t = t * hcLe2 τ

theorem trace_quadratic_nonneg {A B : MatrixFamily g ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (Y : MatrixFamily g ℝ) :
    0 ≤ (Yᵀ * A * Y * B).trace ∧ (A.PosDef → (Yᵀ * A * Y * B).trace = 0 → Y = 0) := by
  obtain ⟨R, rfl⟩ := LatticeIndexProof.exists_transpose_mul_eq_of_posDef B hB
  rw [show (Yᵀ * A * Y * (Rᵀ * R)).trace = ((Y * Rᵀ)ᵀ * A * (Y * Rᵀ)).trace by
    rw [← mul_assoc, trace_mul_comm, transpose_mul, transpose_transpose]; simp only [mul_assoc]]
  exact ⟨(hA.conjTranspose_mul_mul_same (Y * Rᵀ)).trace_nonneg, fun h e => hB.isUnit.mul_right_cancel (by
    rw [← mul_assoc, eq_zero_of_trace_conj_posDef_eq_zero h e, zero_mul, zero_mul])⟩

theorem J_conj_neg_mul_sub_smul (A : MatrixFamily g ℝ) (ε : ℝ) : (J (Fin g) ℝ)ᴴ * (-(J (Fin g) ℝ * A) - ε • 1) * J (Fin g) ℝ = -(A * J (Fin g) ℝ) - ε • 1 := by
  rw [conjTranspose_eq_transpose_of_trivial, J_transpose]
  simp [mul_sub, add_mul, ← mul_assoc, J_squared, sub_eq_add_neg, mul_add]

theorem posDef_neg_mul_J_swap {A : MatrixFamily g ℝ} (h : (-(J (Fin g) ℝ * A)).PosDef) : (-(A * J (Fin g) ℝ)).PosDef := by
  have := J_conj_neg_mul_sub_smul A 0
  simp only [zero_smul, sub_zero] at this
  exact this ▸ h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)))

theorem IsStrictlyPositiveForm.posDef_neg_J_mul {ε : ℝ} (h : IsStrictlyPositiveForm ε t) : (-(J (Fin g) ℝ * t)).PosDef := by
  simpa using PosDef.posSemidef_add h.2 (PosDef.one.smul h.1)

theorem IsStrictlyPositiveForm.toFamily2 {ε : ℝ} (h : IsStrictlyPositiveForm ε t) : IsInfinitesimallySymplectic t := by
  have := h.posDef_neg_J_mul.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg] at this
  rw [IsInfinitesimallySymplectic, this, neg_add_cancel]

theorem posSemidef_add_smul_one_of_abs_le {A : MatrixFamily g ℝ} (hs : Aᵀ = A) {a ε : ℝ} (h : ∀ i j, |A i j| ≤ a) (hε : Fintype.card (SymplecticIndex g) * a ≤ ε) :
    (A + ε • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [IsHermitian, hs], fun x => ?_⟩
  have h1 : ∑ i, ∑ j, -(a / 2 * (x i * x i) + a / 2 * (x j * x j)) ≤ x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 this.1) (mul_self_nonneg (x i + x j)),
      mul_nonneg (sub_nonneg.2 this.2) (mul_self_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : 0 ≤ ∑ i, x i * x i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show x ⬝ᵥ x = ∑ i, x i * x i from rfl]
  linarith [mul_le_mul_of_nonneg_right hε h2]

theorem abs_J_mul_entry_le {A : MatrixFamily g ℝ} {a : ℝ} (h : ∀ i j, |A i j| ≤ a) (i j) : |(J (Fin g) ℝ * A) i j| ≤ a ∧ |(A * J (Fin g) ℝ) i j| ≤ a := by
  constructor
  · rcases i with i | i <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _
  · rcases j with j | j <;> simpa [J, mul_apply, one_apply, neg_ite] using h _ _

theorem IsStrictlyPositiveForm.add {ε δ a : ℝ} (h : IsStrictlyPositiveForm (ε + δ) t) (h0 : 0 < ε) {u : MatrixFamily g ℝ} (hu : IsInfinitesimallySymplectic u) (ha : ∀ i j, |u i j| ≤ a)
    (hδ : Fintype.card (SymplecticIndex g) * a ≤ δ) : IsStrictlyPositiveForm ε (t + u) := by
  refine ⟨h0, ?_⟩
  convert h.2.add (posSemidef_add_smul_one_of_abs_le (A := -(J (Fin g) ℝ * u)) (by
    rw [transpose_neg, transpose_mul, J_transpose, mul_neg, neg_neg, eq_neg_of_add_eq_zero_left hu])
    (fun i j => (abs_neg _).trans_le (abs_J_mul_entry_le ha i j).1) hδ) using 1
  rw [mul_add]
  module

theorem IsStrictlyPositiveForm.conv {ε δ a b : ℝ} {u : MatrixFamily g ℝ} (h : IsStrictlyPositiveForm ε t) (h' : IsStrictlyPositiveForm δ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < a + b) :
    IsStrictlyPositiveForm (a * ε + b * δ) (a • t + b • u) := by
  refine ⟨by nlinarith [h.1, h'.1, mul_nonneg ha h.1.le, mul_nonneg hb h'.1.le, mul_pos e (mul_pos h.1 h'.1),
    mul_nonneg ha (mul_self_nonneg ε), mul_nonneg hb (mul_self_nonneg δ)], ?_⟩
  convert (h.2.smul ha).add (h'.2.smul hb) using 1
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  module

theorem continuousAt_complex_structure {α : Type} [TopologicalSpace α] {a b : α → Matrix (Fin g) (Fin g) ℝ} (ha : Continuous a)
    (hb : Continuous b) {x : α} (u : IsUnit (b x).det) :
    ContinuousAt (fun x => (a x * (b x)⁻¹).map ofReal + I • (b x)⁻¹.map ofReal) x := by
  have c1 : ContinuousAt (fun x => (b x)⁻¹) x :=
    (continuousAt_matrix_inv (b x) (NormedRing.inverse_continuousAt u.unit)).comp hb.continuousAt
  have c2 : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map ofReal := continuous_id.matrix_map continuous_ofReal
  exact (c2.continuousAt.comp (ha.continuousAt.mul c1)).add ((c2.continuousAt.comp c1).const_smul I)

variable (h1 : coefficientNorm2)
include h1

theorem positive_margin_of_entry_bound (h : τ ∈ siegelProof g) {a c : ℝ} (ha : ∀ i j, |hcLe2 τ i j| ≤ a) (c0 : 0 < c)
    (hc : Fintype.card (SymplecticIndex g) * a ≤ c) : IsStrictlyPositiveForm c⁻¹ (hcLe2 τ) := by
  obtain ⟨hTauProp2, -, hStep53, -⟩ := (h1 g).1 τ h
  have p := posDef_neg_mul_J_swap hStep53
  have s : (hcLe2 τ * J (Fin g) ℝ)ᵀ = hcLe2 τ * J (Fin g) ℝ := neg_injective p.1.eq
  have e : extendModuli τ * (hcLe2 τ * J (Fin g) ℝ) = -1 := by
    rw [extendModuli]; linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ - J (Fin g) ℝ * hTauProp2 * J (Fin g) ℝ
  have e' : hcLe2 τ * J (Fin g) ℝ * extendModuli τ = -1 := by rw [mul_assoc, J_mul_hodgeMetric, hTauProp2]
  refine ⟨inv_pos.2 c0, ?_⟩
  convert ((p.posSemidef.conjTranspose_mul_mul_same (extendModuli τ - c⁻¹ • 1)).add
    ((posSemidef_add_smul_one_of_abs_le s (fun i j => (abs_J_mul_entry_le ha i j).2) hc).smul (mul_self_nonneg c⁻¹))) using 1
  rw [conjTranspose_sub, hStep53.1.eq, conjTranspose_smul, conjTranspose_one, star_trivial, ← extendModuli]
  simp only [sub_mul, mul_sub, mul_neg, neg_mul, e, e', smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
    smul_smul, inv_mul_cancel_right₀ c0.ne']
  module

theorem commute_of_commute {ε : ℝ} (h : IsStrictlyPositiveForm ε t) (f : CommutesWithRealPart t τ) {A : MatrixFamily g ℝ} (hA : A * t = t * A) : hcLe2 τ * A = A * hcLe2 τ := by
  obtain ⟨hTauProp2, -, hStep53, -⟩ := (h1 g).1 τ f.1
  have a := trace_quadratic_nonneg h.posDef_neg_J_mul.posSemidef (posDef_neg_mul_J_swap hStep53) (hcLe2 τ * A - A * hcLe2 τ)
  have b := trace_quadratic_nonneg hStep53.posSemidef (posDef_neg_mul_J_swap h.posDef_neg_J_mul) (hcLe2 τ * A - A * hcLe2 τ)
  refine sub_eq_zero.1 (a.2 h.posDef_neg_J_mul (le_antisymm (le_of_le_of_eq (le_add_of_nonneg_right b.1) ?_) a.1))
  rw [← trace_add, extendModuli, ← trace_zero (SymplecticIndex g) ℝ]
  generalize (hcLe2 τ * A - A * hcLe2 τ)ᵀ = Z
  congr 1
  linear_combination (norm := noncomm_ring) Z * J (Fin g) ℝ * (hTauProp2 * A * t - t * A * hTauProp2 - hA - f.2 * A * hcLe2 τ -
    hcLe2 τ * hA * hcLe2 τ - hcLe2 τ * A * f.2) * J (Fin g) ℝ

theorem eq_of_real_parts_commute (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) (k : hcLe2 τ * hcLe2 τ' = hcLe2 τ' * hcLe2 τ) : τ' = τ := by
  obtain ⟨hTauProp2, -, hSum8, -⟩ := (h1 g).1 τ h
  obtain ⟨hStep53, -, hThird, -⟩ := (h1 g).1 τ' h'
  refine (h1 g).2.1 h' h ((hSum8.add hThird).isUnit.mul_left_cancel ?_)
  rw [extendModuli, extendModuli]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (hTauProp2 - hStep53 - k)

theorem abs_trace_mul_le2 (ht : IsInfinitesimallySymplectic t) (f : CommutesWithRealPart t τ) : 2 * |(hcLe2 τ * t).trace| ≤ Fintype.card (SymplecticIndex g) - (t * t).trace := by
  obtain ⟨hTauProp2, hSum8, hStep53, -⟩ := (h1 g).1 τ f.1
  have k : ∀ u : MatrixFamily g ℝ, IsInfinitesimallySymplectic u → hcLe2 τ * u = u * hcLe2 τ → 2 * (hcLe2 τ * u).trace ≤ Fintype.card (SymplecticIndex g) - (u * u).trace :=
    fun u (hu : _ = _) e => by
      have := (trace_quadratic_nonneg hStep53.posSemidef (posDef_neg_mul_J_swap hStep53) (hcLe2 τ + u)).1
      rw [IsInfinitesimallySymplectic] at hSum8
      rw [show (hcLe2 τ + u)ᵀ * extendModuli τ * (hcLe2 τ + u) * -(hcLe2 τ * J (Fin g) ℝ) = J (Fin g) ℝ * (hcLe2 τ * u + hcLe2 τ * u - 1 + u * u) * J (Fin g) ℝ by
        rw [extendModuli, transpose_add]
        linear_combination (norm := noncomm_ring) (hSum8 + hu) * hcLe2 τ * (hcLe2 τ + u) * hcLe2 τ * J (Fin g) ℝ +
          J (Fin g) ℝ * (hTauProp2 - e - (hcLe2 τ + u) * (hTauProp2 * hcLe2 τ + e * hcLe2 τ + u * hTauProp2)) * J (Fin g) ℝ,
        trace_mul_comm, ← mul_assoc, J_squared] at this
      simp only [neg_mul, one_mul, trace_neg, trace_add, trace_sub, trace_one] at this
      linarith
  have a := k t ht f.2
  have b := k (-t) (by rw [IsInfinitesimallySymplectic, transpose_neg, neg_mul, mul_neg, ← neg_add, show _ = _ from ht, neg_zero]) (by simp [f.2])
  simp only [mul_neg, neg_mul, neg_neg, trace_neg] at b
  cases abs_cases (hcLe2 τ * t).trace <;> linarith

theorem IsStrictlyPositiveForm.translateWitt {ε : ℝ} (h : IsStrictlyPositiveForm ε t) (f : τ ∈ siegelProof g) : ε * (extendModuli τ).trace ≤ (-(t * hcLe2 τ)).trace := by
  have := (trace_quadratic_nonneg (J_conj_neg_mul_sub_smul t ε ▸ h.2.conjTranspose_mul_mul_same _) ((h1 g).1 τ f).2.2.1 1).1
  rwa [transpose_one, one_mul, mul_one, sub_mul, neg_mul, mul_assoc, J_mul_hodgeMetric, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, sub_nonneg] at this

theorem IsStrictlyPositiveForm.rowSchedule {ε : ℝ} (h : IsStrictlyPositiveForm ε t) (f : CommutesWithRealPart t τ) :
    2 * (ε * (extendModuli τ).trace) ≤ Fintype.card (SymplecticIndex g) - (t * t).trace := by
  have := h.translateWitt h1 f.1
  rw [← f.2, trace_neg] at this
  linarith [abs_trace_mul_le2 h1 h.toFamily2 f, neg_abs_le (hcLe2 τ * t).trace]

theorem isCompact_trace_sublevel (b : ℝ) : IsCompact {τ ∈ siegelProof g | (extendModuli τ).trace ≤ b} := by
  let K : Set (MatrixFamily g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧ J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ Q.trace ≤ b}
  have hK : IsCompact K := (isCompact_Icc (a := -b) (b := b)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const)))
    fun Q hQ i j => abs_le.1 ((abs_entry_le_trace_of_posSemidef (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2)
  have k : ∀ Q ∈ K, ∃ τ ∈ siegelProof g, extendModuli τ = Q := fun Q hQ =>
    (exists_point_of_complex_structure (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1).imp fun τ h =>
      ⟨h.1, by simp [extendModuli, h.2, ← mul_assoc, J_squared]⟩
  let y : MatrixFamily g ℝ → Matrix (Fin g) (Fin g) ℝ := fun Q => (J (Fin g) ℝ * Q).toBlocks₂₁⁻¹
  let φ : MatrixFamily g ℝ × Matrix (Fin g) (Fin g) ℝ → CoordinateFamily g := fun p =>
    ((J (Fin g) ℝ * p.1).toBlocks₁₁ * p.2).map ofReal + I • p.2.map ofReal
  have u : ∀ τ ∈ siegelProof g, IsUnit (τ.map im).det := fun τ h => (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have e : ∀ τ ∈ siegelProof g, φ (extendModuli τ, y (extendModuli τ)) = τ := fun τ h => by
    simp only [φ, y, J_mul_hodgeMetric, hcLe2, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ (u τ h),
      nonsing_inv_mul_cancel_right _ _ (u τ h)]
    ext i j
    simp [mul_comm I]
  have c : ∀ a b : Fin g → SymplecticIndex g, Continuous fun Q : MatrixFamily g ℝ => (J (Fin g) ℝ * Q).submatrix a b := fun a b => by fun_prop
  convert hK.image_of_continuousOn (f := fun Q => φ (Q, y Q)) fun Q hQ => ContinuousAt.continuousWithinAt ?_
  · ext τ
    refine ⟨fun h => ⟨_, ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ h.1).2.2.1.posSemidef,
      by rw [J_mul_hodgeMetric, ((h1 g).1 τ h.1).1], h.2⟩, e τ h.1⟩, ?_⟩
    rintro ⟨Q, hQ, rfl⟩
    obtain ⟨τ, h, rfl⟩ := k Q hQ
    simp only [e τ h]
    exact ⟨h, hQ.2.2⟩
  · obtain ⟨τ, h, rfl⟩ := k Q hQ
    have c1 : Continuous fun Q : MatrixFamily g ℝ => (J (Fin g) ℝ * Q).toBlocks₁₁ := c .inl .inl
    have c2 : Continuous fun Q : MatrixFamily g ℝ => (J (Fin g) ℝ * Q).toBlocks₂₁ := c .inr .inl
    refine continuousAt_complex_structure c1 c2 ?_
    rw [J_mul_hodgeMetric, hcLe2, toBlocks_fromBlocks₂₁]
    exact isUnit_nonsing_inv_det _ (u τ h)

theorem commutes_iff_graph_annihilates (h : τ ∈ siegelProof g) : CommutesWithRealPart t τ ↔ periodGraphQuotient τ * t.map ofReal * periodGraphInclusion τ = 0 := by
  obtain ⟨-, hSum8, -, -, hLast⟩ := (h1 g).1 τ h
  have a : (hcLe2 τ).map ofReal * periodGraphInclusion τ = I • periodGraphInclusion τ := (hLast _).2 rfl
  have mm : ∀ A B : MatrixFamily g ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal := fun A B =>
    Matrix.map_mul (f := ofRealHom)
  refine ⟨fun f => ?_, fun e => ⟨h, ?_⟩⟩
  · have b : periodGraphQuotient τ = (periodGraphInclusion τ)ᵀ * (J (Fin g) ℝ).map ofReal := by
      rw [show (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ from Matrix.map_J _ ofRealHom]
      simp [periodGraphQuotient, periodGraphInclusion, J, transpose_fromRows, h.1.eq, fromCols_mul_fromBlocks]
    have c : periodGraphQuotient τ * (hcLe2 τ).map ofReal = -I • periodGraphQuotient τ := by
      rw [b, Matrix.mul_assoc, ← mm, eq_neg_of_add_eq_zero_right hSum8, Matrix.map_neg _ ofReal_neg, mm, Matrix.mul_neg,
        ← Matrix.mul_assoc, transpose_map, ← transpose_mul, a, transpose_smul, Matrix.smul_mul, neg_smul]
    have := congrArg (fun A : MatrixFamily g ℝ => periodGraphQuotient τ * A.map ofReal * periodGraphInclusion τ) f.2
    simp only [mm, ← Matrix.mul_assoc, c] at this
    rw [Matrix.mul_assoc _ ((hcLe2 τ).map ofReal), a, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, neg_smul,
      neg_eq_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
    exact this.resolve_left (by simp)
  · rw [Matrix.mul_assoc, ← fromRows_toRows (_ * periodGraphInclusion τ), periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul,
      add_neg_eq_zero] at e
    have b : t.map ofReal * periodGraphInclusion τ = periodGraphInclusion τ * (t.map ofReal * periodGraphInclusion τ).toRows₂ := by
      nth_rw 2 [periodGraphInclusion]
      rw [fromRows_mul, ← e, Matrix.one_mul, fromRows_toRows]
    refine sub_eq_zero.1 (add_eq_left.1 ((hLast _).1 (show _ * periodGraphInclusion τ = I • periodGraphInclusion τ from ?_)))
    rw [Matrix.map_add _ ofReal_add, Matrix.map_sub _ ofReal_sub, mm, mm, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, a, Matrix.mul_smul, b, ← Matrix.mul_assoc, a, Matrix.smul_mul, sub_self,
      add_zero]

theorem trace_nonneg_of_minimizer (h6 : SiegelCoordinateChart) (h7 : TangentSymplecticCorrespondence) (hTwoLeCube : MemSubvarietyIffCoordInSlice) {𝔫 : Lie g} {τ : CoordinateFamily g} (h : TorsionMatrixCompatibility 𝔫 τ)
    (hm : ∀ τ' ∈ lieLocus 𝔫 τ, (-(t * hcLe2 τ)).trace ≤ (-(t * hcLe2 τ')).trace) {Y : MatrixFamily g ℝ} (hY : Y ∈ project2 𝔫)
    (ha : hcLe2 τ * Y + Y * hcLe2 τ = 0) : 0 ≤ (t * (hcLe2 τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, hTauSpec⟩ := h6 g τ h.1
  obtain ⟨-, hExistsS, hTauCondition, hTauAux⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := hExistsS Y ha (symplectic_of_mem_realSpan h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ additional_joint_input_proof τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp hTauSpec fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have hLimitLower := ge_of_tendsto (((by fun_prop : Continuous fun A : MatrixFamily g ℝ =>
    (t * (hcLe2 τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr hrZeroCond
    have d1 := hm _ ((hTwoLeCube g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((hTauAux 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (hTauCondition _ hr).1
    rw [show realSliceMatrix τ ((r : ℂ) • s) = r • Y by
      rw [← s2, realSliceMatrix, realSliceMatrix, residue_partition_sum_mem, residue_partition_sum_mem, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [Function.comp_apply] at d1 ⊢
    generalize hcLe2 (sliceToPoint τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = hcLe2 τ - r • (hcLe2 τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) hrZeroCond)
  rw [mul_add, trace_add] at hLimitLower
  linarith

theorem exists_commuting_point_in_orbit (h5 : SpecialLieStructure) (h6 : SiegelCoordinateChart) (h7 : TangentSymplecticCorrespondence) (hTwoLeCube : MemSubvarietyIffCoordInSlice) (hIntBound3 : SubvarietyBasicProperties) {𝔫 : Lie g} (h : TorsionMatrixCompatibility 𝔫 τ) {ε : ℝ}
    (c : IsStrictlyPositiveForm ε t) (ht : t ∈ project2 𝔫) : ∃ τ₁ ∈ lieLocus 𝔫 τ, CommutesWithRealPart t τ₁ := by
  have K := isCompact_trace_sublevel (g := g) h1 ((-(t * hcLe2 τ)).trace / ε)
  have cc := (h1 g).2.2.1.mono (Set.sep_subset _ fun τ' => (extendModuli τ').trace ≤ (-(t * hcLe2 τ)).trace / ε)
  have hm : ∀ τ' ∈ siegelProof g, (-(t * hcLe2 τ')).trace ≤ (-(t * hcLe2 τ)).trace → (extendModuli τ').trace ≤ _ := fun τ' a b =>
    (le_div_iff₀' c.1).2 ((c.translateWitt h1 a).trans b)
  obtain ⟨τ₁, m1, m0⟩ := (K.of_isClosed_subset (cc.preimage_isClosed_of_isClosed K.isClosed
    ((project2 𝔫).closed_of_finiteDimensional.preimage (continuous_sub_right (hcLe2 τ)))) Set.inter_subset_left).exists_isMinOn
    ⟨τ, ⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩ (f := fun τ => (-(t * hcLe2 τ)).trace)
    ((by fun_prop : Continuous fun A : MatrixFamily g ℝ => (-(t * A)).trace).comp_continuousOn (cc.mono Set.inter_subset_left))
  have hTraceMin : ∀ τ' ∈ lieLocus 𝔫 τ, (-(t * hcLe2 τ₁)).trace ≤ (-(t * hcLe2 τ')).trace := fun τ' h' => (le_total _ _).elim
    (fun a => m0 ⟨⟨h'.1, hm τ' h'.1 a⟩, h'.2⟩) (le_trans (m0 ⟨⟨h.1, hm τ h.1 le_rfl⟩, by simp⟩))
  obtain ⟨n1, e, -⟩ := (hIntBound3 g 𝔫 τ h).2.1 τ₁ ⟨m1.1.1, m1.2⟩
  rw [← e] at hTraceMin
  obtain ⟨hTauProp2, -⟩ := (h1 g).1 τ₁ n1.1
  have hCommAnticommutes : ∀ B, hcLe2 τ₁ * (hcLe2 τ₁ * B - B * hcLe2 τ₁) + (hcLe2 τ₁ * B - B * hcLe2 τ₁) * hcLe2 τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) hTauProp2 * B - B * hTauProp2
  have hTraceZero : ∀ Y ∈ project2 𝔫, hcLe2 τ₁ * Y + Y * hcLe2 τ₁ = 0 → (t * Y).trace = 0 := fun Y hY ha => by
    have e : hcLe2 τ₁ * (hcLe2 τ₁ * Y - Y * hcLe2 τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) hTauProp2 * (Y + Y) - hcLe2 τ₁ * ha
    have c1 := trace_nonneg_of_minimizer h1 h6 h7 hTwoLeCube n1 hTraceMin (commutator_mem5 n1 hY) (hCommAnticommutes Y)
    have c2 := trace_nonneg_of_minimizer h1 h6 h7 hTwoLeCube n1 hTraceMin (neg_mem (commutator_mem5 n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, hCommAnticommutes, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith

  exact ⟨τ₁, ⟨m1.1.1, m1.2⟩, n1.1, (sub_eq_zero.1 ((h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (commutator_mem5 n1 ht))
    fun Z hZ => by rw [trace_commutator_mul2, hTraceZero _ (commutator_mem5 n1 hZ) (hCommAnticommutes Z)])).symm⟩

end Siegel2.ThetaAndLieBounds.T
