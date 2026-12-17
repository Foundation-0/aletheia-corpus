/- Reading edition
Shows that theta-type series and fourth powers of determinants of their matrices, after
exponential normalizing factors, admit Fourier expansions with polynomially bounded
integer coefficients on the Siegel domain.
-/

import P.Periods.T.ThetaSeriesDirectionalDerivatives
import P.Periods.E.ExtendedPeriodCoordinatesAndShiftBounds
import P.Periods.W.WeightedThetaFourierExpansions
import P.AdditionalResults.B.BoundedFourierExpansionArithmetic

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

variable {g M : ℕ}

private noncomputable def shiftedThetaExponent (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (slotWeight3 v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbs_le_theta_exponent_degree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (shiftedThetaExponent k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem shifted_theta_term_eq (e : Bool) (b : LayeredIndex (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * characteristicShift (point2 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
      (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ if e then (thetaPointOfCoords M ξ).2 else 0)) * term (thetaPointOfCoords M ξ).1 (point2 b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2) *
        fourierMonomial (shiftedThetaExponent (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, shiftedThetaExponent k v s * ξ s =
      characteristicShift (point2 b) l ⬝ᵥ periodMatrixOfCoords M (ξ ∘ .inl) *ᵥ characteristicShift (point2 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, quadratic_form_eq_exponent_sum h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : characteristicShift (point2 b) l ⬝ᵥ (thetaPointOfCoords M ξ).1 *ᵥ characteristicShift (point2 b) l =
      characteristicShift (point2 b) l ⬝ᵥ periodMatrixOfCoords M (ξ ∘ .inl) *ᵥ characteristicShift (point2 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [thetaPointOfCoords, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, fourierMonomial, fourierMonomial, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (characteristicShift (point2 b) l ⬝ᵥ (thetaPointOfCoords M ξ).2) + ∑ s, thetaCoordinateShiftExponent g M s * ξ s := by
      simp only [Fintype.sum_sum_type, thetaCoordinateShiftExponent, thetaPointOfCoords, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem hasBoundedFourierExpansion_weighted_series (e : Bool) (b : LayeredIndex (Fin g) M) (t : ThetaColumnIndex g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * thetaJetWeight e x t = p v) :
    HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (A + 2 * g) fun ξ =>
      (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (c * weightedThetaSeries4 e (thetaPointOfCoords M ξ).1 (if e then (thetaPointOfCoords M ξ).2 else 0) (point2 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hScaledCoordEq : ∀ l i, (M : ℂ) * characteristicShift (point2 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [characteristicShift, point2, v]
    push_cast
    field_simp
  have hTermEq : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2) *
      fourierMonomial (shiftedThetaExponent (if e then M else 0) (v l)) ξ =
      (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * (c * (thetaJetWeight e (characteristicShift (point2 b) l) t *
        (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ if e then (thetaPointOfCoords M ξ).2 else 0)) *
          term (thetaPointOfCoords M ξ).1 (point2 b) l))) := fun ξ l => by
    rw [mul_assoc, ← shifted_theta_term_eq e b (hScaledCoordEq l), ← hw _ _ (hScaledCoordEq l)]
    ring
  simp only [weightedThetaSeries4, ← tsum_mul_left, ← hTermEq]
  refine bounded_expansion_of_finite_fibres (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((IsSumOfRootsOfUnity.int_cast2 (p (v l))).mul (.of_finite_order (isOfFinOrder_exp_characteristic_pairing b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbs_le_theta_exponent_degree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := exists_finset_card_le_of_bounded b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbs_le_theta_exponent_degree _ (v l) i⟩
  · simp only [hTermEq]
    exact ((summable_norm_weighted_theta_terms hξ.2 e _ (point2 b) t).of_norm.mul_left _).mul_left _

private theorem ThetaTransformation2.hasBoundedFourierExpansion_poly_weight (hM : M ≠ 0) (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M)
    (t : ThetaColumnIndex g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * thetaJetWeight r.isRight x t = p v) :
    HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * (c * s.transformedJetRow (thetaPointOfCoords M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.hPhasePow r⟩
  have h2 (b : LayeredIndex (Fin g) M) : IsOfFinOrder (thetaCharacteristicPhase b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, theta_phase_pow_eq_one2 b⟩
  cases r with
  | inl b =>
    refine (((hasBoundedFourierExpansion_weighted_series false (s.left b) t hp hw).root_of_unity_mul (h2 (s.left b))).root_of_unity_mul h1).congr
      fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inl, left_jet_eq_weighted_theta_sum hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((hasBoundedFourierExpansion_weighted_series true (s.right b) t hp hw).root_of_unity_mul (h2 (s.right b))).root_of_unity_mul h1).congr
      fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inr, right_jet_eq_weighted_theta_sum hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem ThetaTransformation2.hasBoundedFourierExpansion_inl_entry (hM : M ≠ 0) (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M) (e : Bool) :
    HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * s.transformedJetRow (thetaPointOfCoords M ξ) r (.inl (.inl e)) := by
  have key := s.hasBoundedFourierExpansion_poly_weight hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [thetaJetWeight]
  simpa only [one_mul, zero_add] using key

private theorem ThetaTransformation2.hasBoundedFourierExpansion_sq_scaled (hM : M ≠ 0) (s : ThetaTransformation2 g M) (r : ThetaRowIndex g M)
    (t : ThetaColumnIndex g) : HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.hasBoundedFourierExpansion_poly_weight hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [thetaJetWeight]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.hasBoundedFourierExpansion_poly_weight hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [thetaJetWeight]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.hasBoundedFourierExpansion_poly_weight hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [thetaJetWeight, Int.cast_mul, ← h]
      ring

theorem ThetaTransformation2.hasBoundedFourierExpansion_det_pow_four (hM : M ≠ 0) (s : ThetaTransformation2 g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → ThetaRowIndex g M) (u : ι → ThetaColumnIndex g) :
    HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      fourierMonomial (thetaCoordinateShiftExponent g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)).det ^ 4) := by
  have hDet := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j => (if (f i).isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ
    else 1) * (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j))) fun i j => s.hasBoundedFourierExpansion_sq_scaled hM (f i) (u j)
  refine (hDet.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end PeriodLatticeRealization
