/- Reading edition
Shows that triangular derivative matrices are closed under multiplication and derives
transformation formulas for theta derivative vectors under translations and compatible
changes of periods.
-/

import P.Periods.T.ThetaSeriesDirectionalDerivatives

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

theorem HasBlockDeterminantShape.one2 : HasBlockDeterminantShape 1 (1 : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem HasBlockDeterminantShape.mul {c d : ℂ} {A B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ} (hA : HasBlockDeterminantShape c A)
    (hB : HasBlockDeterminantShape d B) : HasBlockDeterminantShape (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, hDataZ⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, hDataZ, hZ']

private theorem theta_jet_vec_mul_eq_tsum (h : CellAssignment Ω) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g))
    (B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ) (t : ThetaColumnIndex g) : (weightedThetaSeries4 e Ω z b ᵥ* B) t =
      ∑' l, (thetaJetWeight e (characteristicShift b l) ᵥ* B) t * (ex (2 * (characteristicShift b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [weightedThetaSeries4, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ => (summable_norm_weighted_theta_terms h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, thetaJetWeight e (characteristicShift b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem exists_triangular_translation_matrix (h : CellAssignment Ω) (z : Fin g → ℂ) (a : V (Fin g)) : ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    HasBlockDeterminantShape 1 B ∧ ∀ b, weightedThetaSeries4 false Ω 0 b = weightedThetaSeries4 false Ω 0 b ᵥ* B ∧
      weightedThetaSeries4 true Ω (z + remaining_condition Ω a) b = (d * ex (sym b a)) • weightedThetaSeries4 true Ω z (a + b) ᵥ* B := by
  let α := hcLe2 a.1
  let B : Matrix (ThetaColumnIndex g) (ThetaColumnIndex g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, thetaJetWeight false x ᵥ* B = thetaJetWeight false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, thetaJetWeight, one_apply]
  have h₂ : ∀ x, thetaJetWeight true (α + x) ᵥ* B = thetaJetWeight true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, thetaJetWeight]
    · simp [B, vecMul, dotProduct, thetaJetWeight, one_apply]
    · simp [B, vecMul, dotProduct, thetaJetWeight, one_apply, mul_sub]
      ring
  refine ⟨ex (-(α ⬝ᵥ remaining_condition Ω a) - 2 * (α ⬝ᵥ z)), B, ex_ne_zero2 _, ⟨_, _, _, _, rfl, by simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [theta_jet_vec_mul_eq_tsum h, h₁, weightedThetaSeries4]
  · rw [Pi.smul_apply, theta_jet_vec_mul_eq_tsum h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : characteristicShift (a + b) l = α + characteristicShift b l := funext fun i => by simp [characteristicShift, hcLe2, α]; ring
    have e₂ : ex (2 * (characteristicShift b l ⬝ᵥ (z + remaining_condition Ω a))) = ex (-(α ⬝ᵥ remaining_condition Ω a) - 2 * (α ⬝ᵥ z)) *
        ex (2 * ((α + characteristicShift b l) ⬝ᵥ z)) * (ex (α ⬝ᵥ remaining_condition Ω a) * ex (2 * (characteristicShift b l ⬝ᵥ remaining_condition Ω a))) := by
      simp only [← ex_add2, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(thetaJetWeight true (characteristicShift b l) t * ex (-(α ⬝ᵥ remaining_condition Ω a) - 2 * (α ⬝ᵥ z)) *
      ex (2 * ((α + characteristicShift b l) ⬝ᵥ z)))) * theta_term_translate h.1 b a l

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_triangular_theta_jet_matrix {W : Matrix (Fin g) (Fin g) ℂ} {T : ShiftCompatibleCorrespondence (Fin g)} {κ : ℂ}
    (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) : ∃ B, HasBlockDeterminantShape κ B ∧ ∀ e c, weightedThetaSeries4 e Ω 0 c =
      (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c))) • weightedThetaSeries4 e W 0 (T.map c + scaledShiftPoint 2 T.cellsFromWires) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, hDataZ, hq⟩ := exists_quadratic_monomial_transform A
  choose δ hδ using h.exists_second_derivative_transformation hPos22 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [hDataZ, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, CellAssignment U → ∀ b, ∑' l, term U b l = thetaChar U b := fun hU b => by
    simp [← jets_none_eq_theta hU.1, jet_eq_truncatedFamily_split]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, weightedThetaSeries4, thetaJetWeight, ex_zero2, null hPos22, null hW, h.2.2 c, translateWitt, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, weightedThetaSeries4, thetaJetWeight]
    · simpa [vecMul, dotProduct, weightedThetaSeries4, thetaJetWeight, ex_zero2, jet_eq_truncatedFamily_split] using h.first_theta_jet_transform hPos22 hW hper c j
  · have s₁ := (summable_monomial_mul_term hW.2 (T.map c + scaledShiftPoint 2 T.cellsFromWires) []).of_norm.mul_left (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : SymmetricIndex g) _ =>
      (summable_monomial_mul_term hW.2 (T.map c + scaledShiftPoint 2 T.cellsFromWires) [q.1.1, q.1.2]).of_norm.mul_left (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [theta_jet_vec_mul_eq_tsum hW]
    simp only [weightedThetaSeries4, thetaJetWeight, dotProduct_zero, mul_zero, ex_zero2, one_mul, e₁, ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, thetaJetWeight]

end PeriodLatticeRealization
