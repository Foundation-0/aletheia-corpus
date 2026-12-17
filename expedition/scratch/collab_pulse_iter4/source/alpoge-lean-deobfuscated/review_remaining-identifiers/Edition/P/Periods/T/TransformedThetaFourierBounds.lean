/- Reading edition
Shows transformed theta jets and stage coordinates have Fourier expansions with
polynomially bounded coefficients, using that pairings of torsion characteristics give
roots of unity.
-/

import P.Periods.T.ThetaStageSlotEstimates
import P.AdditionalResults.B.BoundedFourierExpansionArithmetic

namespace PeriodLatticeRealization

open Transcendence.K Matrix

open HeightConstants

variable {g N M : ℕ} {a : V (Fin g)} {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M} {γ : ThetaCharTransformation (Fin g)}

private theorem hasBoundedFourierExpansion_transformedJets (hP : ThetaJetTranslationLaws) (hE : JetFourierExpansionBound) (hM : M ≠ 0) (h₂ : Even M)
    (ha : CongruentModLattice M a 0) (j : Option (Fin g)) : HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.transformedJets (periodMatrixOfCoords M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.transformedJets_eq_rootOfUnity_mul hP hM h₂ ha
  refine ((hE g M b j).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem isOfFinOrder_exp_sym_of_reduces (hM : M ≠ 0) {a' : V (Fin g)} (ha : CongruentModLattice M a 0) (ha' : CongruentModLattice M a' 0) :
    IsOfFinOrder (ex (sym a' a)) := by
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 ha
  obtain ⟨l', rfl⟩ := reduces_to_zero_iff.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [sym, scaledShiftPoint, localShiftPoint, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem hasBoundedFourierExpansion_stageSlot (hP : ThetaJetTranslationLaws) (hE : JetFourierExpansionBound) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : CongruentModLattice M a 0) (i : ThetaCoordinateIndex g N M) : HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (coordinateFactorialTerm g)
      fun ξ => thetaExpressionValue2 N M a χ (γ.transformedJets (periodMatrixOfCoords M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : LayeredIndex (Fin g) n), n ∣ M → CongruentModLattice M (point2 b) 0 := fun b hn => by
    simpa using (add_torsion_point_reduces_to 0 b).of_dvd3 hM hn
  have h₀ : ∀ b : LayeredIndex (Fin g) M, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (2 * g + 2) fun ξ => γ.transformedJets (periodMatrixOfCoords M ξ) (point2 b) none :=
    fun b => by simpa using hasBoundedFourierExpansion_transformedJets hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((HasBoundedFourierExpansion.abelianProd fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, ← hn',
      coordinateFactorialTerm, coordinateHeightExponent, fourPowerFactor, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j => ex (sym (point2 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.transformedJets (periodMatrixOfCoords M ξ) (a + point2 (I i)) j)) fun i j =>
        (hasBoundedFourierExpansion_transformedJets hP hE hM h₂ (((add_torsion_point_reduces_to a (I i)).of_dvd3 hM hN).trans ha) j).root_of_unity_mul
          (isOfFinOrder_exp_sym_of_reduces hM ha (hp _ hN))
    refine (((hd.pow (fourPowerFactor g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [thetaExpressionValue2, mul_left_comm (ex _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets (periodMatrixOfCoords M ξ) (a + point2 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', coordinateFactorialTerm, coordinateHeightExponent, ← he]
      generalize fourPowerFactor g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e), Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end PeriodLatticeRealization
