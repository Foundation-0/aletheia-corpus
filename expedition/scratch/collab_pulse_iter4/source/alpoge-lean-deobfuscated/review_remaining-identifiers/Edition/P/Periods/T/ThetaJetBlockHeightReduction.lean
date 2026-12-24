/- Reading edition
Reduces theta height comparison to estimates between two blocks of scaled jet coordinates
and establishes computability of the combined coordinate bound.
-/

import P.Periods.T.ThetaJetTranslationAndNonvanishing
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace PeriodLatticeRealization

open Transcendence.K Matrix

open NumberField Height Module HeightConstants

variable {g N M : ℕ}

theorem tangentHeightComparison_of_bound (hP : ThetaJetTranslationLaws) (hC : ThetaNonvanishingModuloHalfLattice) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      CellAssignment Ω → IsCharacteristicCover2 χ → α ≠ 0 → thetaExpressionValue2 N M (scaledShiftPoint M l) χ (jets Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      thetaExpressionValue2 N M (scaledShiftPoint M l) χ (jets Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    TangentHeightComparison g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, hKappaNeZero, hy⟩ := z.hMatchesClass
  obtain ⟨χ, m, n⟩ := exists_nonvanishing_quarter_cover hP hC hM h₄ z.siegelProof
  have hYPointwise (b) : thetaChar z.Ω (point2 b) = κ * z.i (z.y b) := congrFun hy b
  have hNoneCoordEq (b) : jets z.Ω (point2 b) none = κ * z.i (z.y b) := (hP g _ z.siegelProof _).1.trans (hYPointwise b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [hYPointwise, o, map_zero, mul_zero])
  have hFourPowerNeZero : fourPowerFactor g ≠ 0 := by
    unfold fourPowerFactor
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * fourPowerFactor g + 1)) (fun x => (w ^ fourPowerFactor g) x.1 * z.y x.2)
    ((∏ c, thetaChar z.Ω (point2 (χ c))) ^ 4 * κ ^ ((g + 2) * fourPowerFactor g + 1)) ((M ^ g * μ) ^ fourPowerFactor g * κ) z.siegelProof m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ hKappaNeZero))
    (funext fun b => by simp [thetaExpressionValue2, hNoneCoordEq, hYPointwise, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent2 N z.Ω (scaledShiftPoint M l) I) ^ fourPowerFactor g * jets z.Ω (point2 b) none = _
      simp only [hw, hNoneCoordEq, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have hYHeightNonneg := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ fourPowerFactor g) x.1 * z.y x.2) ≤ fourPowerFactor g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ fourPowerFactor g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using hYHeightNonneg
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ fourPowerFactor g := Nat.one_le_cast.2 hFourPowerNeZero.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_combinedCoordinateBound {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => combinedCoordinateBound (g x) (M x) (R x) := by
  unfold combinedCoordinateBound symplecticClassCountBound coordinateFactorialTerm thetaValueBound coordinateHeightExponent fourPowerFactor
  fun_prop

end PeriodLatticeRealization
