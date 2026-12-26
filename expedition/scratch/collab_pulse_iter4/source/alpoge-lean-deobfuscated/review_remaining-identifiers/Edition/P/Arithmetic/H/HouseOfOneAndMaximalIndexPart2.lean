/- Reading edition
Shows the house of 1 is at most 1 so its log house vanishes, selects an index maximizing a
positive valuation, and assembles these into an auxiliary direction selection result.
-/

import P.Arithmetic.S.ScaledLevelEstimateComponentsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
open MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.MatchedTangentDirections (exists_log_deriv_direction_eq_sum_mul2 sum_elim_mul_eq_add)
open Fintype (card)

namespace DirectionSelection

theorem house_one_le_one2 {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem log_house_one7 {F : Type} [Field F] [NumberField F] : ArithmeticCore.HeightElimination.logHouse (1 : 𝓞 F) = 0 := by
  rw [ArithmeticCore.HeightElimination.logHouse, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left house_one_le_one2, Real.log_one]

theorem exists_max_valuation_index {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (hWitness : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun hZeroTerm => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (hWitness 0).1 h rfl
  rw [hZeroTerm] at hle
  exact hzero' (lt_of_lt_of_le ((hWitness _).2 h₀) hle)

end DirectionSelection

open DirectionSelection in
theorem direction_selection : DirectionSelection := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A hV ρ hρ 𝒮 c t ϑ _ hTSpec hA z' Λ hΛ hSolve hdir
  choose L hL using fun l => exists_log_deriv_direction_eq_sum_mul2 𝒮 c t ϑ l
  have hx := hV.ne_zero
  have hAFactor : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul_eq_add] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_mul_eq_add, hAFactor, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMinorEq : ∀ I, 𝒮.logDerivMinor c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [ScaledEmbedding.logDerivMinor]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.logDerivMinor c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have hIdentityMinor : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, hV.A_inl]
    rw [hMinorEq, hIdentityMinor, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have hMinorNe : ∀ I, 𝒮.logDerivMinor c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hZeroTerm =>
    hI (by rw [hMinorEq, hZeroTerm, mul_zero])
  have hKernel : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I hZeroTerm j
    have h := hZeroTerm j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.logDeriv4 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun hb => ?_, 1, one_ne_zero, by rw [log_house_one7]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hTSpec] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [ArithmeticCore.V.evaluationHom2, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hySpec⟩ := hSolve fun i => hb i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hySpec i
    rw [hL, sum_elim_mul_eq_add, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_mul_eq_add, hAFactor, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, hMaxBound11⟩ := exists_max_valuation_index w (fun _ => FinitePlace.pos_iff) (𝒮.logDerivMinor c t ϑ) _ hI₀
    refine ⟨I, hMinorNe I hI, fun b y hZeroTerm l => ?_⟩
    have key := (((hdir b).2 I y hI (hKernel b y I hZeroTerm) l).1 w hMaxBound11)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, hMaxBound11⟩ := exists_max_valuation_index w (fun _ => InfinitePlace.pos_iff) (𝒮.logDerivMinor c t ϑ) _ hI₀
    refine ⟨I, hMinorNe I hI, fun b y hZeroTerm l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (hKernel b y I hZeroTerm) l).2 w hMaxBound11

end ArithmeticCore.ExtendedVars.PointBounds2.ScaledPointBound
