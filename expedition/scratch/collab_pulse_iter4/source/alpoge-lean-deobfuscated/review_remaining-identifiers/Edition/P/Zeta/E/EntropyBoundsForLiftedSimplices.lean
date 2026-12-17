/- Reading edition
Bounds local entropy by the logarithm of the alphabet size, estimates the size of
symmetric integer intervals and weighted simplices, and derives small entropy for lifted
coordinate alphabets.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SimplexEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem entropy_le_log_card_of_local {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_local_entropy hI]
  exact FiniteEntropy.entropy_le_log_card _

theorem card_symmetric_Icc_floor_le (radius9 : ℝ) :
    ((Finset.Icc (-⌊radius9⌋) ⌊radius9⌋).card : ℝ) ≤ 2 * max radius9 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊radius9⌋ with hF | hF
  · have e : (((⌊radius9⌋ + 1 - -⌊radius9⌋).toNat : ℕ) : ℤ) = 2 * ⌊radius9⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊radius9⌋ + 1 - -⌊radius9⌋).toNat : ℕ) : ℝ) = 2 * (⌊radius9⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le radius9
    have h2 := le_max_left radius9 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right radius9 0
    linarith

theorem log_two_max_add_one_le (radius9 Θ : ℝ) (hLogBound28 : Real.log radius9 ≤ Θ ^ 2) :
    Real.log (2 * max radius9 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt radius9 1 with h1 | h1
  · have h0 := le_max_right radius9 0
    have hpos : 0 < 2 * max radius9 0 + 1 := by linarith
    have hle : max radius9 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max radius9 0 = radius9 := max_eq_left (by linarith)
    rw [hm]
    have hPos : 0 < radius9 := by linarith
    have h3 : 2 * radius9 + 1 ≤ 3 * radius9 := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * radius9 + 1) ≤ Real.log (3 * radius9) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log radius9 := Real.log_mul (by norm_num) hPos.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem card_weighted_simplex_le_card_Icc_pow {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) (radius9 : ℝ) (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) :
    Fintype.card (weightedSimplex 𝓔 N) ≤ (Finset.Icc (-⌊radius9⌋) ⌊radius9⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, gridLiftInt 𝓔 N x α ∈ Finset.Icc (-⌊radius9⌋) ⌊radius9⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-gridLiftInt 𝓔 N x α : ℤ) : ℝ) ≤ radius9 := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : weightedSimplex 𝓔 N → (CoordIndex2 κ m → ↥(Finset.Icc (-⌊radius9⌋) ⌊radius9⌋)) := fun x α => ⟨gridLiftInt 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (weightedSimplex 𝓔 N) ≤ Fintype.card (CoordIndex2 κ m → ↥(Finset.Icc (-⌊radius9⌋) ⌊radius9⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊radius9⌋) ⌊radius9⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem partitionEntropy : ∃ c : ℕ, ∀ (C : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl logTwoSteps : ℕ), FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : SampleDomain → weightedSimplex 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : SampleDomain → ResidueBox (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hR hLogBound28 Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hT : Θ ^ 18000 ≤ sc.T := hS.baseLe2
  have hTNonneg : 0 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hThetaSqLeU : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) hThetaSqLeU
  have hTPowNineHundred : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]; norm_num
  have hTPowThousand : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    exact mul_le_mul hS.kappaLe (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z hDataZ => ?_, fun Z hDataZ => ?_⟩
  · refine (entropy_le_log_card_of_local hDataZ).trans ?_
    rw [hTPowNineHundred]
    have hB := card_symmetric_Icc_floor_le radius9
    have hc := card_weighted_simplex_le_card_Icc_pow 𝓔 hinj radius9 hR
    have hBound := log_two_max_add_one_le radius9 Θ hLogBound28
    have hLogCardLe : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (weightedSimplex 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * max radius9 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (weightedSimplex 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊radius9⌋) ⌊radius9⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊radius9⌋) ⌊radius9⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ Real.log ((2 * max radius9 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max radius9 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := hLogCardLe
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hThetaSqLeU 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (entropy_le_log_card_of_local hDataZ).trans ?_
    rw [hTPowNineHundred]
    have hcard : (Fintype.card (ResidueBox (κ := κ) Q) : ℝ) = ∏ α : CoordIndex2 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have hUPowNonneg : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (CoordIndex2 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [hTPowThousand] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have hThetaSubOneNonneg : 0 ≤ Θ - 1 := by linarith
    have hThetaNonneg : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg hUPowNonneg hThetaNonneg) hThetaSubOneNonneg]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right hThetaSqLeU hUPowNonneg
      _ = u ^ 10 := by ring

end ZetaTheory.Filter.SimplexEntropy
