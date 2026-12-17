/- Reading edition
Decomposes X′ into a residual and a lifted U coordinate, then bounds the distance between
the two gathered terms after adding the same weighted residual partition.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.A.AffineLiftPartitionStability
public import P.Zeta.L.LowDigitResidueCoupling
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.ConstantChoice2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Construction3

variable {E : ZeroDensityData2 L}

theorem x_prime_eq_residual_add_lift_u (F : E.DescentStepData) (j : Fin F.S.r) (ω : SampleDomain) :
    F.X.X' j ω = residualDigit F j ω + Local2.ModularCascade.castMod (F.S.N j) (F.X.U ω j) := by
  unfold residualDigit
  exact (sub_add_cancel _ _).symm

theorem nondegenerate_x_prime_family (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  Uniform2.toPaired (F.X.nondegenerate_prefix_suffix F.S.r le_rfl)

theorem nondegenerate_residual_and_u_family (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.ModularCascade.castMod (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem modulus_add_le (F : E.DescentStepData) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.matrix_agree (j + k) (by omega)
    have hNAddNeZero : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at hNAddNeZero
        exact absurd rfl hNAddNeZero
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end Construction3

theorem dist_gather_with_residual_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (F : E.DescentStepData) (j : Fin F.S.r),
    dist (E.ℛ.evalOrZero (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • partitionValue E.w.W (residualDigit F j))
      (E.ℛ.evalOrZero (F.e j) F.S.sizeBound3 (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • partitionValue E.w.W (residualDigit F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := nat_add_lift_and_low_digits_error_le (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have hEAtCOne : E.withinBounds c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hundred_le
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)]
  have hEAPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hEDataAtJ : ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) :=
    ⟨hm1, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hAdmAtJ : IsAdmissibleExtension E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have hPairNondegenerate : Uniform2 fun ω => (residualDigit F j ω, F.X.U ω j) :=
    (nondegenerate_family_iff.1 (nondegenerate_residual_and_u_family F)).1 j
  have hFstNondegenerate : Uniform2 (residualDigit F j) := Uniform2.toPaired hPairNondegenerate
  have hXZ : Uniform2 (pair2 (fun ω => F.X.U ω j) (residualDigit F j)) :=
    Locality.nondegenerate_comp_equiv hPairNondegenerate (Equiv.prodComm _ _)
  have hX' : Uniform2 (F.X.X' j) := (nondegenerate_family_iff.1 (nondegenerate_x_prime_family F)).1 j
  have hH : H (residualDigit F j) ≤ E.sc.T ^ 2 := by
    rw [Uniform2.H hFstNondegenerate]
    have hcard : Real.log (Fintype.card (ResidueVector E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (ResidueVector E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [ResidueVector, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact hAdmAtJ.2.trans (le_self_pow₀ hOneLeT (by norm_num))
  have hELeSigmaDivA : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [DescentStepData.e, levelWeight5]
    split_ifs
    · have hind : (E.bandSet F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.bandSet F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.hAlphaLeSigma2 _).trans (F.hAnti2 (Nat.le_add_left _ _))) hEAPos.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one hEAPos, hA]
    exact F.sigma_le j
  have hMulUpsilonLeN : F.S.sizeBound3 * E.Υ ≤ F.S.N j := by
    have h1 := modulus_add_le F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.hUpsilonMulLeN
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E hEAtCOne 0 (F.S.N j) F.S.sizeBound3 (residualDigit F j) (fun ω => F.X.U ω j) hPairNondegenerate hMulUpsilonLeN).1
  have hc : E.addLiftedResidues (residualDigit F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [x_prime_eq_residual_add_lift_u F j ω]
    rfl
  rw [hc] at hw
  have hFailureEventEq : (fun o => E.w.galoisIntegerLift 1 (F.X.X' j) o ≠
        1 * E.w.galoisIntegerLift 1 (fun ω => F.X.U ω j) o + lift2 (E.w.galoisConjugateBasis 1) (residualDigit F j o)) =
      (fun o => E.w.galoisIntegerLift 1 (F.X.X' j) o ≠ E.w.galoisIntegerLift 1 (residualDigit F j) o + E.w.galoisIntegerLift 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : prob (fun o => E.w.galoisIntegerLift 1 (F.X.X' j) o ≠
      1 * E.w.galoisIntegerLift 1 (fun ω => F.X.U ω j) o + lift2 (E.w.galoisConjugateBasis 1) (residualDigit F j o)) ≤ E.sc.τ / 8 := by
    rw [hFailureEventEq]
    linarith [E.sc.tauPos]
  exact ZetaTheory.RealizationSystem.dist_gather_affine_le_three_mul_error E.ℛ hc1 hEDataAtJ F.hUpperAdmissible hAdmAtJ hXZ hX' hH hELeSigmaDivA hs 1 (Or.inl rfl)
    (lift2 (E.w.galoisConjugateBasis 1)) hpr

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.ConstantChoice2

end
