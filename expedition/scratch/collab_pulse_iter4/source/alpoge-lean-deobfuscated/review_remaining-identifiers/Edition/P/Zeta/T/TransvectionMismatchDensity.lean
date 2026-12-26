/- Reading edition
Bounds the density of points where a transvected lift disagrees with the naive linear
combination by a quarter of the scale parameter, given height and modulus-ratio
assumptions.
-/

module

public import P.Zeta.T.TransvectionCertificateSetup
public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.S.ShiftedIntegerLiftMismatch

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalCoverBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14
open ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14.PairMerging ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

theorem transvection_mismatch_density_le {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)} (hX : E.jointlyNondegenerate X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    prob (fun o => E.w.galoisIntegerLift 1 (E.w.shiftByIntegralVector 1 (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o) o ≠
      E.w.galoisIntegerLift 1 (X x) o + u * E.w.galoisIntegerLift 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith
  have hWidthPowTenLeT : E.w.supportedSet ^ 10 ≤ E.sc.T := E.width_params_exist.2.2.2
  have hWidthSqLeT : E.w.supportedSet ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.supportedSet| 1 with h | h
    · have : E.w.supportedSet ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.supportedSet ^ 2 = |E.w.supportedSet| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.supportedSet| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.supportedSet ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := hWidthPowTenLeT
  set r : ℝ := E.w.supportedSet ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, maxCoordAbs (E.w.galoisConjugateBasis 1) (u * E.w.galoisIntegerLift 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold maxCoordAbs
    refine Finset.sup_le fun i _ => ?_
    have h := ShiftedModelComparison.CoordinateBounds3.abs_repr_mul_integerLift_le2 E.w u hu (X y o) i
    have h' : (((E.w.galoisConjugateBasis 1).repr (u * E.w.galoisIntegerLift 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : Uniform2 (pair2 (X x) fun o => ((fun γ : OtherIndices2 x y => X γ.1 o), X y o)) := nondegenerate_split_family hX hxy
  have hi : AuxiliaryTheory.PrimeCoordinates.Indep (X x) fun o => u * E.w.galoisIntegerLift 1 (X y) o := by
    refine FiniteProbability.indep_of_determined_right h.linear_independent_of_cover fun o o' hPairEq => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd hPairEq
    simp only [Setup2.galoisIntegerLift, h1]
  have hBasisBound := prob_integerLift_shift_ne_le (E.w.galoisConjugateBasis 1) h.toPaired hi hB
  refine le_trans (le_of_eq ?_) (hBasisBound.trans ?_)
  · rfl
  have hOneLeQY : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hQYNonneg : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.supportedSet ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) hOneLeT
      _ = E.sc.T ^ 65 * q y := by ring
  have hOneLeTPowQY : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT) hOneLeQY
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have hTauQuarterNonneg : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.tauPos]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq hTauQuarterNonneg

end ZetaTheory.LocalCoverBounds2

end
