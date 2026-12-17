/- Reading edition
Bounds by |D|·q′/q the probability that reducing the Galois-conjugated lift of a shear of
X by −Y fails to equal the sum of the separate reductions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.C.CommonNegativeLiftTranslation
public import P.ZeroEstimates.T.TransvectionRenamingAndLiftBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.CommonLiftTranslation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prob_reduce_shear_ne_add_le (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : SampleDomain → ResidueVector w.D q') (X : κ → SampleDomain → ResidueVector w.D q)
    (hU : Uniform2 (pair2 Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    prob (fun o => w.evalOrZero P n (τ • w.galoisIntegerLift 1 (X k) o) ≠
      w.evalOrZero P n (τ • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (X k) (fun o' => -w.galoisIntegerLift 1 Y o') o)) + w.evalOrZero P n (τ • w.galoisIntegerLift 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : SampleDomain → ResidueVector w.D q := w.shiftByIntegralVector 1 (X k) (fun o' => -w.galoisIntegerLift 1 Y o') with hA
  obtain ⟨hY, hFamilyNondeg, hIndep⟩ := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_pair_neg_lift_translate w Y X hU)
  have hANondeg : Uniform2 A :=
    ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := fun k o => w.shiftByIntegralVector 1 (X k) (fun o' => -w.galoisIntegerLift 1 Y o') o)).1 hFamilyNondeg).1 k
  have hIndepAY : Indep A Y :=
    (hIndep.mono (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self Y) (fun o o' h => congrFun h k)).symm
  have hPairAYNondeg : Uniform2 (pair2 A Y) := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hANondeg, hY, hIndepAY⟩
  have hw := ZeroEstimates.Field.Quantitative2.LowerBound.ModelAction.prob_lift_transvection_ne_add_le w hPairAYNondeg 1
  have hTransvectionEq : w.shiftByIntegralVector 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 Y o) = X k := by
    funext o j
    show (X k o + coordReduce (w.galoisConjugateBasis 1) q (-lift2 (w.galoisConjugateBasis 1) (Y o))) j +
      coordReduce (w.galoisConjugateBasis 1) q (((1 : ℤ) : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (Y o)) j = X k o j
    simp only [coordReduce, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc prob _ ≤ prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 Y o)) o ≠
        w.galoisIntegerLift 1 A o + ((1 : ℤ) : 𝓞 L) * w.galoisIntegerLift 1 Y o) := by
        refine AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun o hNot heq => hNot ?_
        rw [hTransvectionEq] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end ZetaTheory.RealizationSystem.CommonLiftTranslation
