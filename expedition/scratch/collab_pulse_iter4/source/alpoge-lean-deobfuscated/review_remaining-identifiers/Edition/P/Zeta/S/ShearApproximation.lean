/- Reading edition
Constructs residues approximating a conjugated lift of X and combines them with reductions
of sheared families to obtain near-residue approximations with explicitly summed error
terms.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.I.IndependentResidueSamples
public import P.Zeta.C.CommonNegativeLiftTranslation
public import P.Zeta.S.ShiftedResidueNondegeneracy
public import P.Zeta.S.ShearReductionAdditivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ShearApproximation3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_reduction_estimate (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (hDvdOrSmall : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (hPowLe23 : (P : ℕ) ^ n ≤ q')
    (X : SampleDomain → ResidueVector w.D q') (inputFamily : κ → SampleDomain → ResidueVector w.D q) (hU : Uniform2 (pair2 X fun o k => inputFamily k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.galoisIntegerLift 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o) ∧
      Uniform2 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (inputFamily i.1) (fun o' => -w.galoisIntegerLift 1 X o') o))) ∧
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.evalOrZero P n (i.2 • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (inputFamily i.1) (fun o' => -w.galoisIntegerLift 1 X o') o)))
        (fun k => w.galoisIntegerLift 1 (inputFamily k)) := by
  classical
  have hD := CommonLiftTranslation.nondegenerate_pair_neg_lift_translate w X inputFamily hU
  obtain ⟨hX, hAAux, hXRange⟩ := nondegenerate_pair_iff.1 hD
  obtain ⟨E', hEPrime, hind⟩ := CommonLiftTranslation.exists_residues_indep_of_indep w hP n hPowLe23 hX hXRange
  have hEPrimeDef := hEPrime
  unfold ZeroEstimates.Field.Quantitative2.Setup2.conjugatesNearResidues at hEPrimeDef
  have hIndependentTupleEstimate := CommonLiftTranslation.nondegenerate_residue_add_shift w hP hDvdOrSmall
    (fun k => w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o')) hAAux E' (by convert hEPrimeDef.1) hind
  refine ⟨E', hEPrime, hind, by convert hIndependentTupleEstimate, ?_⟩
  unfold ZeroEstimates.Field.Quantitative2.Setup2.conjugatesNearResidues
  refine ⟨by convert hIndependentTupleEstimate, fun k τ' => ?_⟩
  dsimp only
  have h1 := hEPrimeDef.2 () τ'
  have h2 := CommonLiftTranslation.prob_reduce_shear_ne_add_le w hP n X inputFamily hU k τ'
  refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E' ((), τ') o ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 X o))
    (C := fun o => w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (inputFamily k) o) ≠
      w.evalOrZero P n (τ' • lift2 (w.galoisConjugateBasis 1) (w.shiftByIntegralVector 1 (inputFamily k) (fun o' => -w.galoisIntegerLift 1 X o') o)) +
        w.evalOrZero P n (τ' • w.galoisIntegerLift 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end ZetaTheory.RealizationSystem.ShearApproximation3
