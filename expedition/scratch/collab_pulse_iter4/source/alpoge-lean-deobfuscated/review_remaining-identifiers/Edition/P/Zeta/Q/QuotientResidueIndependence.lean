/- Reading edition
For X modulo Ω·v, constructs residues modulo Pⁿ approximating its conjugated lifts with
error |D|·Pⁿ/Ω, independent of the remainder part of the quotient decomposition.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.V.VanishingApproximantGramBounds
public import P.ZeroEstimates.I.IndependentConjugateResidueCoupling

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.QuotientResidueIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_residues_indep_of_quotient (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : SampleDomain → ResidueVector w.D (Ω * v)} (hX : Uniform2 X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.galoisIntegerLift 1 X) ∧
        Indep (fun o i => E i o) fun o => (remainderQuotientEquiv w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := nondegenerate_indep_remainder_quotient hX
  have hLocalSecond : Loc fun o => (remainderQuotientEquiv w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', hEPrime, hApproximation⟩ := ZeroEstimates.Field.Quantitative2.GoodPointAssembly.exists_conjugates_near_residues2 w hP n hm hU hLocalSecond hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.evalOrZero P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.galoisConjugateBasis 1 c)
  obtain ⟨shiftedFamily, hShearIndep⟩ := Indep.shearMatrix hEPrime.1 hApproximation fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((remainderQuotientEquiv w.D Ω v (X o)).2) i, ⟨shiftedFamily, fun α τ' => ?_⟩, hShearIndep⟩
  refine le_trans (prob_mono ?_) (hEPrime.2 α τ')
  intro o hNotMem heq
  apply hNotMem
  show E' (α, τ') o + g ((remainderQuotientEquiv w.D Ω v (X o)).2) (α, τ') = w.evalOrZero P n (τ' • lift2 (w.galoisConjugateBasis 1) (X o))
  rw [heq, integer_lift_eq_remainder_add_sum (w.galoisConjugateBasis 1) (X o), smul_add, map_add]

end ZetaTheory.RealizationSystem.QuotientResidueIndependence
