module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.ReductionMarkov

@[expose] public section

noncomputable section

namespace AbcNumberFields.E.Steps

def OneIndexStepLaws : Prop :=
  E1 ∧ E2 ∧ I1 ∧ W1 ∧ MarkovOverPrimes ∧ MarkovFinitePrimeSum ∧ M2 ∧ R1 ∧ R2 ∧ WordReductionOffFewPrimes ∧ NormalTailLipschitz ∧ NormalLawStepLength ∧ NearNormalSteps ∧ NearNormalStepsModPrime

def IntervalCutStepLaws : Prop := E3 ∧ E3' ∧ E4 ∧ WeightedCauchySchwarz ∧ StepLengthBound ∧ StepCongruenceComparison ∧ IntervalCutFinite ∧ IntervalCutDegreeAdd ∧ ExistsBestStep

theorem nr_of' : NearNormalStepsModPrimeOf := fun h A P y w v e r b hv hr hl hd => h _ (A.reduceFiltration P y) w v e r b hv hr hl hd

theorem oneIndexStepLaws_of_parts (e1 : E1) (e2 : E2) (i1 : I1) (w1 : W1_of) (mk : MarkovOverPrimes) (mkf : MarkovFinitePrimeSum) (m2 : M2_of) (r1 : R1)
    (r2 : R2_of) (nt : NormalTailLipschitz) (nv : NormalLawStepLength) (ns : NearNormalStepsOf) : OneIndexStepLaws :=
  have w := w1 i1
  have n := ns nt nv
  have m := m2 mk i1 w
  have r := r2 r1
  ⟨e1, e2, i1, w, mk, mkf, m, r1, r, reduction_markov_of r m, nt, nv, n, nr_of' n⟩

theorem intervalCutStepLaws_of_parts (e3 : E3) (e3' : E3') (e4 : E4) (cs : WeightedCauchySchwarz) (cg : StepLengthBound) (cc : CC_of) (wf : IntervalCutFinite) (wd : IntervalCutDegreeAdd) (wb : ExistsBestStep) : IntervalCutStepLaws :=
  ⟨e3, e3', e4, cs, cg, cc cs cg, wf, wd, wb⟩

end AbcNumberFields.E.Steps
