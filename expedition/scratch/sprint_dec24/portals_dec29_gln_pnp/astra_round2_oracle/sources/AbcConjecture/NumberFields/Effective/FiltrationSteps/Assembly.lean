module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals

@[expose] public section

noncomputable section

namespace AbcNumberFields.E.Steps

def StepsLaws : Prop :=
  E1 ∧ E2 ∧ I1 ∧ W1 ∧ MarkovOverPrimes ∧ MarkovFinitePrimeSum ∧ M2 ∧ R1 ∧ R2 ∧ NormalTailLipschitz ∧ NormalLawStepLength ∧ NearNormalSteps ∧ NearNormalStepsModPrime

theorem nr_of : NearNormalStepsModPrimeOf := fun h A P y w v e r b hv hr hl hd => h _ (A.reduceFiltration P y) w v e r b hv hr hl hd

theorem stepsLaws (e1 : E1) (e2 : E2) (i1 : I1) (w1 : W1_of) (mk : MarkovOverPrimes) (mkf : MarkovFinitePrimeSum) (m2 : M2_of) (r1 : R1)
    (r2 : R2_of) (nt : NormalTailLipschitz) (nv : NormalLawStepLength) (ns : NearNormalStepsOf) : StepsLaws :=
  have w := w1 i1
  have n := ns nt nv
  ⟨e1, e2, i1, w, mk, mkf, m2 mk i1 w, r1, r2 r1, nt, nv, n, nr_of n⟩

end AbcNumberFields.E.Steps
