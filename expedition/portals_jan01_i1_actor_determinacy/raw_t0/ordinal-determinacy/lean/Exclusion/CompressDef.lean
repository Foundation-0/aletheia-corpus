import Exclusion.Def

namespace VerificationMaster.Exclusion
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Literature

noncomputable section

def Bounded (K H : Z) := ∃ i ∈ K, i ∈ H

def Regressive (K f : Z) := ∀ i ∈ K, ev f i ∈ i ∨ ev f i = ∅

def Compression (D K C : Z) :=
  C ∈ D ∧ ∀ H, IsMeasure D K H → Bounded K H →
    (∀ f ∈ Literature.Propagation.names D K, Regressive K f → ev (ev C H) f ∈ K) ∧
    ∀ f ∈ Literature.Propagation.names D K, Regressive K f →
      ∀ g ∈ Literature.Propagation.names D K, Regressive K g →
        (ev (ev C H) f = ev (ev C H) g ↔ AE H fun i => ev f i = ev g i)

end
end VerificationMaster.Exclusion
