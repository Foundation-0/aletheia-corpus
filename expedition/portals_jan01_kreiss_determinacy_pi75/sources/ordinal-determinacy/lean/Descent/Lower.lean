import Descent.Charts

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

namespace Charts
variable (h : Charts D K L N T)
include h

/-- Marginal of a row family after reading a given graph. -/
theorem lower (q : Family D (prod K K) K Q) (t : a ∈ L)
    (s : AE (ev T a) fun z => left z ∈ ev Q z) : Ketonen D K (mix D K (ev T a) Q) N := by
  have m := h.zf
  have k := dom h.base
  have p := q.1
  have r := left_fn m
  obtain ⟨g,b,d,e⟩ := h.charts a t
  let F := graphOn K fun i => ev Q (g i)
  have l : Family D K K F :=
    family_graph m k (by model) (fun _ i => q.atIndex (d _ i).1)
  have z := AE.of_all h.base fun _ i => (d _ i).1
  rw [e,push_event m h.base h.square b z (by model)] at s
  refine ⟨F,l.1,l.2,?_⟩
  intro A ha
  have v := (mem_powers.mp ha).1
  have w := test_internal m k (measures_internal m k) l.1 v
  have j : test K (measures D K) F A ∈ powers D K := mem_powers.mpr ⟨w,sep_subset⟩
  rw [mix_iff ha,e,push_event m h.base h.square b z (by model)]
  refine Iff.trans (AE.by_agreement h.base (q := fun i => i ∈ test K (measures D K) F A) ?_)
    ⟨fun a => a.to_mem h.base j,AE.of_mem⟩
  refine s.mono h.base ?_
  intro i hi c
  rw [(d _ hi).2] at c
  have y : pair i (ev Q (g i)) ∈ F := pair_graphOn.mpr ⟨hi,rfl⟩
  rw [test_iff l.2 y]
  have u := q.atIndex (d _ hi).1
  exact ⟨fun a => u.inter _ a _ c,fun a => (AE.mono (AE.of_mem a) u (q := fun x => x ∈ A)
    fun _ _ w => (mem_inter.mp w).1).to_mem u ha⟩

end Charts

end
end VerificationMaster.Descent
