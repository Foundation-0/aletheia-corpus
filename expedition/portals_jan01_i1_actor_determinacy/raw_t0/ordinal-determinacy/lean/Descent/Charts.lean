import Descent.Mixture

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

/-- Internally indexed graph measures with common first projection. -/
structure Charts (D K L N T : Z) : Prop where
  zf : ModelsZF D
  base : IsMeasure D K N
  source : L ∈ D
  list : Family D L (prod K K) T
  charts : ∀ a ∈ L, ∃ g : Z → Z, Fn D g ∧
    (∀ i ∈ K, g i ∈ prod K K ∧ left (g i) = i) ∧ ev T a = push D (prod K K) N g

theorem left_fn (m : ModelsZF D) : Fn D left := by unfold left; model

theorem first (e : z ∈ prod K K) : left z ∈ K := by
  obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp e
  rwa [left_pair]

namespace Charts
variable (h : Charts D K L N T)
include h

theorem square : prod K K ∈ D := h.zf.product (dom h.base) (dom h.base)

theorem left_event (t : a ∈ L) {p : Z → Prop} (hp : Pred D p) :
    (AE (ev T a) fun z => p (left z)) ↔ AE N p := by
  obtain ⟨g,b,y,e⟩ := h.charts _ t
  rw [e,push_event h.zf h.base h.square b (.of_all h.base (fun i r => (y i r).1))
    (p := fun z => p (left z)) (hp.use (left_fn h.zf))]
  exact AE.congr h.base fun i r => by rw [(y _ r).2]

theorem left_mixed (u : IsMeasure D L U) {p : Z → Prop} (hp : Pred D p) :
    (AE (mix D (prod K K) U T) fun z => p (left z)) ↔ AE N p := by
  rw [mix_ae h.zf u h.square h.list (p := fun z => p (left z)) (hp.use (left_fn h.zf))]
  exact (AE.congr u fun _ t => h.left_event t hp).trans (AE.const u)

end Charts

def project (D K Q : Z) := graphOn (prod K K) fun z => push D K (ev Q z) left

theorem projected (m : ModelsZF D) (k : K ∈ D) (q : Family D (prod K K) (prod K K) Q) :
    Family D (prod K K) K (project D K Q) := by
  have f := left_fn m
  have c := m.power _ k
  have b := q.1
  apply family_graph m (m.product k k) (by unfold push; model)
  exact fun _ t => push_measure m (q.atIndex t) k f (AE.of_all (q.atIndex t) fun _ a => first a)

theorem project_iff (t : z ∈ prod K K) (a : A ∈ powers D K) :
    A ∈ ev (project D K Q) z ↔ AE (ev Q z) fun y => left y ∈ A := by
  rw [project,ev_graph t,push_iff a]

end
end VerificationMaster.Descent
