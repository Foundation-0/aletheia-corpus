import Descent.Read

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

/-- All representatives are allowed. The first relation is internal. -/
structure Points (D K L M B : Z) : Prop where
  book : B ∈ D
  source : L ∈ D
  total : ∀ a ∈ L, ∃ f ∈ reg D K, pair f a ∈ B
  equal : ∀ a ∈ L, ∀ f ∈ reg D K, pair f a ∈ B → ∀ g ∈ reg D K, pair g a ∈ B →
    AE M fun i => ev f i = ev g i

def chart (D K N H C B a : Z) :=
  (powers D (prod K K)).sep fun X =>
    ∃ f ∈ reg D K, pair f a ∈ B ∧ AE N fun i => liftPoint C H f i ∈ X
def setOfCharts (D K L N H C B : Z) := graphOn L (chart D K N H C B)

namespace Atlas
variable (h : Atlas D K M N H C) (p : Points D K L M B)
include h

theorem lift_eq (f : F ∈ reg D K) (g : G ∈ reg D K)
    (e : AE M fun i => ev F i = ev G i) :
    AE N fun i => liftPoint C H F i = liftPoint C H G i := by
  have m := h.zf
  have b := (reg_typed f).1
  have c := (reg_typed g).1
  rw [h.law _ (by model)] at e
  refine (h.earlier.and h.last e).mono h.last ?_
  rintro i l ⟨t,w⟩
  obtain ⟨u,v⟩ := mem_sep.mp f
  obtain ⟨x,y⟩ := mem_sep.mp g
  have j : key C H i F = key C H i G :=
    ((h.compress.2 _ (h.fibres.atIndex l) ⟨_,l,t⟩).2 _ u v _ x y).mpr w
  unfold liftPoint label
  rw [ite_eq_left t,ite_eq_left t,j]

include p

theorem chart_fn : Fn D (chart D K N H C B) := by
  have m := h.zf
  have b := p.book
  have n := h.last.internal
  have c := h.compress.1
  have a := h.fibres.1
  have w := reg_old m (dom h.last)
  have y := m.power _ (m.product (dom h.last) (dom h.last))
  have e := m.empty
  unfold chart liftPoint label key
  model

theorem identifies (t : a ∈ L) (f : F ∈ reg D K) (e : pair F a ∈ B) :
    ev (setOfCharts D K L N H C B) a = push D (prod K K) N (liftPoint C H F) := by
  rw [setOfCharts,ev_graph t]
  ext X
  rw [chart,push,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  refine ⟨?_,fun y => ⟨_,f,e,y⟩⟩
  rintro ⟨G,g,b,r⟩
  have i := h.lift_eq f g (p.equal _ t _ f e _ g b)
  exact (i.and h.last r).mono h.last fun _ _ y => y.1.symm ▸ y.2

theorem charts : Charts D K L N (setOfCharts D K L N H C B) := by
  have m := h.zf
  have k := dom h.last
  refine ⟨m,h.last,p.source,?_,?_⟩
  · apply family_graph m p.source (h.chart_fn p)
    intro a t
    obtain ⟨f,b,e⟩ := p.total _ t
    have w := h.identifies p t b e
    rw [setOfCharts,ev_graph t] at w
    rw [w]
    exact push_measure m h.last (m.product k k)
      (point_fn m h.compress.1 h.fibres.1 (reg_typed b).1)
      (AE.of_all h.last fun _ i => (h.at_key b i).1)
  intro a t
  obtain ⟨f,b,e⟩ := p.total _ t
  exact ⟨_,point_fn m h.compress.1 h.fibres.1 (reg_typed b).1,
    fun _ i => h.at_key b i,h.identifies p t b e⟩

end Atlas

end
end VerificationMaster.Descent
