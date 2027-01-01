import SuslinSelect.Fixed
import Literature.Norm

namespace VerificationMaster.SelectionBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback SuslinSelect Classical
variable {W D T X Y I J H K L F G A B C E M R U P s i j k x y z d a b u r w v g : Z}
set_option maxHeartbeats 1400000

theorem labels_fn (m : ModelsZF D) (h : SuslinSelect.Closed D L T) : Fn D (labels D L T) := by
  have b := h.old
  have w := m.omega_mem
  have c := cantor_mem m
  have d := sequences_in m h.labels
  have p := m.product w h.labels
  unfold labels Best Agree SuslinSelect.At
  model

/-- We thin the identity relation. Every branch of its closed code
has coincident real coordinates, so the label component alone records
all of the extra data needed by the fusion limit test. -/
theorem family (m : ModelsZF D) (f : FixedPairs D L U P) : Fusion.Labels.Family D L U P := by
  intro A a
  obtain ⟨v,k⟩ := mem_powers.mp (mem_sep.mp a).1
  have g := graph_mem m v (q := fun x => x) (by model)
  have b : graphOn A (fun x => x) ⊆ prod A (Cantor D) :=
    (graph_fn fun _ t => k t).1
  obtain ⟨B,t,u,T,c,r,e⟩ := f A a _ g b (fun _ h => ⟨_,k h,pair_graphOn.mpr ⟨h,rfl⟩⟩)
  have sub := (mem_powers.mp (mem_sep.mp t).1).2
  have pairwise (x) (h : x ∈ B) : SuslinSelect.At T x x (labels D L T x) := by
    obtain ⟨y,_,_,_,n⟩ := (e _ (sub h)).mp h
    have q := SuslinSelect.branch m c n
    obtain ⟨_,j,l⟩ := c.types q
    have eq : output D L T x = x := (pair_graphOn.mp (r _ (sub h) _ j ⟨_,l,q⟩)).2
    rwa [eq] at q
  refine ⟨_,t,u,_,labels_fn m c,fun x h => (c.types (pairwise x h)).2.2,?_⟩
  intro x j w l z
  apply (e _ j).mpr
  refine ⟨_,j,_,l,c.limit _ j _ j _ l ?_⟩
  intro n i
  obtain ⟨y,h,q⟩ := z n i
  exact ⟨_,sub h,_,sub h,_,(c.types (pairwise y h)).2.2,pairwise y h,
    fun _ v => (q _ v).1,q⟩

end
end VerificationMaster.SelectionBase
