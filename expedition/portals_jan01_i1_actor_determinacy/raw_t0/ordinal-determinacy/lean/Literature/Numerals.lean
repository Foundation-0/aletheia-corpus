import Literature.Quotient
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation

namespace OrdinalPower
variable (h : OrdinalPower D K N J B)
include h


theorem typed (e : pair F a ∈ B) : F ∈ D ∧ IsFunc K K F :=
  name_iff.mp (pair_mem_prod.mp (h.fn.1 e)).1

theorem new (e : pair F a ∈ B) : a ∈ J := (pair_mem_prod.mp (h.fn.1 e)).2

theorem numeral (k : omegaZ ⊆ K) (x : i ∈ omegaZ) :
    pair (graphOn K fun _ => i) i ∈ B := by
  have m := h.zf
  have n := h.base
  have u := dom n
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    have q := m.trans _ m.omega_mem x
    have r : graphOn K (fun _ => i) ∈ names D K :=
      name_iff.mpr ⟨graph_mem m u (by model),graph_fn (fun _ _ => k x)⟩
    obtain ⟨a,e,_⟩ := h.fn.2 _ r
    suffices a = i from this ▸ e
    ext y
    have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
    constructor
    · intro t
      obtain ⟨f,hf,b⟩ := h.onto _ (h.ordinal.mem_trans t (h.new e))
      have l := (h.lt b e).mp t
      have d := (name_iff.mp hf).1
      by_contra bad
      have s := AE.count m n (omega_small m (X := omegaZ) (fun _ z => z))
        (P := fun j z => j ∈ i → ev f z ≠ j) (by model) fun j p => by
          by_cases t : j ∈ i
          · apply AE.mono (AE.other (p := fun z => ev f z = j) ?_ m n
              (by have a := m.trans _ m.omega_mem p; model)) n
            · exact fun _ _ v _ => v
            intro w
            have eq := (h.same b (ih j t p)).mpr
              (w.mono n fun z hz v => by rw [ev_graph hz]; exact v)
            exact bad (eq.symm ▸ t)
          exact .of_all n fun _ _ v => (t v).elim
      obtain ⟨z,hz,p,q⟩ := (s.and n l).get n
      rw [ev_graph hz] at q
      exact p _ (o.mem_trans q x) q rfl
    intro t
    exact (h.lt (ih y t (o.mem_trans t x)) e).mpr (.of_all n fun j d => by
      rw [ev_graph d,ev_graph d]
      exact t)

def strip (K f : Z) := (prod K K).sep fun z => right z ∈ ev f (left z)

theorem make_window (k : omegaZ ⊆ K) (l : omegaZ ⊆ L) (e : pair F L ∈ B)
    (lift : ∀ E ∈ powers D (prod L L), ∃ R ∈ D, CodesPair D L N B E R) :
    Window D K L N B (strip K F) := by
  have m := h.zf
  have d := dom h.base
  have a := (h.typed e).1
  have old : strip K F ∈ D := by
    have x : Fn D left := by unfold left; model
    have y : Fn D right := by unfold right; model
    apply Rel.sep m (m.product d d)
    model
  refine ⟨m,h.base,h.ord,m.trans _ h.height (h.new e),h.graph,old,?_,?_,?_,?_,l,fun _ z => h.numeral k z,lift⟩
  · intro x b
    obtain ⟨g,r,t⟩ := h.onto _ (h.ordinal.mem_trans b (h.new e))
    exact ⟨_,(name_iff.mp r).1,t⟩
  · exact fun _ _ _ _ f _ _ g => (h.same f g).mp rfl
  · exact fun _ _ _ _ f => (h.typed f).2
  intro g b f y
  have t := entry h.fn (name_iff.mpr ⟨b,f⟩)
  refine ⟨_,(h.lt t e).mpr ?_,t⟩
  exact y.mono h.base fun _ _ w => by simpa only [node,left_pair,right_pair] using (mem_sep.mp w).2

end OrdinalPower

end Propagation

end
end UniversalDet.Literature
