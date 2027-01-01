import SmallRange.Alignment

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing

def Supported (M K U : Z) := ∃ X ∈ U, ∃ b ∈ K, Lists M b X

theorem Frame.supported (w : Frame M I K U) (r : Regular M K)
    (a : A ∈ M) (s : A ⊆ K) (h : M = L M A)
    (l : w.up K = w.full.up K) : Supported M K U := by
  have eq : w.up A = w.full.up A := by
    rw [w.truncate r a s,l]
    ext x
    rw [mem_inter]
    exact ⟨And.left,fun t => ⟨t,w.full.preserves_sub a w.index s t⟩⟩
  have c (z) (d : z ∈ M) := w.all_equal a h eq (w.aligned r a s h l) d
  have old := w.full.elem.maps a
  have img : w.up A ∈ w.full.target := by rwa [eq]
  have same := w.shared a h img
  rw [eq,←w.full.built a h] at same
  let F := graphOn I id
  have f : Rep M I ∅ F := w.full.graph (Tm.var ()) (.inl rfl)
  have member := w.full.in_target (w.full.node f)
  rw [←same] at member
  obtain ⟨G,g,t⟩ := w.target_iff.mp member
  have d := ((w.full.node (Frame.lift g)).eq w.full (w.full.node f)).mp
    ((w.all_fixed r c g).symm.trans t)
  obtain ⟨X,u,p⟩ := d
  have b : X ⊆ im I (ev G) := by
    intro i j
    have k := (w.law.parts u).2 j
    have e := p i j
    change ev G i = ev (graphOn I id) i at e
    rw [ev_graph k] at e
    exact im_iff.mpr ⟨i,k,e⟩
  exact ⟨X,u,(g.few.mono b).resolve_left r.nonzero⟩

theorem Frame.discontinuous (w : Frame M I K U) (r : Regular M K)
    (a : A ∈ M) (s : A ⊆ K) (h : M = L M A)
    (n : ¬Supported M K U) : w.up K ∈ w.full.up K := by
  by_contra q
  have e := ((w.ordinal w.index r.ordinal).notMem_iff_subset
    (w.full.ordinal w.index r.ordinal)).mp q
  exact n (w.supported r a s h (ZFSet.ext fun _ => ⟨fun k => w.initial r k,fun k => e k⟩))

end
end VerificationMaster.SmallRange
