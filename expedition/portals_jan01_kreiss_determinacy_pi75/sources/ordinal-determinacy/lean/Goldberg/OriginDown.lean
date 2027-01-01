import Goldberg.BareDown

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem Passage.origin_down (ps : Passage M N f)
    (a : X ∈ M) (b : z ∈ M) (t : T ∈ M) (i : I ∈ M) (c : H ∈ M)
    (h : Origin φ N (f X) (f z) (f T) (f I) (f H)) : Origin φ M X z T I H := by
  have v := ps.short_book a i c h.toLedger
  have l := v.chronicle_down h.toChronicle
  have e := (ps.elem.mem b a).mpr h.input
  have u := (ps.elem.mem t i).mpr h.top
  refine ⟨l,e,?_,v.graph_down h.graph,ps.bare_down i c h.bare,
    (v.enters u e).mpr h.success,?_⟩
  · have p : Expressible (fun _ (v : Fin 2 → Z) => Succ (v 0) (v 1)) := by
      unfold Succ
      firstOrder
    have d : Succ T I := by
      apply (ps.transfer (d' := ![T,I]) p (by intro r; fin_cases r; exact t; exact i)).mpr
      change Succ (f T) (f I)
      rw [h.index]
      exact ⟨mem_insert _ _,fun _ j => mem_insert_iff.mpr (.inr j),
        fun _ j => (mem_insert_iff.mp j).symm⟩
    ext x
    rw [mem_insert_iff]
    exact ⟨fun j => (d.2.2 _ j).symm,fun j => j.elim (fun k => k.symm ▸ d.1) (d.2.1 _)⟩
  intro j r q
  exact h.minimal _ ((ps.elem.mem (ps.source _ t r) t).mp r)
    ((v.enters (l.ord.mem_trans r u) e).mp q)

end
end VerificationMaster.Goldberg
