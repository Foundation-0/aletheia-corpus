import Literature.ReadAt
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 95000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

namespace Point
variable (r : Point D I U P H Y x)
include r

theorem copy (s : Stage D X H) (b : a ∈ X) (k : a ∈ H) : a ∈ values D X H x := by
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    v none ∈ v (some 0) ∧ ∀ x ∈ v (some 1), pair x (v (some 2)) ∈ v none) := by firstOrder
  have a' := r.toRoom.prior k
  have d : graphOn (Cantor D) (fun _ => a) ∈ maps D (Cantor D) X :=
    maps_iff.mpr ⟨graph_mem (q := fun _ => a) r.zf (cantor_mem r.zf) (by model),graph_fn (fun _ _ => b)⟩
  have j : ∀ z ∈ Cantor D, pair z a ∈ graphOn (Cantor D) (fun _ => a) :=
    fun _ hz => pair_graphOn.mpr ⟨hz,rfl⟩
  obtain ⟨F,f,h,e⟩ := r.hull.reflect p ![maps D (Cantor D) X,Cantor D,a]
    (by intro i; fin_cases i; exact s.mapsH; exact r.cant; exact k)
    ⟨_,r.hull.trans _ (r.hull.sub s.mapsH) d,d,j⟩
  change ∀ z ∈ Cantor D, pair z a ∈ F at e
  change F ∈ maps D (Cantor D) X at h
  have g : IsFunc (Cantor D) X F := (maps_iff.mp h).2
  have q : ev F x = a := ev_eq (isFunc_iff.mp g).2.1 (e _ r.real)
  exact mem_sep.mpr ⟨b,_,f,h,q⟩

theorem seed (s : Stage D X H) (i : I ∈ X) : ev P x ∈ values D X H x :=
  by
    have h : IsFunc (Cantor D) X P := by
      apply isFunc_iff.mpr
      refine ⟨?_,(isFunc_iff.mp r.fn).2.1,fun a b => ⟨_,s.trans _ i (value r.fn b),pair_at r.fn b⟩⟩
      intro z b
      obtain ⟨a,c,y,d,e⟩ := mem_prod.mp (r.fn.1 b)
      exact mem_prod.mpr ⟨_,c,_,s.trans _ i d,e⟩
    exact r.named r.mapH h
end Point

end Fusion

end
end UniversalDet.Literature
