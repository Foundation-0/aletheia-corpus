import Literature.CapturePoint
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
open Pullback.CutTree
namespace Narrow


structure Data (D I G F X H : Z) : Prop extends Ready D I X H where
  idx : Index (measures D I) G F
  code : F ∈ H
  here : F ∈ X
  ord : G ∈ H
  box : powers D (prod I (measures D I)) ∈ H
  domMap : maps D I G ∈ H
  realMap : maps D (Cantor D) G ∈ H

theorem earlier (w : ModelsZFC W) (lr : RealInner W D)
    (r : Point D I V P H Y x) (c : Context D I Y H) (s : Data D I G F X H)
    (hu : U ∈ H) (hv : V ∈ H) (u : IsMeasure D I U)
    (g : Available D (ev P x)) (ra : Realizes I H U a) (lt : a ∈ ev P x) :
    Ketonen D I U V := by
  have rb := c.realizes r.base (value r.fn r.real) (fun _ t => r.hit t)
  obtain ⟨T,t,k,e⟩ := capture w lr r c s.toReady g lt
  obtain ⟨j,z,b⟩ := (isFunc_iff.mp s.idx.fn).2.2 _ (measures_iff.mpr k)
  have h := r.elementary s.toStage
  have dj := h.entry (r.copy s.toStage s.here s.code) t (isFunc_iff.mp s.idx.fn).2.1 b
  obtain ⟨f,hf,fn,q⟩ := r.control s.ord s.idx.ord s.domMap s.realMap dj z
  have inside := c.large.decode_mem c.zf c.sub c.domain c.family s.ord s.code hf hu s.box
  have good := s.idx.decode_fn (I := I) (isFunc_iff.mp fn).2.1 (measures_iff.mpr u)
  have atb := decode_value (U := U) rb.1 (measures_iff.mpr k)
    (show Reads G F f (ev P x) T from ⟨j,z,q,b⟩)
  have ext : H ∩ X ⊆ values D X H x :=
    fun _ a => r.copy s.toStage (mem_inter.mp a).2 (mem_inter.mp a).1
  exact c.lift hu hv r.base rb inside good atb
    (c.captured h s.bound.alg ext (r.seed s.toStage s.bound.dom) rb.1 lt ra e).2

theorem compare (w : ModelsZFC W) (lr : RealInner W D)
    (p : Point D I U P H Y x) (q : Point D I V Q H Y y)
    (c : Context D I Y H) (s : Data D I G F X H)
    (hu : U ∈ H) (hv : V ∈ H) (g : ∀ i ∈ I, Available D i) :
    U = V ∨ Ketonen D I U V ∨ Ketonen D I V U := by
  have a := value p.fn p.real
  have b := value q.fn q.real
  have l := c.realizes p.base a (fun _ t => p.hit t)
  have r := c.realizes q.base b (fun _ t => q.hit t)
  rcases (c.ord.mem a).mem_trichotomous (c.ord.mem b) with z|z|z
  · exact .inr (.inl (earlier w lr q c s hu hv p.base (g _ b) l z))
  · rw [z] at l
    exact .inl (distinct_realizers c.large hu hv p.base q.base l r)
  exact .inr (.inr (earlier w lr p c s hv hu q.base (g _ a) r z))

end Narrow

end Fusion

end
end UniversalDet.Literature
