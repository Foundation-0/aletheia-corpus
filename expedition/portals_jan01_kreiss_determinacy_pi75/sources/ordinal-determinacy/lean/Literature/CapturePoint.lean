import Literature.BoundedCapture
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


theorem power_in (m : ModelsZF D) (b : Bound D I X) (h : Hull H X)
    (k : K ∈ H) (s : K ⊆ I) : powers D K ∈ H := by
  have p : Expressible (fun W (v : Option (Fin 1) → Z) =>
    ∀ B ∈ W, B ∈ v none ↔ ∀ i ∈ B, i ∈ v (some 0)) := by firstOrder
  have d := m.trans _ b.old
  have z : powers D K ∈ X := b.trans _ b.tabs (mem_powers.mpr
    ⟨m.power _ (d (h.sub k)),fun _ t => mem_powers.mpr
      ⟨(mem_powers.mp t).1,fun _ y => s ((mem_powers.mp t).2 y)⟩⟩)
  apply h.unique p (fun _ => _) (fun _ => k) z
  intro B y
  change (∀ A ∈ X, A ∈ B ↔ ∀ i ∈ A, i ∈ K) ↔ _
  constructor
  · intro u
    ext A
    exact ⟨fun t => mem_powers.mpr ⟨d (b.trans _ y t),fun i => (u _ (b.trans _ y t)).mp t i⟩,
      fun t => (u _ (b.trans _ z t)).mpr fun _ j => (mem_powers.mp t).2 j⟩
  rintro rfl A e
  exact ⟨fun u _ v => (mem_powers.mp u).2 v,fun u => mem_powers.mpr ⟨d e,fun i => u i⟩⟩

structure Ready (D I X H : Z) : Prop extends Stage D X H where
  bound : Bound D I X
  small : traces D I ∈ H

theorem capture (w : ModelsZFC W) (lr : RealInner W D)
    (r : Point D I U P H Y x) (c : Context D I Y H) (s : Ready D I X H)
    (g : Available D (ev P x)) (lt : a ∈ ev P x) :
    ∃ T ∈ values D X H x, IsMeasure D I T ∧ Realizes I (values D X H x) T a := by
  have b := s.bound
  have h := r.elementary s.toStage
  have y := r.seed s.toStage b.dom
  have space : CaptureSpace D I X (values D X H x) :=
    ⟨c.zf,c.zf.trans _ b.old,h,r.copy s.toStage b.dom c.domain,
      r.copy s.toStage b.omega r.omega,r.copy s.toStage b.alg c.algebra,
      r.copy s.toStage b.small s.small,b.lists⟩
  have d := c.ord.subset_of_mem (value r.fn r.real)
  obtain ⟨T,t,k,e⟩ := realize_small w lr b h y (r.copy s.toStage b.cantor r.cant)
    (power_in c.zf b h y d) space.omega space.alg d g lt
  exact ⟨_,t,space.measure t k e,e⟩

end Narrow

end Fusion

end
end UniversalDet.Literature
