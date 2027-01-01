import Literature.Sections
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


def values (D X H x : Z) := X.sep fun y =>
  ∃ F ∈ H, F ∈ maps D (Cantor D) X ∧ ev F x = y

structure Point (D I U P H Y x : Z) : Prop extends Room D I U P H Y where
  real : x ∈ Cantor D
  meets : Meets D (pos D U P) H x
  cant : Cantor D ∈ H
  select : Uniform D U P
  collect : Collect D U P

structure Stage (D X H : Z) : Prop where
  trans : X.IsTransitive
  member : X ∈ H
  prodH : powers D (prod (Cantor D) X) ∈ H
  mapsH : maps D (Cantor D) X ∈ H

namespace Point
variable (r : Point D I U P H Y x)
include r

theorem named (a : F ∈ H) (f : IsFunc (Cantor D) X F) : ev F x ∈ values D X H x :=
  mem_sep.mpr ⟨value f r.real,_,a,maps_iff.mpr ⟨r.toRoom.prior a,f⟩,rfl⟩

theorem solve (s : Stage D X H) (a : R ∈ H) (t : ∃ y ∈ X, pair x y ∈ R) :
    ∃ y ∈ values D X H x, pair x y ∈ R := by
  have l := r.toRoom
  have d := decision_dense l.zf l.base (l.prior l.mapH) l.fn r.select r.collect
    (l.prior s.member) (l.prior a)
  have b := decisions_in l.hull l.cond s.member a s.mapsH (l.hull.trans _ l.space (mem_sep.mp d).1)
  obtain ⟨A,y,j,k⟩ := r.meets _ b d
  obtain ⟨F,f,u⟩ := (mem_sep.mp j).2.resolve_right fun w => w _ k t
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      v none ∈ v (some 0) ∧ Allows (v (some 1)) (v (some 2)) (v (some 3)) (v none)) := by
    unfold Allows
    firstOrder
  obtain ⟨G,g,e,w⟩ := l.hull.reflect p ![maps D (Cantor D) X,X,R,A]
    (by intro i; fin_cases i; exact s.mapsH; exact s.member; exact a; exact y)
    ⟨_,l.hull.trans _ (l.hull.sub s.mapsH) f,f,u⟩
  obtain ⟨_,_,v,h⟩ := w _ k
  have z : IsFunc (Cantor D) X G := (maps_iff.mp e).2
  exact ⟨_,r.named g z,by erw [ev_eq (isFunc_iff.mp z).2.1 v]; exact h⟩

theorem elementary (s : Stage D X H) : Hull (values D X H x) X := by
  refine ⟨s.trans,sep_subset,?_⟩
  intro n φ v h t
  have p (i : Fin n) := (mem_sep.mp (h i)).2
  choose f a b using p
  obtain ⟨R,j,w⟩ := relation r.zf r.old r.hull r.cant s.member s.prodH φ (f := f) a
  have z : (fun i => checkApp (f i) x) = v := by
    funext i
    rw [app (maps_iff.mp (b i).1).2 r.real,(b i).2]
  have l (y) (e : y ∈ X) : pair x y ∈ R ↔ Holds X φ (bindVar y v) := by
    rw [w _ r.real _ e,tests,z]
  obtain ⟨y,u,k⟩ := t
  obtain ⟨y,a,b⟩ := r.solve s j ⟨y,u,(l _ u).mpr k⟩
  exact ⟨y,a,(l _ (mem_sep.mp a).1).mp b⟩

end Point

end Fusion

end
end UniversalDet.Literature
