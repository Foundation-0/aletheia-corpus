import Foundations.LiftAtomic

/-! Two representatives can be read at a common seed. The new
functions need the prescribed values only on ordered pairs. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def on (f : Term Q I) (i : a ∈ J) : Point Q I J := ⟨f,a,i⟩

namespace Scale
variable (d : Scale Q I R J j)
include d

theorem pair_in (i : a ∈ J) (h : b ∈ J) : pair a b ∈ J := d.cod.2.2 _ i _ h

theorem first (i : a ∈ J) (h : b ∈ J) (f : Term Q I) :
    ∃ g : Term Q I, Lift.Same j (on f i) (on g (d.pair_in i h)) ∧
      ∀ x ∈ I, ∀ y ∈ I, g.get (pair x y) = f.get x := by
  let T : Forcing.Binary (Fin 2) := fun _ v p z =>
    ∃ x ∈ v 0, ∃ y ∈ v 0, p = pair x y ∧ pair x z ∈ v 1
  have c : Forcing.Definable T := by intro β v x y; unfold T; firstOrder
  obtain ⟨_,r,_,s,u,k⟩ := select_on d.source c (v := ![I,f.graph])
    (by intro n; fin_cases n; exact d.lo; exact f.member) d.lo
  let g := Term.ofFn d.source.1 r s u
  have p (x) (hx : x ∈ I) (y) (hy : y ∈ I) : g.get (pair x y) = f.get x := by
    obtain ⟨_,_,_,_,e,l⟩ := k _ _ (g.atPoint (d.dom.2.2 _ hx _ hy))
      ⟨_,f.maps hx,_,hx,_,hy,rfl,f.atPoint hx⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ((f.entry hx).mp l).symm
  refine ⟨g,?_,p⟩
  have t : Expressible (fun _ (v : Fin 2 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ z ∈ v 0, z = pair x y → pair x z ∈ v 1) := by firstOrder
  have e := d.lift (v := ![I,matrix I (Equal f g)]) t (by
    intro n; fin_cases n; exact d.small; exact matrix_small d.dom (equal_mem d.source.1 d.lo f g))
  exact e.mp (by
    rintro x hx y hy _ _ rfl
    exact (matrix_iff hx (d.dom.2.2 _ hx _ hy)).mpr (p _ hx _ hy).symm)
    _ (d.at_target i) _ (d.at_target h) _ (d.at_target (d.pair_in i h)) rfl

theorem second (i : a ∈ J) (h : b ∈ J) (f : Term Q I) :
    ∃ g : Term Q I, Lift.Same j (on f h) (on g (d.pair_in i h)) ∧
      ∀ x ∈ I, ∀ y ∈ I, g.get (pair x y) = f.get y := by
  let T : Forcing.Binary (Fin 2) := fun _ v p z =>
    ∃ x ∈ v 0, ∃ y ∈ v 0, p = pair x y ∧ pair y z ∈ v 1
  have c : Forcing.Definable T := by intro β v x y; unfold T; firstOrder
  obtain ⟨_,r,_,s,u,k⟩ := select_on d.source c (v := ![I,f.graph])
    (by intro n; fin_cases n; exact d.lo; exact f.member) d.lo
  let g := Term.ofFn d.source.1 r s u
  have p (x) (hx : x ∈ I) (y) (hy : y ∈ I) : g.get (pair x y) = f.get y := by
    obtain ⟨_,_,_,_,e,l⟩ := k _ _ (g.atPoint (d.dom.2.2 _ hx _ hy))
      ⟨_,f.maps hy,_,hx,_,hy,rfl,f.atPoint hy⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ((f.entry hy).mp l).symm
  refine ⟨g,?_,p⟩
  have t : Expressible (fun _ (v : Fin 2 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ z ∈ v 0, z = pair x y → pair y z ∈ v 1) := by firstOrder
  have e := d.lift (v := ![I,matrix I (Equal f g)]) t (by
    intro n; fin_cases n; exact d.small; exact matrix_small d.dom (equal_mem d.source.1 d.lo f g))
  exact e.mp (by
    rintro x hx y hy _ _ rfl
    exact (matrix_iff hy (d.dom.2.2 _ hx _ hy)).mpr (p _ hx _ hy).symm)
    _ (d.at_target i) _ (d.at_target h) _ (d.at_target (d.pair_in i h)) rfl

end Scale
end
end UniversalDet.Foundations.Lift
