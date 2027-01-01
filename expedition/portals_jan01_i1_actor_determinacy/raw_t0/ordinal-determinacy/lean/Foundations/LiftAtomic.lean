import Foundations.LiftMatrix

/-! Equality and membership for arbitrary pairs of representatives,
including those with distinct seeds. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Equal (f g : Term Q I) (x y : Z) := f.get x = g.get y
def Member (f g : Term Q I) (x y : Z) := f.get x ∈ g.get y

theorem equal_mem (m : ModelsZF Q) (i : I ∈ Q) (f g : Term Q I) :
    matrix I (Equal f g) ∈ Q := by
  let T : Forcing.Binary (Fin 2) := fun W v x y =>
    ∃ z ∈ W, pair x z ∈ v 0 ∧ pair y z ∈ v 1
  have c : Forcing.Definable T := by intro β v x y; unfold T; firstOrder
  have e : matrix I (Equal f g) = Tower.relation T Q ![f.graph,g.graph] I I := by
    ext z
    constructor
    · intro h
      unfold matrix filterPairs at h
      obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
      exact relation_iff.mpr ⟨a,b,_,f.maps a,f.atPoint a,(g.entry b).mpr ((matrix_iff a b).mp h).symm⟩
    intro h
    obtain ⟨x,a,y,b,rfl,_,_,r,s⟩ := (mem_sep.mp h).2
    exact (matrix_iff a b).mpr (((f.entry a).mp r).trans ((g.entry b).mp s).symm)
  rw [e]
  exact relation_mem m c (by intro n; fin_cases n; exact f.member; exact g.member) i i

theorem member_mem (m : ModelsZF Q) (i : I ∈ Q) (f g : Term Q I) :
    matrix I (Member f g) ∈ Q := by
  let T : Forcing.Binary (Fin 2) := fun W v x y =>
    ∃ z ∈ W, ∃ r ∈ W, pair x z ∈ v 0 ∧ pair y r ∈ v 1 ∧ z ∈ r
  have c : Forcing.Definable T := by intro β v x y; unfold T; firstOrder
  have e : matrix I (Member f g) = Tower.relation T Q ![f.graph,g.graph] I I := by
    ext z
    constructor
    · intro h
      unfold matrix filterPairs at h
      obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
      exact relation_iff.mpr ⟨a,b,_,f.maps a,_,g.maps b,f.atPoint a,g.atPoint b,(matrix_iff a b).mp h⟩
    intro h
    obtain ⟨x,a,y,b,rfl,_,_,_,_,r,s,t⟩ := (mem_sep.mp h).2
    obtain rfl := (f.entry a).mp r
    obtain rfl := (g.entry b).mp s
    exact (matrix_iff a b).mpr t
  rw [e]
  exact relation_mem m c (by intro n; fin_cases n; exact f.member; exact g.member) i i

structure Point (Q I J : Z) where
  fn : Term Q I
  seed : Z
  inside : seed ∈ J

def Same (j : Z → Z) (p q : Point Q I J) := Test I j p.seed q.seed (Equal p.fn q.fn)
def Belongs (j : Z → Z) (p q : Point Q I J) := Test I j p.seed q.seed (Member p.fn q.fn)

namespace Scale
variable (d : Scale Q I R J j) {f g h : Point Q I J}
include d

theorem symm (e : Lift.Same j f g) : Lift.Same j g f :=
  d.flip f.inside g.inside (equal_mem d.source.1 d.lo _ _) (equal_mem d.source.1 d.lo _ _)
    (fun _ _ _ _ a => Eq.symm a) e

theorem subst_left (e : Lift.Same j f g) (b : Lift.Belongs j g h) : Lift.Belongs j f h :=
  d.join f.inside g.inside h.inside (equal_mem d.source.1 d.lo _ _)
    (member_mem d.source.1 d.lo _ _) (member_mem d.source.1 d.lo _ _)
    (by unfold Equal Member; intro _ _ _ _ _ _ a r; rwa [a]) e b

theorem subst_right (e : Lift.Same j f g) (b : Lift.Belongs j h f) : Lift.Belongs j h g :=
  d.join h.inside f.inside g.inside (member_mem d.source.1 d.lo _ _)
    (equal_mem d.source.1 d.lo _ _) (member_mem d.source.1 d.lo _ _)
    (by unfold Equal Member; intro _ _ _ _ _ _ a r; rwa [← r]) b e

end Scale
end
end UniversalDet.Foundations.Lift
