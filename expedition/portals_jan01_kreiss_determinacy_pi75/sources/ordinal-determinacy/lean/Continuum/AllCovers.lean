import Continuum.RowCover
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap

def Extends (D E : Z) := E ⊆ D ∧ ∀ X ∈ D, ∃ Y ∈ E, X ⊆ Y

structure System (V I K D S : Z) : Prop where
  members : D ∈ V
  bound : D ⊆ space V K
  index : S ∈ V
  size : Lists V I S
  active : S.Nonempty
  extends_each : ∀ E ∈ S, Extends D E
  joined : ∀ F ∈ V, UniqueValues F → priorSet K I D F ∈ D

def Reaches (S X Y : Z) := ∀ E ∈ S, ∃ Z ∈ E, (∀ t ∈ X, t ∈ Z) ∧ ∀ t ∈ Z, t ∈ Y

theorem System.reach (c : System V I K D S) (v : ModelsZFC V) (l : I ∈ V)
    (x' : X ∈ D) : ∃ Y ∈ D, Reaches S X Y := by
  obtain ⟨f,h,u,t'⟩ := c.size
  obtain ⟨g,r,fn,p⟩ := Columns.total v.1 l c.index c.active h u t'
  let R := (prod I D).sep fun z =>
    ∃ i ∈ I, ∃ Y ∈ D, z = pair i Y ∧ ∃ E ∈ S, pair i E ∈ g ∧ Y ∈ E ∧ ∀ t ∈ X, t ∈ Y
  have e : Expressible (fun _ (w : Option (Fin 5) → Z) =>
    ∃ i ∈ w (some 0), ∃ Y ∈ w (some 1), w none = pair i Y ∧
      ∃ E ∈ w (some 2), pair i E ∈ w (some 3) ∧ Y ∈ E ∧ ∀ t ∈ w (some 4), t ∈ Y) := by
    firstOrder
  have z : R ∈ V := e.sep v.1 (v.1.product l c.members) ![I,D,S,g,X] (by
    intro i; fin_cases i; exact l; exact c.members; exact c.index; exact r; exact v.1.trans _ c.members x')
  have total (i) (i' : i ∈ I) : ∃ Y ∈ D, pair i Y ∈ R := by
    obtain ⟨E,a,b⟩ := (isFunc_iff.mp fn).2.2 _ i'
    obtain ⟨Y,j,k⟩ := (c.extends_each _ a).2 _ x'
    have q := (c.extends_each _ a).1 j
    exact ⟨_,q,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i',q⟩,_,i',_,q,rfl,E,a,b,j,k⟩⟩
  obtain ⟨F,m,ff,sub'⟩ := Omega.select v l c.members z total
  refine ⟨_,c.joined _ m (isFunc_unique ff),?_⟩
  intro E a
  obtain ⟨i,j,k⟩ := p _ a
  obtain ⟨Z,b,q⟩ := (isFunc_iff.mp ff).2.2 _ j
  obtain ⟨_,_,_,_,_,w,_,_,y,b',s⟩ := mem_sep.mp (sub' q)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp w
  obtain rfl := isFunc_unique fn k y
  refine ⟨_,b',s,?_⟩
  exact fun _ h => mem_sep.mpr ⟨(in_space.mp (c.bound b)).1 h,i,j,Z,b,q,h⟩
end
end CanonicalContinuum.Width
