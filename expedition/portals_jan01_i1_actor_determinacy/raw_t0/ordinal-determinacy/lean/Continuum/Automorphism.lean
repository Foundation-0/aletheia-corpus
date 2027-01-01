import Continuum.Shift
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀


def Moved (L D S p q : Z) :=
  ∀ i ∈ L, ∀ y ∈ D, pair i y ∈ q ↔ ∃ j ∈ L, pair j i ∈ S ∧ pair j y ∈ p

theorem moved_iff (h : q ⊆ prod L D) : Moved L D S p q ↔ q = shift L D S p := by
  constructor
  · intro k
    ext z
    by_cases e : z ∈ prod L D
    · obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp e
      rw [shift_iff,and_iff_right (And.intro hi hy)]
      exact k _ hi _ hy
    exact iff_of_false (fun v => e (h v)) (fun v => e (shift_sub v))
  rintro rfl i hi y hy
  rw [shift_iff,and_iff_right (And.intro hi hy)]

namespace Context
variable (c : Context B ι δ) (s : Exchange B ι.toZFSet S)
include c s
local notation "σ" => shift L₁ D₁ S
local notation "Γ" => graphOn P₀ (shift L₁ D₁ S)

theorem shift_graph : Γ ∈ B := by
  have m := c.model.1
  let test := fun z => ∃ p ∈ P₀, ∃ q ∈ P₀, z = pair p q ∧ Moved L₁ D₁ S p q
  have w : Γ = (prod P₀ P₀).sep test := by
    ext z
    constructor
    · intro v
      obtain ⟨p,h,rfl⟩ := mem_graphOn.mp v
      have a := c.mapped s h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,a⟩,_,h,_,a,rfl,(moved_iff shift_sub).mpr rfl⟩
    intro k
    obtain ⟨_,p,u,q,v,rfl,t⟩ := mem_sep.mp k
    exact pair_graphOn.mpr ⟨u,(moved_iff (mem.mp v).1.1).mp t⟩
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧
      Moved (v (some 1)) (v (some 2)) (v (some 3)) p q) := by
    unfold Moved
    firstOrder
  rw [w]
  exact e.sep m (m.product c.od.1 c.od.1) ![P₀,L₁,D₁,S] (by
    intro i; fin_cases i; exact c.od.1; exact c.row; exact c.target; exact s.internal)

theorem permutes : Permutes P₀ R₀ {∅} Γ := by
  have inv (x) (h : x ∈ P₀) := s.twice (mem.mp h).1.1
  have a (x) (h : x ∈ P₀) := c.mapped s h
  have v (x) (h : x ∈ P₀) : pair x (σ x) ∈ Γ := pair_graphOn.mpr ⟨h,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro z k
    obtain ⟨x,h,rfl⟩ := mem_graphOn.mp k
    exact pair_mem_prod.mpr ⟨h,a _ h⟩
  · intro x h
    exact ⟨_,v _ h,fun _ k => (pair_graphOn.mp k).2⟩
  · intro y h
    exact ⟨_,a _ h,pair_graphOn.mpr ⟨a _ h,(inv _ h).symm⟩⟩
  · intro x h y k z _ u w
    have e := (pair_graphOn.mp u).2.symm.trans (pair_graphOn.mp w).2
    exact (inv _ h).symm.trans ((congrArg (shift L₁ D₁ S) e).trans (inv _ k))
  · intro x h y k p _ q _ u w
    rw [(pair_graphOn.mp u).2,(pair_graphOn.mp w).2,reverse_mem,reverse_mem,
      and_iff_right h,and_iff_right k,and_iff_right (a _ h),and_iff_right (a _ k)]
    exact (s.order (mem.mp k).1.1 (mem.mp h).1.1).symm
  intro x hx
  obtain rfl := mem_singleton.mp hx
  refine pair_graphOn.mpr ⟨c.greatest.1,?_⟩
  ext z
  apply iff_of_false (notMem_empty _)
  intro h
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (shift_sub h)
  obtain ⟨_,_,_,_,j⟩ := shift_iff.mp h
  exact notMem_empty _ j

end Context
end
end CanonicalContinuum.Collapse
