import Continuum.LowExchange
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

local notation "D₀" => prod E₀ Γ
local notation "S₀" => liftS E₀ Γ S
local notation "σ" => Collapse.shift D₀ E₀ S₀
local notation "Ξ" => graphOn P₀ (Collapse.shift D₀ E₀ S₀)
variable (ex : Collapse.Exchange M γ.toZFSet S)

theorem rectangle (h : p ∈ P₀) : p ⊆ prod D₀ E₀ :=
  fun _ e => (mem_sep.mp ((member.mp h).2.1 e)).1

include w ex

theorem mapped (h : p ∈ P₀) : σ p ∈ P₀ := by
  have m := w.model
  have s := lift_exchange m w.height w.row ex
  have k := m.product w.height w.row
  obtain ⟨a,b,u,l⟩ := member.mp h
  refine member.mpr ⟨s.internal_shift m k w.height a,?_,s.functional u,
    size_shift m w.height k s a w.row l⟩
  intro t j
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (Collapse.shift_sub j)
  obtain ⟨_,_,_,r,q⟩ := Collapse.shift_iff.mp j
  obtain ⟨_,x,_,_,_,v,rfl,rfl,_⟩ := lift_mem.mp r
  obtain ⟨_,n,_,l⟩ := (cell (isOrdinal_toZFSet ε).isTransitive).mp (b q)
  exact (cell (isOrdinal_toZFSet ε).isTransitive).mpr ⟨x,n,v,l⟩

theorem shift_graph : Ξ ∈ M := by
  have m := w.model
  let test := fun z => ∃ p ∈ P₀, ∃ q ∈ P₀, z = pair p q ∧ Collapse.Moved D₀ E₀ S₀ p q
  have ww : Ξ = (prod P₀ P₀).sep test := by
    ext z
    constructor
    · intro v
      obtain ⟨p,h,rfl⟩ := mem_graphOn.mp v
      have a := mapped w ex h
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,a⟩,_,h,_,a,rfl,(Collapse.moved_iff Collapse.shift_sub).mpr rfl⟩
    intro k
    obtain ⟨_,p,u,q,v,rfl,t⟩ := mem_sep.mp k
    exact pair_graphOn.mpr ⟨u,(Collapse.moved_iff (rectangle v)).mp t⟩
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), v none = pair p q ∧
      Collapse.Moved (v (some 1)) (v (some 2)) (v (some 3)) p q) := by
    unfold Collapse.Moved
    firstOrder
  rw [ww]
  exact e.sep m (m.product (base w).order.conditions (base w).order.conditions) ![P₀,D₀,E₀,S₀] (by
    intro i; fin_cases i; exact (base w).order.conditions; exact (m.product w.height w.row); exact w.height; exact (lift_exchange m w.height w.row ex).internal)

theorem permutes : Permutes P₀ R₀ {∅} Ξ := by
  have inv (x) (h : x ∈ P₀) := (lift_exchange w.model w.height w.row ex).twice (rectangle h)
  have a (x) (h : x ∈ P₀) := mapped w ex h
  have v (x) (h : x ∈ P₀) : pair x (σ x) ∈ Ξ := pair_graphOn.mpr ⟨h,rfl⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro z k
    obtain ⟨x,h,rfl⟩ := mem_graphOn.mp k
    exact pair_mem_prod.mpr ⟨h,a _ h⟩
  · intro x h
    exact ⟨_,v _ h,fun _ k => (pair_graphOn.mp k).2⟩
  · intro y h
    exact ⟨_,a _ h,pair_graphOn.mpr ⟨a _ h,(inv _ h).symm⟩⟩
  · intro x h y k z _ u ww
    have e := (pair_graphOn.mp u).2.symm.trans (pair_graphOn.mp ww).2
    exact (inv _ h).symm.trans ((congrArg (Collapse.shift D₀ E₀ S₀) e).trans (inv _ k))
  · intro x h y k p _ q _ u ww
    rw [(pair_graphOn.mp u).2,(pair_graphOn.mp ww).2,reverse_mem,reverse_mem,
      and_iff_right h,and_iff_right k,and_iff_right (a _ h),and_iff_right (a _ k)]
    exact ((lift_exchange w.model w.height w.row ex).order (rectangle k) (rectangle h)).symm
  intro x hx
  obtain rfl := mem_singleton.mp hx
  refine pair_graphOn.mpr ⟨(top w).1,?_⟩
  ext z
  apply iff_of_false (notMem_empty _)
  intro h
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (Collapse.shift_sub h)
  obtain ⟨_,_,_,_,j⟩ := Collapse.shift_iff.mp h
  exact notMem_empty _ j

end
end CanonicalContinuum.Low
