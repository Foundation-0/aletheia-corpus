import V3Invariant.Cone
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Referee
namespace Hereditarily
variable {h q r E₀ t Q L₀ : Z}

def Atom (P R p : Z) : Prop :=
  ∀ q ∈ P, relates R q p → ∀ r ∈ P, relates R r p →
    ∃ t ∈ P, relates R t q ∧ relates R t r

theorem atom_trivial (b : Forcing.Base M P R) (g : Generic M P R G)
    (a : p ∈ G) (z : Atom P R p) : extension M G = M := by
  have m := b.model
  have r := b.order.order
  have d := b.order.conditions
  have y := b.point (g.cond _ a)
  have h : G ∈ M := by
    have e : G = P.sep (fun q=>∃ t ∈ P, relates R t p ∧ relates R t q) := by
      ext q
      rw [mem_sep]
      constructor
      · intro w
        exact ⟨g.cond _ w,g.directed _ a _ w |>.imp fun _ v=>
          ⟨g.cond _ v.1,v.2⟩⟩
      rintro ⟨w,t,i,k,u⟩
      obtain ⟨x,j,s⟩ := b.below g (under_mem b i) a fun r o l=>by
        obtain ⟨x,v,f,h⟩ := z _ i k _ o l
        exact ⟨x,mem_sep.mpr ⟨v,f⟩,h⟩
      exact g.upward _ j _ w (b.order.trans _ _ _ (mem_sep.mp s).2 u)
    rw [e]
    exact Rel.sep m d (by unfold relates; model)
  exact le_antisymm (extension_inside m (fun _ v=>v) h) (b.ground g)

theorem atomless_part (b : Forcing.Base M P R) (g : Generic M P R G)
    (n : extension M G ≠ M) :
    ∃ p ∈ G, ∀ q ∈ Under P R p, ¬ Atom (Under P R p) (OrderAt P R p) q := by
  have m := b.model
  have r := b.order.order
  have d := b.order.conditions
  have y : P.sep (Atom P R) ∈ M := Rel.sep m d (by unfold Atom relates; model)
  have e : ∃ p ∈ G, ∀ q ∈ Under P R p, ¬ Atom P R q := by
    by_contra! a
    obtain ⟨p,j,s⟩ := b.meet g y fun p i=>by
      obtain ⟨q,h,u⟩ := a _ i
      exact ⟨_,mem_sep.mpr ⟨(mem_sep.mp h).1,u⟩,(mem_sep.mp h).2⟩
    exact n (atom_trivial b g j (mem_sep.mp s).2)
  obtain ⟨p,i,o⟩ := e
  refine ⟨p,i,?_⟩
  intro q s a
  apply o _ s
  intro x j k z h t
  have e : x ∈ Under P R p := mem_sep.mpr ⟨j,b.order.trans _ _ _ k (mem_sep.mp s).2⟩
  have u : z ∈ Under P R p := mem_sep.mpr ⟨h,b.order.trans _ _ _ t (mem_sep.mp s).2⟩
  obtain ⟨y,v,w,l⟩ := a _ e (mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨e,s⟩⟩)
    _ u (mem_inter.mpr ⟨t,pair_mem_prod.mpr ⟨u,s⟩⟩)
  exact ⟨_,(mem_sep.mp v).1,(mem_inter.mp w).1,(mem_inter.mp l).1⟩

end Hereditarily
end
end V3Invariant
