import Continuum.ProductDense

/- Meet dense subclasses of the product as well as all bounded cross-genericity requirements. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

local notation "V₂" => extension K G

variable {Q T O J : Z} {s₀ s₁ : Forcing.Presentation}

open UniversalDet.Successor
variable {G₀ H₀ : Z}

theorem ranged (c : (W : Set Z).Countable) (f : Z → Z) :
    ((ZFSet.range fun w : W => f w.val : Z) : Set Z).Countable := by
  apply (c.image f).mono
  intro x h
  obtain ⟨e,rfl⟩ := mem_range.mp h
  exact ⟨e.val,e.property,rfl⟩

theorem unite {A B : Z} (a : (A : Set Z).Countable) (b : (B : Set Z).Countable) :
    ((A ∪ B : Z) : Set Z).Countable :=
  (a.union b).mono (fun _ h => mem_union.mp h)

theorem across_product (a : Presented s₁ U D Q X Y)
    (u : Presented s₀ U D G P R) (count : (U : Set Z).Countable) :
    ∃ H, Forcing.Generic U P R H ∧ Across s₀ D P R Q H ∧ MeetPair U X Y P R Q H := by
  let W := extension D Q
  have cw : (W : Set Z).Countable :=
    extension_countable (count.mono (fun _ h => u.trans _ u.ground h)) Q
  let family := ZFSet.range (fun z : W => liftDense P R z.val)
  let more := ZFSet.range (fun z : U => responses Q P R z.val)
  have cnt : ((U ∪ (family ∪ more) : Z) : Set Z).Countable :=
    unite count (unite (ranged cw _) (ranged count _))
  obtain ⟨p,hp⟩ := u.generic.nonempty
  obtain ⟨H,gen,_⟩ := Forcing.through cnt ⟨_,mem_union.mpr (.inl u.ground)⟩
    (C := fun p => p ∈ P) (le := relates R) (fun _ h => u.trans _ u.order.conditions h)
    u.order.refl (fun a b c _ _ _ => u.order.trans a b c) (u.generic.cond _ hp)
  have ug := generic_restrict (show U ⊆ U ∪ (family ∪ more) from fun _ h => mem_union.mpr (.inl h)) gen
  have v : Presented s₀ U D H P R := { u with generic := ug }
  refine ⟨H,ug,?_,?_⟩
  case refine_2 =>
    intro E k d
    have m : responses Q P R E ∈ more := mem_range.mpr ⟨⟨E,k⟩,rfl⟩
    obtain ⟨r,rh,g⟩ := gen.meet _ (mem_union.mpr (.inr (mem_union.mpr (.inr m))))
      (response_dense a u.order k d)
    obtain ⟨_,x,hx,y,hy,t,i⟩ := mem_sep.mp g
    exact ⟨x,hx,y,ug.upward _ rh _ hy t,i⟩
  intro b A S t h
  have k := v.prefix_generic h
  refine ⟨k.nonempty,k.cond,k.upward,k.directed,?_⟩
  intro E he d
  have mem : liftDense P R E ∈ family := mem_range.mpr ⟨⟨E,he⟩,rfl⟩
  obtain ⟨r,rh,l⟩ := gen.meet _ (mem_union.mpr (.inr (mem_union.mpr (.inl mem)))) (lifts u.order h.proj d)
  obtain ⟨a,ha,le⟩ := (mem_sep.mp l).2
  exact ⟨a,mem_inter.mpr ⟨ug.upward _ rh _ (h.proj.sub (d.1 _ ha)) le,d.1 _ ha⟩,ha⟩

end
end CanonicalContinuum.Reuse
