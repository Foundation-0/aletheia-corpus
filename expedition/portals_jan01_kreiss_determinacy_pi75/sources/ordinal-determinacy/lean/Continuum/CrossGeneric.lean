import Continuum.SharedHull
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor

theorem across_generic (u : Presented s₀ U D G P R) (count : (U : Set Z).Countable) (Q : Z) :
    ∃ H, Forcing.Generic U P R H ∧ Across s₀ D P R Q H := by
  let W := extension D Q
  have cw : (W : Set Z).Countable :=
    extension_countable (count.mono (fun _ h => u.trans _ u.ground h)) Q
  let family := ZFSet.range (fun z : W => liftDense P R z.val)
  have cnt : ((U ∪ family : Z) : Set Z).Countable := by
    apply (count.union (cw.image (liftDense P R))).mono
    intro E h
    rcases mem_union.mp h with k|k
    · exact Or.inl k
    obtain ⟨e,rfl⟩ := mem_range.mp k
    exact Or.inr ⟨e.val,e.property,rfl⟩
  obtain ⟨p,hp⟩ := u.generic.nonempty
  obtain ⟨H,gen,_⟩ := Forcing.through cnt ⟨_,mem_union.mpr (.inl u.ground)⟩
    (C := fun p => p ∈ P) (le := relates R) (fun _ h => u.trans _ u.order.conditions h)
    u.order.refl (fun a b c _ _ _ => u.order.trans a b c) (u.generic.cond _ hp)
  have ug := generic_restrict (show U ⊆ U ∪ family from fun _ h => mem_union.mpr (.inl h)) gen
  have v : Presented s₀ U D H P R := { u with generic := ug }
  refine ⟨H,ug,?_⟩
  intro b A S t h
  have k := v.prefix_generic h
  refine ⟨k.nonempty,k.cond,k.upward,k.directed,?_⟩
  intro E he d
  have mem : liftDense P R E ∈ family := mem_range.mpr ⟨⟨E,he⟩,rfl⟩
  obtain ⟨r,rh,l⟩ := gen.meet _ (mem_union.mpr (.inr mem)) (lifts u.order h.proj d)
  obtain ⟨a,ha,le⟩ := (mem_sep.mp l).2
  exact ⟨a,mem_inter.mpr ⟨ug.upward _ rh _ (h.proj.sub (d.1 _ ha)) le,d.1 _ ha⟩,ha⟩

theorem across_reverse (u : Presented s₀ U D G P R) (v : Presented s₁ U D H P₂ R₂)
    (c : CofinalCuts s₀ D G P R) (d : CofinalCuts s₁ D H P₂ R₂)
    (count : (U : Set Z).Countable) (across : Across s₁ D P₂ R₂ G H) :
    Across s₀ D P R H G := by
  intro b A S t h
  have k := u.prefix_generic h
  refine ⟨k.nonempty,k.cond,k.upward,k.directed,?_⟩
  intro E he dense
  obtain ⟨_,B,T,_,r,mem⟩ := bounded_name v d he
  have cnt : (D : Set Z).Countable := count.mono (fun _ j => u.trans _ u.ground j)
  have gen := Successor.swap ⟨u.union.model,h.base⟩ ⟨u.union.model,r.base⟩ r.top cnt k
    (generic_restrict (prefix_in u c h) (across _ _ _ _ r))
  exact gen.meet _ mem dense
end
end CanonicalContinuum.Long
