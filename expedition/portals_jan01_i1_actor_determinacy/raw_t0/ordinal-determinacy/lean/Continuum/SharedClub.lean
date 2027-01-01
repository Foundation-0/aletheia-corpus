import Continuum.BoundGrounds
namespace CanonicalContinuum.Obstruction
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
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}


/-- The intersection need not itself satisfy any theory. -/
def core (V J : Z) := V.sep fun x => ∀ p ∈ J, Entry V p x

theorem core_iff : x ∈ core V J ↔ x ∈ V ∧
    ∀ p ∈ J, Pass V p → x ∈ candidate V p := by
  rw [core,mem_sep]
  refine and_congr_right fun h => ⟨fun t p i a =>
    mem_sep.mpr ⟨h,(t p i).resolve_left (not_not.mpr a)⟩,?_⟩
  intro t p i
  by_cases a : Pass V p
  · exact .inr (mem_sep.mp (t _ i a)).2
  exact .inl a

structure Pool (V J : Z) (μ : UniversalDet.Ord) : Prop where
  model : ModelsZFC V
  mem : J ∈ V
  big : Omega.Big V μ
  size : Lists V μ.toZFSet J
  width : ∀ p ∈ J, Pass V p → Minor (candidate V p) V μ

theorem pool (m : ModelsZFC V) (j : J ∈ V) (n : J.Nonempty) : ∃ μ, Pool V J μ := by
  obtain ⟨α,a,f⟩ := bound_grounds m.1 j
  obtain ⟨δ,d⟩ := Collapse.size_exists m j n
  have l := max_mem (max_mem a d.mem) m.1.omega_mem
  obtain ⟨μ,r⟩ := next_exists m.1 l
  obtain ⟨o,k⟩ := max_lt_iff.mp (r.above m.1 l)
  obtain ⟨u,v⟩ := max_lt_iff.mp o
  exact ⟨μ,m,j,⟨r.initial m.1 l,k,r.regular m.1 l (le_max_right _ _) (history m l)⟩,
    d.cover.adjust (sub v.le) (fun _ i => i),f _ u⟩

theorem Pool.covers (d : Pool V J μ) (k : Λ ∈ V) (n : (Λ).Nonempty)
    (h : F ∈ V) (f : IsFunc Λ Λ F) :
    ∃ H ∈ core V J, F ⊆ H ∧ ∀ i ∈ Λ, Lists V μ.toZFSet (slot Λ H i) := by
  have m := d.model
  have l := d.big
  have a := partial_thin m.1 l.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
    k k n h f.1 (isFunc_unique f)
  obtain ⟨H,t,u,w⟩ := common m l k k n (Φ := Enumerates) (fun i j => enumerates_code i j) d.mem d.size a
  obtain ⟨⟨_,r⟩,e⟩ := (thin_iff m.1 l.card.1 k k n).mp t
  refine ⟨H,core_iff.mpr ⟨r,?_⟩,u,e⟩
  intro p i b
  have y := d.width p i b
  have j := y.ground.ordinal k
  generalize eq : candidate V p = M at y j ⊢
  have z (x) (a : x ∈ V) : Enumerates V p x ↔ x ∈ M := by
    rw [← eq,candidate,mem_sep,and_iff_right a]
  obtain ⟨v,P,R,G,o,g,rfl,s⟩ := y
  exact from_ground v o g l s j j n i z t w

theorem Pool.club (d : Pool V J μ) (b : Omega.Big V κ) (l : μ < κ)
    (h : C ∈ V) (c : Omega.Closed Λ C) :
    ∃ D ∈ core V J, Omega.Closed Λ D ∧ D ⊆ C := by
  have v := d.model
  have k := b.card.1
  have a := regular_tall v b
  have co (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ ahead Λ C := by
    obtain ⟨y,j,u⟩ := c.2.1 x i
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,u⟩⟩
  obtain ⟨F,f',fn,s'⟩ := Omega.select v k k (ahead_mem v.1 k h) co
  obtain ⟨H,h',p,q⟩ := d.covers k ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩ f' fn
  obtain ⟨r,w⟩ := core_iff.mp h'
  have g := above_mem v.1 k r
  have u : cluster Λ (above Λ H) ∈ core V J := by
    refine core_iff.mpr ⟨cluster_mem v.1 k g,?_⟩
    intro t i j
    have y := d.width _ i j
    have z := y.ground.ordinal k
    exact cluster_mem y.1.1 z (above_mem y.1.1 z (w _ i j))
  have next (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ above Λ H := by
    have z := slot_mem v.1 k r (v.1.trans _ k i)
    have t := (lists_iff v.1 d.big.card.1 z).mp (q _ i)
    obtain ⟨y,j,t⟩ := a.bound _ z sep_subset (higher t (Order.succ_le_iff.mpr l))
    obtain ⟨a₀,b₀,d₀⟩ := (isFunc_iff.mp fn).2.2 _ i
    have w := t (mem_sep.mpr ⟨b₀,p d₀⟩)
    have z' := (a.ord.mem j).mem_trans (pair_filterPairs.mp (s' d₀)).2.1 w
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,z',
      fun _ a b => t (mem_sep.mpr ⟨a,b⟩)⟩⟩
  refine ⟨_,u,a.club v g next (fun _ _ _ _ w => (pair_filterPairs.mp w).2.1),?_⟩
  intro y y'
  obtain ⟨j,b',d'⟩ := mem_sep.mp y'
  apply c.2.2 y j b'
  intro x i
  obtain ⟨y₀,y₁,z,z',t,w⟩ := d' _ i
  obtain ⟨s,s₁,s₂⟩ := (isFunc_iff.mp fn).2.2 _ (a.ord.mem_trans y₁ j)
  have b₀ := (pair_filterPairs.mp (s' s₂)).2
  have q' := (a.ord.mem j).mem_trans ((pair_filterPairs.mp w).2.2 _ s₁ (p s₂)) z'
  exact ⟨s,q',((a.ord.mem j).mem q').mem_trans t b₀.1,b₀.2⟩

end
end CanonicalContinuum.Obstruction
