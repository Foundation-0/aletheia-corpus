import Continuum.ImageHeight
namespace CanonicalContinuum.Stationary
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


theorem ranks_onto (m : ModelsZFC M) (l : Omega.Big M κ)
    (a' : X ∈ M) (s' : X ⊆ Λ) (u : Omega.Unbounded Λ X)
    (v : Index M M X Λ f₁) (w : Sorted X Λ (graphOn X f₁)) :
    ∀ y ∈ Λ, ∃ i ∈ X, f₁ i = y := by
  intro y y'
  by_contra bad
  have t (i) (p : i ∈ X) : f₁ i ∈ y := by
    have o := isOrdinal_toZFSet κ
    have a := v.into _ p
    rcases (o.mem a).mem_trichotomous (o.mem y') with r|r|r
    · exact r
    · exact (bad ⟨_,p,r⟩).elim
    obtain ⟨j,k,_,q⟩ := (w.2 _ p _ a (pair_graphOn.mpr ⟨p,rfl⟩) _ y').mp r
    exact (bad ⟨_,k,(pair_graphOn.mp q).2.symm⟩).elim
  have g : IsFunc X y (graphOn X f₁) := by
    refine ⟨?_,w.1.2⟩
    intro z p
    obtain ⟨i,q,rfl⟩ := mem_graphOn.mp p
    exact pair_mem_prod.mpr ⟨q,t _ q⟩
  have one : Collapse.One X (graphOn X f₁) := by
    intro i p j q z r b
    exact v.inj _ p _ q ((pair_graphOn.mp r).2.symm.trans (pair_graphOn.mp b).2)
  have yM := m.1.trans _ l.card.1 y'
  obtain ⟨F,h,r,c⟩ := Collapse.reverse_list m.1 a' yM v.source g one
  obtain ⟨α,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp y'
  have size := short_of_partial m.1 (small_ordinal m.1 l.card.1 b) yM a' h
    (fun _ _ _ _ _ _ j k => r j k) c
  obtain ⟨t,p,q⟩ := (regular_tall m l).bound _ a' s' size
  obtain ⟨i,i',a,z⟩ := u t p
  exact mem_irrefl _ (((isOrdinal_toZFSet κ).mem i').mem_trans (q z) a)

theorem same_ranks (o : D.IsOrdinal)
    (v : Index M M X K f₁) (w : Sorted X K (graphOn X f₁))
    (u : Index N N Y D f₂) (r : Sorted Y D (graphOn Y f₂))
    (s' : K ⊆ D) (e : K.IsOrdinal) (j : Z → Z)
    (f : ∀ x ∈ X, j x ∈ Y) (g : ∀ y ∈ Y, ∃ x ∈ X, j x = y)
    (p : ∀ x ∈ X, ∀ y ∈ X, j x ∈ j y ↔ x ∈ y) (h : i ∈ X) :
    f₂ (j i) = f₁ i := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    have a := v.into _ h
    have b := u.into _ (f _ h)
    ext z
    constructor
    · intro z'
      obtain ⟨y,y',t,q⟩ := (r.2 _ (f _ h) _ b (pair_graphOn.mpr ⟨f _ h,rfl⟩)
        _ (o.mem_trans z' b)).mp z'
      obtain ⟨x,x',rfl⟩ := g _ y'
      have k := (p _ x' _ h).mp t
      have r' := (pair_graphOn.mp q).2.trans (ih _ k x')
      rw [r']
      exact (w.2 _ h _ a (pair_graphOn.mpr ⟨h,rfl⟩) _ (v.into _ x')).mpr
        ⟨_,x',k,pair_graphOn.mpr ⟨x',rfl⟩⟩
    intro z'
    have k := e.mem_trans z' a
    obtain ⟨x,x',t,q⟩ := (w.2 _ h _ a (pair_graphOn.mpr ⟨h,rfl⟩) _ k).mp z'
    exact (r.2 _ (f _ h) _ b (pair_graphOn.mpr ⟨f _ h,rfl⟩) _ (s' k)).mpr
      ⟨_,f _ x',(p _ x' _ h).mpr t,pair_graphOn.mpr
        ⟨f _ x',(pair_graphOn.mp q).2.trans (ih _ t x').symm⟩⟩

end
end CanonicalContinuum.Stationary
