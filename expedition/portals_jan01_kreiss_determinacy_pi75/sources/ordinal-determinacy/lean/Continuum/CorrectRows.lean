import Continuum.Prediction
namespace CanonicalContinuum.Recovery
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

def Correct (K R P X i y : Z) := ∀ x ∈ K, pair i x ∈ R →
  (pair (pair i x) y ∈ P ↔ x ∈ X)

theorem code_row (m : ModelsZFC M) (l : Π₀ ∈ M) (v : Next M ρ δ)
    (a : δ ≤ κ) (h : slot Λ R i ∈ M) (u : Lists M Π₀ (slot Λ R i))
    (p : Dictionary M T δ.toZFSet U) (b : X ∈ M) (j : i ∈ J) :
    ∃ y ∈ T, Correct Λ R (predictions M J Λ T δ.toZFSet R U) X i y := by
  have w : slot Λ R i ⊆ Λ := sep_subset
  obtain ⟨f,z,s⟩ := sorted_index m.1 l v m (fun _ x => x) h w u
  have e := wider s (isOrdinal_toZFSet δ) (sub a)
  let F := graphOn (slot Λ R i) f
  let Y := δ.toZFSet.sep fun t => ∃ x ∈ X, pair x t ∈ F
  have c : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ x ∈ r (some 0), pair x (r none) ∈ r (some 1)) := by firstOrder
  have y' : Y ∈ M := c.sep m.1 v.mem ![X,F] (by intro i; fin_cases i; exact b; exact z.source)
  obtain ⟨y,t,r⟩ := p _ y' (show Y ⊆ δ.toZFSet from sep_subset)
  refine ⟨y,t,?_⟩
  intro x x' q
  have d : x ∈ slot Λ R i := mem_sep.mpr ⟨x',q⟩
  rw [prediction_iff j x' t]
  constructor
  · rintro ⟨w,w',s',u'⟩
    have g := ((index_value m h e).mp s').2
    have i' : w ∈ Y := r ▸ (mem_sep.mpr ⟨w',u'⟩ : w ∈ slot δ.toZFSet U y)
    obtain ⟨_,x₁,x₂,x₃⟩ := mem_sep.mp i'
    obtain ⟨o,o'⟩ := pair_graphOn.mp x₃
    exact z.inj _ o _ d (o'.symm.trans g) ▸ x₂
  intro q'
  have v' := z.into _ d
  have i' : f x ∈ Y := mem_sep.mpr ⟨v',x,q',pair_graphOn.mpr ⟨d,rfl⟩⟩
  rw [← r] at i'
  exact ⟨f x,v',(index_value m h e).mpr ⟨d,rfl⟩,(mem_sep.mp i').2⟩

def rightRows (J K T R P X : Z) := filterPairs (prod J T) (Correct K R P X)

theorem right_mem (m : ModelsZF M) (j : J ∈ M) (k : K ∈ M) (t : T ∈ M)
    (r : R ∈ M) (p : P ∈ M) (b : X ∈ M) : rightRows J K T R P X ∈ M := by
  let w := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
    Correct (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (some none)) (v none)) := by
    unfold Correct; firstOrder; apply Limit.pair_link
  have l : InModel M ![K,R,P,X] := by intro i; fin_cases i; exact k; exact r; exact p; exact b
  have z := m.product j t
  obtain ⟨φ,c⟩ := e
  apply m.filter z _ _ l φ
  exact fun _ x _ y _ u => c _ m.trans (fun _ => False) _ (((l.cons (m.trans _ z u)).cons x).cons y)

structure Choices (M I J K T R P X H : Z) : Prop where
  small : ∀ i ∈ J, Lists M I (slot T H i)
  correct : ∀ i ∈ J, ∃ y ∈ T, pair i y ∈ H ∧ Correct K R P X i y

theorem Aligned.choices (c : Aligned M N I) (s : Σ₀ ∈ M) (k : K ∈ M) (t : A₀ ∈ M)
    (r : R ∈ M) (p : P ∈ M) (b : X ∈ M)
    (w : ∀ i ∈ Σ₀, ∃ y ∈ A₀, Correct K R P X i y) :
    ∃ H ∈ M, H ∈ N ∧ Choices M I Σ₀ K A₀ R P X H := by
  have o : ∀ i ∈ Σ₀, ∃ y ∈ A₀, pair i y ∈ rightRows Σ₀ K A₀ R P X := by
    intro i i'
    obtain ⟨y,y',h⟩ := w _ i'
    exact ⟨y,y',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i',y'⟩,h⟩⟩
  obtain ⟨F,f,v,z⟩ := Omega.select c.left s t (right_mem c.left.1 s k t r p b) o
  obtain ⟨H,h,u,j,l⟩ := c.table s t f (isFunc_unique v)
  refine ⟨H,h,u,l,?_⟩
  intro i i'
  obtain ⟨y,y',q⟩ := (isFunc_iff.mp v).2.2 _ i'
  exact ⟨y,y',j _ i' _ y' q,(pair_filterPairs.mp (z q)).2⟩

end
end CanonicalContinuum.Recovery
