import Continuum.OwnPoints
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

namespace CofIndex
variable (d : CofIndex M K I)
include d

theorem unbounded (f : CofMap M K I F) (a : z ∈ K) :
    ∃ i ∈ I, ∃ x ∈ K, Point K F i x ∧ z ∈ x := by
  by_contra g
  apply f.high _ a
  intro j v y b p
  obtain ⟨i,c,w⟩ := d.noLast.2 _ v
  obtain ⟨x,h,q⟩ := d.point f c
  have u := q.1 _ w _ b p
  rcases (d.ord.mem h).mem_trichotomous (d.ord.mem a) with l|l|l
  · exact (d.ord.mem a).mem_trans u l
  · rwa [← l]
  exact (g ⟨_,c,_,h,q,l⟩).elim

theorem initial (f : CofMap M K I F) (a : z ∈ K) :
    SmallAt M K (points K I F ∩ z) := by
  obtain ⟨i,b,x,c,q,u⟩ := d.unbounded f a
  have t : points K I F ∩ z ∈ M := d.model.intersection (d.points_in f)
    (d.model.trans _ d.alpha a)
  apply (d.below _ b).transfer d.model d.alpha (d.model.trans _ d.inside b) t (d.line_in f)
  · intro j y v p r
    obtain ⟨e,h⟩ := pair_filterPairs.mp p
    obtain ⟨g,l⟩ := pair_filterPairs.mp r
    have yk := (pair_mem_prod.mp e).2
    have vk := (pair_mem_prod.mp g).2
    exact ZFSet.ext fun _ => ⟨fun t => d.point_mono yk vk h l (fun _ v => v) t,
      fun t => d.point_mono vk yk l h (fun _ v => v) t⟩
  intro y p
  obtain ⟨e,r⟩ := mem_inter.mp p
  obtain ⟨h,j,g,v⟩ := mem_sep.mp e
  refine ⟨j,?_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨g,h⟩,v⟩⟩
  rcases (d.ordinal.mem b).mem_trichotomous (d.ordinal.mem g) with l|l|l
  · exact (mem_irrefl _ (d.point_mono c h q v ((d.ordinal.mem g).isTransitive _ l)
      ((d.ord.mem c).mem_trans r u))).elim
  · subst j
    exact (mem_irrefl _ (d.point_mono c h q v (fun _ e => e) ((d.ord.mem c).mem_trans r u))).elim
  exact l

theorem closed (f : CofMap M K I F) (a : z ∈ K)
    (c : ∀ x ∈ z, ∃ y ∈ z, x ∈ y ∧ y ∈ points K I F) : z ∈ points K I F := by
  obtain ⟨j,h,b,k,p,q⟩ := d.unbounded f a
  obtain ⟨i,⟨v,x,l,w,u⟩,r⟩ := mem_wf.has_min
    {i | i ∈ I ∧ ∃ x ∈ K, Point K F i x ∧ z ⊆ x}
    ⟨j,h,b,k,p,(d.ord.mem k).isTransitive _ q⟩
  rcases ((d.ord.mem a).subset_iff_eq_or_mem (d.ord.mem l)).mp u with g|g
  · exact mem_sep.mpr ⟨a,_,v,g.symm ▸ w⟩
  exfalso
  apply w.2 _ g
  intro t t₀ y y₀ e
  have t₁ := d.ordinal.isTransitive _ v t₀
  obtain ⟨s,s₀,s₁⟩ := d.point f t₁
  have sz : s ∈ z := by
    rcases (d.ord.mem s₀).mem_trichotomous (d.ord.mem a) with o|o|o
    · exact o
    · exact (r _ ⟨t₁,_,s₀,s₁,fun _ h => o.symm ▸ h⟩ t₀).elim
    exact (r _ ⟨t₁,_,s₀,s₁,(d.ord.mem s₀).isTransitive _ o⟩ t₀).elim
  obtain ⟨d',d₀,d₁,d₂⟩ := c _ sz
  obtain ⟨d₃,m,m₀,m₁⟩ := mem_sep.mp d₂
  have j₀ : t ∈ m := by
    rcases (d.ordinal.mem m₀).mem_trichotomous (d.ordinal.mem t₁) with o|o|o
    · exact (mem_irrefl _ (d.point_mono d₃ s₀ m₁ s₁ ((d.ordinal.mem t₁).isTransitive _ o) d₁)).elim
    · subst m
      exact (mem_irrefl _ (d.point_mono d₃ s₀ m₁ s₁ (fun _ h => h) d₁)).elim
    exact o
  exact (d.ord.mem a).mem_trans (m₁.1 _ j₀ _ y₀ e) d₀

end CofIndex

end
end CanonicalContinuum.OwnMoves
