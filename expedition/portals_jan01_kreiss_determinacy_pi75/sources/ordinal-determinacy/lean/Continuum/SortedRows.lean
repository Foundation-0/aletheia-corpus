import Continuum.Ulam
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

theorem below (a' : Lift.Collapse M X (precedes X) D f₁)
    (s' : X ⊆ Λ) (v : x ∈ X) : f₁ x ⊆ x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro y h
    obtain ⟨i,i',w,rfl⟩ := (a'.members _ v _).mp h
    have r := (pair_filterPairs.mp w).2
    have t := ih _ r i'
    have p := (order_type a' s').mem ((a'.range _).mpr ⟨_,i',rfl⟩)
    have o := (isOrdinal_toZFSet κ).mem (s' v)
    rcases p.mem_trichotomous (o.mem r) with j|j|j
    · exact o.isTransitive _ r j
    · exact j.symm ▸ r
    exact (mem_irrefl _ (t j)).elim

theorem sorted (m : ModelsZFC M) (h : X ∈ M) (s' : X ⊆ Λ) :
    ∃ f, Index M M X Λ f ∧ Sorted X Λ (graphOn X f) := by
  obtain ⟨D,f,a⟩ := predecessors m h
  have t (x) (v : x ∈ X) : f x ∈ Λ := by
    have p := (order_type a s').mem ((a.range _).mpr ⟨_,v,rfl⟩)
    have o := isOrdinal_toZFSet κ
    rcases p.mem_trichotomous (o.mem (s' v)) with j|j|j
    · exact o.isTransitive _ (s' v) j
    · exact j.symm ▸ s' v
    exact (mem_irrefl _ (below a s' v j)).elim
  refine ⟨f,⟨a.graph,a.graph,t,fun _ i _ j => injective a s' i j⟩,⟨?_,?_⟩,?_⟩
  · intro z r
    obtain ⟨i,j,rfl⟩ := mem_graphOn.mp r
    exact pair_mem_prod.mpr ⟨j,t _ j⟩
  · exact fun i j => ⟨f i,pair_graphOn.mpr ⟨j,rfl⟩,fun _ e => (pair_graphOn.mp e).2⟩
  intro i j y _ q z _
  rw [(pair_graphOn.mp q).2,a.members _ j]
  constructor
  · rintro ⟨b,v,p,rfl⟩
    exact ⟨b,v,(pair_filterPairs.mp p).2,pair_graphOn.mpr ⟨v,rfl⟩⟩
  rintro ⟨b,v,p,r⟩
  exact ⟨b,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,v⟩,p⟩,(pair_graphOn.mp r).2.symm⟩

def AtIndex (M K H a y i : Z) :=
  ∃ X ∈ M, ∃ F ∈ M, (∀ z ∈ X, z ∈ K) ∧ (∀ z ∈ K, z ∈ X ↔ pair a z ∈ H) ∧
    Sorted X K F ∧ pair y i ∈ F

theorem at_code (k h a y i : ι) :
    Expressible (fun M v => AtIndex M (v k) (v h) (v a) (v y) (v i)) := by
  unfold AtIndex Sorted; firstOrder

theorem at_iff (u : slot K H a ∈ M) : AtIndex M K H a y i ↔
    ∃ F ∈ M, Sorted (slot K H a) K F ∧ pair y i ∈ F := by
  constructor
  · rintro ⟨X,_,F,h,s',z,p,q⟩
    have e : X = slot K H a := by
      ext x
      exact ⟨fun t => mem_sep.mpr ⟨s' _ t,(z _ (s' _ t)).mp t⟩,
        fun t => (z _ (mem_sep.mp t).1).mpr (mem_sep.mp t).2⟩
    exact ⟨F,h,e ▸ p,q⟩
  rintro ⟨F,h,p,q⟩
  exact ⟨_,u,F,h,fun _ j => (mem_sep.mp j).1,fun _ j => mem_sep.trans (and_iff_right j),p,q⟩

theorem indexed_iff (m : ModelsZFC M) (k : Λ ∈ M) (h : H ∈ M) (u : a ∈ Λ)
    (_p : Index N N (slot Λ H a) Λ f₁) (q : Sorted (slot Λ H a) Λ (graphOn (slot Λ H a) f₁)) :
    AtIndex M Λ H a y i ↔ y ∈ slot Λ H a ∧ i = f₁ y := by
  have w := slot_mem m.1 k h (m.1.trans _ k u)
  obtain ⟨g,z,r⟩ := sorted m w (show slot Λ H a ⊆ Λ from sep_subset)
  rw [at_iff w,← pair_graphOn]
  constructor
  · rintro ⟨F,_,s,t⟩
    exact sorted_unique (isOrdinal_toZFSet κ) s q ▸ t
  exact fun t => ⟨_,z.source,r,sorted_unique (isOrdinal_toZFSet κ) q r ▸ t⟩
end
end CanonicalContinuum.Stationary
