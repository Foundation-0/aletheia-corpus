import Continuum.ColorRanks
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


def readRanks (K D T L H : Z) := filterPairs (prod K D) fun a b =>
  ∃ y ∈ T, pair y a ∈ L ∧ pair y b ∈ H

theorem read_mem (n : ModelsZF N) (k : K ∈ N) (d : D ∈ N) (t : T ∈ N)
    (l : L ∈ N) (h : H ∈ N) : readRanks K D T L H ∈ N := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    ∃ y ∈ v (w 0), pair y (v (some none)) ∈ v (w 1) ∧ pair y (v none) ∈ v (w 2)) := by
    firstOrder
  have u : InModel N ![T,L,H] := by intro i; fin_cases i; exact t; exact l; exact h
  have p := n.product k d
  obtain ⟨φ,c⟩ := e
  apply n.filter p _ _ u φ
  exact fun _ x _ y _ r => c _ n.trans (fun _ => False) _ (((u.cons (n.trans _ p r)).cons x).cons y)

theorem sorted_in (n : ModelsZFC N) (x' : X ∈ N) (s' : X ⊆ D) (o : D.IsOrdinal) :
    ∃ f, Index N N X D f ∧ Sorted X D (graphOn X f) := by
  rw [← o.toZFSet_rank_eq] at s' ⊢
  exact sorted n x' s'

theorem rank_graph (d : Images M N γ η θ ζ f₁) (n : ModelsZFC N)
    (k : Λ ∈ M₀) (x' : X ∈ M₀) (v : X ⊆ Λ) (z : f₁ X ∈ N)
    (u : Index M M X Λ f₂) (w : Sorted X Λ (graphOn X f₂)) :
    f₁ (graphOn X f₂) ∈ N := by
  have a := d.source.1
  have b := d.target
  have t := (full_rank d.model.1 a).closed (a.product x' k) u.source w.1.1
  have e : Expressible (fun _ (r : Fin 3 → Z) => (∀ x ∈ r 0, x ∈ r 1) ∧
      Sorted (r 0) (r 1) (r 2)) := by unfold Sorted; firstOrder
  have m : InModel M₀ ![X,Λ,graphOn X f₂] := by intro i; fin_cases i; exact x'; exact k; exact t
  have g : (∀ x ∈ f₁ X, x ∈ f₁ Λ) ∧ Sorted (f₁ X) (f₁ Λ) (f₁ (graphOn X f₂)) :=
    (e.transfer d.elem a.trans b.trans _ m).mp ⟨fun _ j => v j,w⟩
  have o := maps_ordinal d.elem a.trans b.trans k (isOrdinal_toZFSet _)
  obtain ⟨_,p,q⟩ := sorted_in n z (fun _ h => g.1 _ h) o
  rw [sorted_unique o g.2 q]
  exact p.source

theorem read_image (d : Images M N γ η θ ζ f₁) (n : ModelsZFC N)
    (l : Omega.Big M κ) (ht : κ < θ) (h : γ < κ) (k' : Λ ∈ N) (d' : f₁ Λ ∈ N)
    (x' : X ∈ M) (v : X ⊆ Λ) (u : Omega.Unbounded Λ X) (z : f₁ X ∈ N)
    (t : T ∈ N) (p : ∀ y, y ∈ T ↔ ∃ x ∈ X, f₁ x = y) : graphOn Λ f₁ ∈ N := by
  have m := d.model
  have k := ranked l.card.1 ht
  have a := d.source.1
  have b := d.target
  have o := maps_ordinal d.elem a.trans b.trans k (isOrdinal_toZFSet _)
  have lower := o.isTransitive _ (image_above d k h)
  have i (x) (w : x ∈ Λ) := a.trans _ k w
  have y (x) (w : x ∈ Λ) := (d.elem.mem (i _ w) k).mp w
  have r : T ⊆ f₁ Λ := by
    intro j q
    obtain ⟨x,w,rfl⟩ := (p _).mp q
    exact y _ (v w)
  obtain ⟨g,j,q⟩ := sorted m x' v
  obtain ⟨f,s,e⟩ := sorted_in n t r o
  have c := (full_rank m.1 a).closed k x' v
  have b' := rank_graph d n k c v z j q
  have h' := (full_rank m.1 a).closed (a.product c k) j.source q.1.1
  have entry (x) (w : x ∈ X) := d.elem.entry a.trans b.trans h'
    (pair_graphOn.mpr (show x ∈ X ∧ g x = g x from ⟨w,rfl⟩))
  have fun' : IsFunc (f₁ X) (f₁ Λ) (f₁ (graphOn X g)) := by
    have code : Expressible (fun _ (r : Fin 3 → Z) => IsFunc (r 0) (r 1) (r 2)) := by firstOrder
    have vec : InModel M₀ ![X,Λ,graphOn X g] := by intro l; fin_cases l; exact c; exact k; exact h'
    exact (code.transfer d.elem a.trans b.trans _ vec).mp q.1
  have jt (x) (w : x ∈ X) := (p _).mpr ⟨_,w,rfl⟩
  have eq (x) (w : x ∈ X) := same_ranks o j q s e lower (isOrdinal_toZFSet κ) f₁ jt
    (fun _ h => (p _).mp h) (fun _ h _ r => (d.elem.mem (i _ (v h)) (i _ (v r))).symm) w
  have id : graphOn Λ f₁ = readRanks Λ (f₁ Λ) T (graphOn T f) (f₁ (graphOn X g)) := by
    ext v'
    constructor
    · intro h
      obtain ⟨a',w,rfl⟩ := mem_graphOn.mp h
      obtain ⟨x,w',rfl⟩ := ranks_onto m l x' v u j q _ w
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,y _ w⟩,_,jt _ w',
        pair_graphOn.mpr ⟨jt _ w',(eq _ w').symm⟩,entry _ w'⟩
    intro h
    have sr : readRanks Λ (f₁ Λ) T (graphOn T f) (f₁ (graphOn X g)) ⊆ prod Λ (f₁ Λ) := by
      unfold readRanks filterPairs; exact sep_subset
    obtain ⟨a',w,b'',_,rfl⟩ := mem_prod.mp (sr h)
    obtain ⟨_,l',u',p',q'⟩ := pair_filterPairs.mp h
    obtain ⟨x,v',rfl⟩ := (p _).mp u'
    exact pair_graphOn.mpr ⟨w,(isFunc_unique fun' q' (entry _ v')).trans
      (congrArg f₁ ((pair_graphOn.mp p').2.trans (eq _ v')).symm)⟩
  rw [id]
  exact read_mem n.1 k' d' t s.source b'

end
end CanonicalContinuum.Stationary
