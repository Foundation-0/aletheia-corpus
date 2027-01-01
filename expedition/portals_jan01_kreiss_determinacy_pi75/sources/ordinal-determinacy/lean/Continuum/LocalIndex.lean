import Continuum.TraceFamily
namespace CanonicalContinuum.Gap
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

/-- The ordinal index of each element is exactly the set of indices
of its predecessors in the domain. -/
def Sorted (X D F : Z) := IsFunc X D F ∧
  ∀ i ∈ X, ∀ a ∈ D, pair i a ∈ F →
    ∀ b ∈ D, b ∈ a ↔ ∃ j ∈ X, j ∈ i ∧ pair j b ∈ F

theorem sorted_unique (o : D.IsOrdinal) (h : Sorted X D F) (g : Sorted X D G) :
    F = G := by
  have same' (i) (i' : i ∈ X) (a b) (a' : pair i a ∈ F) (b' : pair i b ∈ G) : a = b := by
    induction i using ZFSet.inductionOn generalizing a b with
    | _ i ih =>
      have u := (pair_mem_prod.mp (h.1.1 a')).2
      have v := (pair_mem_prod.mp (g.1.1 b')).2
      ext x
      by_cases t' : x ∈ D
      · rw [h.2 _ i' _ u a' _ t',g.2 _ i' _ v b' _ t']
        constructor
        · rintro ⟨j,k',l,s'⟩
          obtain ⟨y,y',_⟩ := g.1.2 _ k'
          exact ⟨j,k',l,(ih _ l k' _ _ s' y').symm ▸ y'⟩
        rintro ⟨j,k',l,s'⟩
        obtain ⟨y,y',_⟩ := h.1.2 _ k'
        exact ⟨j,k',l,ih _ l k' _ _ y' s' ▸ y'⟩
      exact iff_of_false (fun j => t' (o.isTransitive _ u j)) (fun j => t' (o.isTransitive _ v j))
  ext z
  constructor
  · intro i'
    obtain ⟨i,u,x,_,rfl⟩ := mem_prod.mp (h.1.1 i')
    obtain ⟨y,j,_⟩ := g.1.2 _ u
    exact (same' _ u _ _ i' j).symm ▸ j
  intro i'
  obtain ⟨i,u,x,_,rfl⟩ := mem_prod.mp (g.1.1 i')
  obtain ⟨y,j,_⟩ := h.1.2 _ u
  exact same' _ u _ _ j i' ▸ j

theorem sorted_index (v : ModelsZF V) (l : Λ ∈ V) (r : Next V κ δ)
    (m : ModelsZFC M) (u : M ⊆ V)
    (a' : X ∈ M) (s' : X ⊆ α.toZFSet) (w : Lists V Λ X) :
    ∃ f, Index M M X δ.toZFSet f ∧ Sorted X δ.toZFSet (graphOn X f) := by
  obtain ⟨D,f,h⟩ := predecessors m a'
  have size : Lists V X D := by
    refine ⟨_,u h.graph,?_,?_⟩
    · exact fun {_ _ _} p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
    intro z z'
    obtain ⟨i,i',rfl⟩ := (h.range _).mp z'
    exact ⟨_,i',pair_graphOn.mpr ⟨i',rfl⟩⟩
  have size' := w.chain size v l (u a') (u h.target)
  have t' : D ⊆ δ.toZFSet := by
    rcases (order_type h s').mem_trichotomous (isOrdinal_toZFSet δ) with p|p|p
    · exact (isOrdinal_toZFSet δ).isTransitive _ p
    · exact fun _ i => p ▸ i
    exact (r.large (size'.adjust (fun _ i => i) ((order_type h s').isTransitive _ p))).elim
  have b (i) (i' : i ∈ X) : f i ∈ δ.toZFSet := t' ((h.range _).mpr ⟨_,i',rfl⟩)
  refine ⟨f,⟨h.graph,h.graph,b,fun _ i _ j => injective h s' i j⟩,⟨?_,?_⟩,?_⟩
  · intro z j
    obtain ⟨i,i',rfl⟩ := mem_graphOn.mp j
    exact pair_mem_prod.mpr ⟨i',b _ i'⟩
  · exact fun i i' => ⟨f i,pair_graphOn.mpr ⟨i',rfl⟩,fun _ j => (pair_graphOn.mp j).2⟩
  intro i i' a _ z y _
  rw [(pair_graphOn.mp z).2,h.members _ i']
  constructor
  · rintro ⟨j,j',p,rfl⟩
    exact ⟨j,j',(pair_filterPairs.mp p).2,pair_graphOn.mpr ⟨j',rfl⟩⟩
  rintro ⟨j,j',p,q⟩
  exact ⟨j,j',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i',j'⟩,p⟩,(pair_graphOn.mp q).2.symm⟩
end
end CanonicalContinuum.Gap
