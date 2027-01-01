import Standard.Proposition
import Foundations.Extendible
import Foundations.SupercompactCut
import Foundations.CardinalTransfer

namespace UniversalDet.Standard
noncomputable section
open ZFSet Order Limit Foundations Search.Code.Listing
variable {M : Z} {α θ δ η ζ : Ord} {j : Z → Z}

def internalRank (M : Z) (η : Ord) := actual (rankIn M η) (fun _ => False)

def InternalMap (M : Z) (η ζ : Ord) (j : Z → Z) :=
  graphOn (rankIn M η) j ∈ M ∧ Embeds (internalRank M η) (internalRank M ζ) j

def Extendible (M : Z) (δ : Ord) :=
  Ordinal.omega0 < δ ∧ CardinalIn M δ ∧ ∀ η > δ, η.toZFSet ∈ M →
    ∃ ζ > η, ζ.toZFSet ∈ M ∧ ∃ j, InternalMap M η ζ j ∧
      CriticalAt j δ ∧ η < up j δ ∧ up j δ < ζ

def SmallEmbedding (M : Z) (δ : Ord) :=
  Ordinal.omega0 < δ ∧ CardinalIn M δ ∧
  ∀ η > δ, η.toZFSet ∈ M → ∀ a ∈ rankIn M η,
    ∃ θ < δ, ∃ α < θ, ∃ b ∈ rankIn M θ, ∃ j,
      InternalMap M (θ+1) (η+1) j ∧ CriticalAt j α ∧ j α.toZFSet = δ.toZFSet ∧
      j θ.toZFSet = η.toZFSet ∧ j b = a ∧ Ordinal.omega0 < α ∧ IsSuccLimit α

theorem extendible_iff (m : ModelsZF M) : Extendible M δ ↔ ExtendibleIn M δ := by
  constructor
  · rintro ⟨a,c,h⟩
    refine ⟨a,c,?_⟩
    intro η l y
    obtain ⟨ζ,_,t,j,⟨g,u⟩,q,b,_⟩ := h η l y
    have e := actual_embedding.mp u
    exact ⟨ζ,j,t,g,e,(moved_iff e (rankIn_trans m.trans _) (rankIn_trans m.trans _)
      (Magidor.ranked c.1 l) l).mpr ⟨q,b⟩⟩
  rintro ⟨a,c,h⟩
  refine ⟨a,c,?_⟩
  intro η l y
  obtain ⟨ζ,j,t,g,e,p⟩ := h η l y
  have r := Magidor.ranked c.1 l
  have q := (moved_iff e (rankIn_trans m.trans _) (rankIn_trans m.trans _) r l).mp p
  have k := (rankIn_iff.mp (e.maps r)).2
  exact ⟨ζ,q.2.trans k,t,j,⟨g,actual_embedding.mpr e⟩,q.1,q.2,k⟩

theorem top_image (m : ModelsZF M) (ht : θ.toZFSet ∈ M) (hy : η.toZFSet ∈ M)
    (e : Elementary (fun _ => False) (rankIn M (θ+1)) (rankIn M (η+1)) j) :
    j θ.toZFSet = η.toZFSet := by
  have u := rankIn_trans m.trans (θ+1)
  have v := rankIn_trans m.trans (η+1)
  have t := Magidor.ranked ht (lt_succ θ)
  have y := Magidor.ranked hy (lt_succ η)
  have p : Expressible (fun W (r : Fin 1 → Z) =>
      ∀ z ∈ W, OrdinalTest z → z = r 0 ∨ z ∈ r 0) := by
    unfold OrdinalTest
    firstOrder
  have q : ∀ z ∈ rankIn M (η+1), OrdinalTest z → z = j θ.toZFSet ∨ z ∈ j θ.toZFSet := by
    apply (p.transfer e u v (fun _ => θ.toZFSet) (fun _ => t)).mp
    intro z hz o
    have eq := (ordinal_iff.mp o).toZFSet_rank_eq
    change z = θ.toZFSet ∨ z ∈ θ.toZFSet
    rcases (le_of_lt_succ (rankIn_iff.mp hz).2).eq_or_lt with h|h
    · left; exact eq.symm.trans (congrArg _ h)
    right
    exact eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  rcases q _ y (ordinal_iff.mpr (isOrdinal_toZFSet _)) with h|h
  · exact h.symm
  have high := (Ordinal.rank_toZFSet _).symm.trans_lt (rank_lt_of_mem h)
  exact (high.not_ge (le_of_lt_succ (rankIn_iff.mp (e.maps t)).2)).elim

theorem small_iff (m : ModelsZF M) : SmallEmbedding M δ ↔ SupercompactIn M δ := by
  constructor
  · rintro ⟨w,c,h⟩
    refine ⟨w,c,?_⟩
    intro η l y a ha
    obtain ⟨θ,d,α,t,b,r,j,⟨g,k⟩,q,s,_,p,_⟩ := h η l y a ha
    exact ⟨θ,d,α,t,b,r,j,g,actual_embedding.mp k,q.1,s,p⟩
  rintro ⟨w,c,h⟩
  refine ⟨w,c,?_⟩
  intro η l y a ha
  obtain ⟨θ,d,α,t,b,r,j,g,e,f,s,p⟩ := h η l y a ha
  have ht := m.trans _ c.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr d)
  have u := rankIn_trans m.trans (θ+1)
  have v := rankIn_trans m.trans (η+1)
  have x := Magidor.ranked (m.trans _ ht (Ordinal.toZFSet_mem_toZFSet_iff.mpr t))
    (t.trans (lt_succ θ))
  have past : MovesPast j α θ := ⟨f,by rw [s];exact Ordinal.toZFSet_mem_toZFSet_iff.mpr d⟩
  have q := critical e u v x t past
  exact ⟨θ,d,α,t,b,r,j,⟨g,actual_embedding.mpr e⟩,
    ((moved_iff e u v x t).mp past).1,s,top_image m ht y e,p,q.2,q.1⟩

end
end UniversalDet.Standard
