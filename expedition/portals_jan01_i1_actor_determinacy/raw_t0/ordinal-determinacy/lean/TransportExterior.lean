import SieveInventory
import TransportHigh

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Descriptive Foundations ExteriorHigh
variable {K : Z} {χ : Ord}

theorem tree_pair (m : ModelsZF W) (hx : X ∈ W) (h : AtBound W X A χ) :
    ∃ Y Z T H, Sieve.ordinal (Sieve.inside W) Y ∧ Sieve.ordinal (Sieve.inside W) Z ∧
      Sieve.tree (Sieve.inside W) X Y T ∧ Sieve.tree (Sieve.inside W) X Z H ∧
      (∀ x, Sieve.isPlay (Sieve.inside W) X x →
        (Sieve.projectsTree (Sieve.inside W) Y T x ↔ x ∈ A) ∧
        (Sieve.projectsTree (Sieve.inside W) Z H x ↔ x ∉ A)) ∧
      Forced W χ.toZFSet X Y Z T H := by
  obtain ⟨γ,ν,hy,hz,t,ht,r,f⟩ := h
  refine ⟨_,_,_,_,ord_iff.mpr ⟨hy,isOrdinal_toZFSet _⟩,ord_iff.mpr ⟨hz,isOrdinal_toZFSet _⟩,
    tree_in m hx hy ht.1,tree_in m hx hz ht.2,?_,f⟩
  intro x p
  obtain ⟨hw,u,rfl⟩ := (play_iff m).mp p
  exact ⟨(path_iff m hx hy t.positive u).trans (r u hw).1,
    (path_iff m hx hz t.negative u).trans (r u hw).2⟩

theorem exterior (m : ModelsZFC W) (u : UnboundedSupercompacts W)
    (hx : X ∈ (Berkeley.N W).carrier) (ha : A ∈ (Berkeley.N W).carrier)
    (g : Sieve.game (Sieve.inside W) X A) :
    Absolute W X A ∧ Sieve.determined (Sieve.inside W) X A := by
  obtain ⟨h,ne,_,p⟩ := (game_iff m.1).mp g
  obtain ⟨t,v⟩ := external_i_ii m u hx ne (A := A) ⟨ha,p⟩
  exact ⟨t,ordinaryWinner m.1 h v⟩


end
end SieveTransport
