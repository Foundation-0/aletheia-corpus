import SieveInventory
import TransportReduction

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Expanded Iteration
variable {κ : Ord} {D : Z}

theorem standard_iff : Sieve.Standard (Sieve.inside W) ↔ W.IsTransitive :=
  ⟨fun h => tr_iff.mp h.1, fun h =>
    ⟨tr_iff.mpr h, InvImage.wf Subtype.val ZFSet.mem_wf, fun _ _ _ _ => ZFSet.ext⟩⟩

theorem defines_iff (s : D ⊆ W) :
    Sieve.definable (Sieve.inside W) (Sieve.inside D) A ↔ Named.Defines D W A := by
  refine ⟨defines,?_⟩
  rintro ⟨ha,n,p,v,hv,e⟩
  exact ⟨List.ofFn v,(ofFn_params v _).mpr hv,ha,
    (ofFn_params v _).mpr (fun i => s (hv i)),encode p (shift Fin.val),
    fun x hx => (in1 p v x).trans (e x hx)⟩

theorem regular_iff (m : ModelsZF W) (k : CardinalIn W κ) (big : Ordinal.omega0 ≤ κ) :
    Sieve.regular (Sieve.inside W) κ.toZFSet ↔ RegularBound W κ := by
  refine ⟨regular,?_⟩
  intro h i t f g
  obtain ⟨α,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  obtain ⟨hf,fn⟩ := maps_iff.mp g
  obtain ⟨β,r,b⟩ := h α lt f hf fn
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((k.limit m big).succ_lt r),?_⟩
  intro j z e
  have a := at_iff.mp e
  obtain ⟨u,v⟩ := pair_mem_prod.mp (fn.1 a)
  obtain ⟨γ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp v
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Order.lt_succ_of_le (Ordinal.toZFSet_subset_toZFSet_iff.mp (b _ u _ a)))

theorem rank_unique {M : Sieve.Region Z} (a : Sieve.cumulative M i X)
    (b : Sieve.cumulative M i Y) : X = Y := by
  obtain ⟨o,_,F,g,p,r⟩ := a
  obtain ⟨_,_,G,h,q,s⟩ := b
  have go (j x y : Z) (t : Sieve.leOrd j i) (e : Sieve.atGraph F j x)
      (f : Sieve.atGraph G j y) : x = y := by
    induction j using WellFounded.induction ZFSet.mem_wf generalizing x y with
    | h j ih =>
      have sub (l : Z) (d : l ∈ j) : Sieve.leOrd l i := by
        rcases t with rfl|u
        · exact Or.inr d
        · exact Or.inr (o.2.1 _ u _ d)
      ext z
      rw [r _ _ e z,s _ _ f z]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨l,t,d,v,u⟩
        obtain ⟨w,b,_⟩ := h.2.2 l (sub _ d)
        exact ⟨l,w,d,b,(ih l d t w (sub _ d) v b) ▸ u⟩
      · rintro ⟨l,t,d,v,u⟩
        obtain ⟨w,b,_⟩ := g.2.2 l (sub _ d)
        exact ⟨l,w,d,b,(ih l d w t (sub _ d) b v).symm ▸ u⟩
  exact go i X Y (Or.inl rfl) p q

theorem ranks_iff (m : ModelsZF W) :
    Sieve.cumulative (Sieve.inside W) κ.toZFSet X ↔ κ.toZFSet ∈ W ∧ X = rankIn W κ :=
  ⟨fun h => ⟨h.1.1,rank_unique h (ranks m h.1.1)⟩,by rintro ⟨h,rfl⟩; exact ranks m h⟩

theorem extendible_iff (m : ModelsZF W) :
    Sieve.extendible (Sieve.inside W) κ.toZFSet ↔ ExtendibleIn W κ := by
  refine ⟨?_,extendible m⟩
  rintro ⟨u,v⟩
  obtain ⟨b,c⟩ := (unct_iff m).mp u
  refine ⟨b,c,?_⟩
  intro η lt t
  obtain ⟨z,X,Y,F,a,hx,hy,e,f,g,j⟩ := v _ (ord_iff.mpr ⟨t,isOrdinal_toZFSet η⟩)
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨ζ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp hy.1).2
  obtain ⟨_,rfl⟩ := (ranks_iff m).mp hx
  obtain ⟨i,rfl⟩ := (ranks_iff m).mp hy
  obtain ⟨hf,fn⟩ := maps_iff.mp e.1
  have eq := function_eq fn
  rw [eq] at e f g hf
  exact ⟨ζ,ev F,i,hf,elementary_graph e,fun _ h =>
    (pair_graphOn.mp (at_iff.mp (f _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)))).2.symm,
    (pair_graphOn.mp (at_iff.mp g)).2 ▸ j⟩

theorem extenders_iff (m : ModelsZF W) :
    Sieve.extenders (Sieve.inside W) ↔ UnboundedExtendibles W := by
  refine ⟨?_,unbounded m⟩
  intro h α a
  obtain ⟨k,o,t,e⟩ := h _ (ord_iff.mpr ⟨a,isOrdinal_toZFSet α⟩)
  obtain ⟨κ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp (ord_iff.mp o).2
  exact ⟨κ,Ordinal.toZFSet_mem_toZFSet_iff.mp t,(extendible_iff m).mp e⟩

end
end SieveTransport
