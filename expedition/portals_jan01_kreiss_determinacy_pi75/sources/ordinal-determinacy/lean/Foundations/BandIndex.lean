import Foundations.BandCuts

/-! Collapse the cofinal family of cuts. Its order type contains
every ordinal of the given rank, by the internal bounded-image
property at a supercompact cardinal. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Comparison.Hull

theorem ordinal (m : ModelsZFC M) (sc : SupercompactIn M δ) : (model (cuts M B δ)).IsOrdinal := by
  apply (Iteration.ordinal_iff _).mpr
  intro u i v l
  refine ⟨transitive _ _ i l,?_⟩
  obtain ⟨X,x,rfl⟩ := mem_model.mp i
  obtain ⟨Y,y,k,rfl⟩ := mem_collapse.mp l
  intro w h
  obtain ⟨_,z,b,rfl⟩ := mem_collapse.mp h
  exact mem_collapse.mpr ⟨_,(part m sc x).model.1.trans _ y z,b,rfl⟩

def index (M B : Z) (δ : Ord) :=
  graphOn (model (cuts M B δ)) (uncollapse (cuts M B δ))

theorem index_mem (m : ModelsZFC M) (sc : SupercompactIn M δ) (b : B ∈ rankIn M δ) :
    index M B δ ∈ M := Hull.inverse m (cuts_mem m.1 sc b) (trace m.1 sc)

theorem index_unique : UniqueValues (index M B δ) :=
  fun {_ _ _} a b => (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm

theorem length (m : ModelsZFC M) (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ rankIn M δ) : δ ≤ (model (cuts M B δ)).rank := by
  by_contra! l
  have p := cuts_mem m.1 sc b
  have t := rankIn_iff.mpr ⟨(Hull.internal m p).1,l⟩
  apply outside m.1 u sc b
  apply Magidor.bounded_image m.1 sc t (index_mem m sc b) index_unique p
  intro y h
  exact ⟨(mem_sep.mp h).1,_,mem_model.mpr ⟨_,h,rfl⟩,pair_graphOn.mpr
    ⟨mem_model.mpr ⟨_,h,rfl⟩,(uncollapse_collapse (trace m.1 sc) h).symm⟩⟩

theorem reaches (m : ModelsZFC M) (u : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ rankIn M δ) (a : A ∈ rankIn M δ) (o : A.IsOrdinal) : A ∈ model (cuts M B δ) := by
  have h := Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((rankIn_iff.mp a).2.trans_le (length m u sc b))
  rwa [o.toZFSet_rank_eq,(ordinal (B := B) m sc).toZFSet_rank_eq] at h

theorem before (m : ModelsZF M) (sc : SupercompactIn M δ)
    (p : pair a I ∈ index M B δ) (q : pair b J ∈ index M B δ) (l : a ∈ b) : I ∈ J := by
  obtain ⟨i,rfl⟩ := pair_graphOn.mp p
  obtain ⟨j,rfl⟩ := pair_graphOn.mp q
  exact (uncollapse_mem (trace m sc) i j).mp l

end
end UniversalDet.Foundations.Band
