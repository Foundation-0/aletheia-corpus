import VerificationMaster.Size
import Foundations.HullCompress

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


open Foundations Comparison.Hull
theorem size (m : ModelsZFC M) (h : H ∈ M) (t : TraceExtensional H) (q : Fits M D H) :
    Fits M D (Comparison.Hull.model H) := by
  have d := (Foundations.Hull.internal m h).1
  have g := Foundations.Hull.inverse m h t
  have fn : IsFunc (Comparison.Hull.model H) H (graphOn (Comparison.Hull.model H) (uncollapse H)) :=
    graph_fn fun _ i => (uncollapse_spec i).1
  have u : Sieve.inj (graphOn (Comparison.Hull.model H) (uncollapse H)) := by
    intro i j z p r
    obtain ⟨a,v⟩ := pair_graphOn.mp (at_iff.mp p)
    obtain ⟨b,w⟩ := pair_graphOn.mp (at_iff.mp r)
    exact (uncollapse_eq a b).mpr (v.symm.trans w)
  exact subfits m.1 (projected m.1 d g h fn u q) d fun _ i => mem_sep.mpr ⟨i,value fn i⟩

theorem first (tr : TraceExtensional (H ∩ X)) (t : X.IsTransitive)
    (a : δ.toZFSet ∈ H) (b : δ.toZFSet ∈ X) (q : (H ∩ δ.toZFSet).IsTransitive) :
    ∃ α : Ord, α.toZFSet ∈ Comparison.Hull.model (H ∩ X) ∧
      uncollapse (H ∩ X) α.toZFSet = δ.toZFSet ∧
      ∀ ξ < α, uncollapse (H ∩ X) ξ.toZFSet = ξ.toZFSet := by
  let K := H ∩ δ.toZFSet
  let J := H ∩ X
  have o : K.IsOrdinal := by
    apply Listing.ordinal_iff.mp
    intro i hi j hj
    exact ⟨q _ hi hj,((isOrdinal_toZFSet _).mem (mem_inter.mp hi).2).isTransitive _ hj⟩
  have k : K ⊆ J := fun _ i => mem_inter.mpr ⟨(mem_inter.mp i).1,t _ b (mem_inter.mp i).2⟩
  have e : collapse J δ.toZFSet = K := by
    ext z
    rw [mem_collapse]
    constructor
    · rintro ⟨i,l,r,rfl⟩
      have h : i ∈ K := mem_inter.mpr ⟨(mem_inter.mp r).1,l⟩
      rwa [Comparison.Hull.fixed J q k _ h]
    exact fun h => ⟨_,(mem_inter.mp h).2,k h,Comparison.Hull.fixed J q k _ h⟩
  refine ⟨K.rank,?_⟩
  rw [o.toZFSet_rank_eq]
  have l : δ.toZFSet ∈ J := mem_inter.mpr ⟨a,b⟩
  refine ⟨mem_model.mpr ⟨_,l,e⟩,e ▸ uncollapse_collapse tr l,?_⟩
  intro ξ i
  exact Foundations.Hull.fix q k tr
    (by change ξ.toZFSet ∈ K; rw [← o.toZFSet_rank_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr i)

theorem Samples.many (v : Samples M W U δ) (L : List Z) (p : ∀ x ∈ L, x ∈ W) :
    AE U fun H => ∀ x ∈ L, x ∈ H := by
  induction L with
  | nil => exact .of_all v.law (by simp)
  | cons x L ih =>
    simp only [List.forall_mem_cons] at p ⊢
    exact (v.fine x p.1).and v.law (ih p.2)

end
end VerificationMaster.SC
