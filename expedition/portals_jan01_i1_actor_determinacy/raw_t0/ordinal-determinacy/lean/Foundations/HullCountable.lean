import Foundations.HullCollapse

/-! Downward Löwenheim–Skolem inside a transitive ZFC model. Both
countability and the elementary embedding are witnessed there. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Comparison.Hull Limit.Packing

theorem list_model (m : ModelsZFC M) (h : H ∈ M) : Lists M H (model H) := by
  refine ⟨_,(internal m h).2,?_,?_⟩
  · intro x y z a b
    exact (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm
  intro x i
  obtain ⟨_,k,rfl⟩ := mem_model.mp i
  exact ⟨_,k,pair_graphOn.mpr ⟨k,rfl⟩⟩

theorem countable (m : ModelsZFC M) (x : X ∈ M) (t : X.IsTransitive)
    (a : A ∈ CountableIn M X) :
    ∃ D ∈ M, D.IsTransitive ∧ Lists M omegaZ D ∧
      ∃ j : Z → Z, graphOn D j ∈ M ∧ Elementary (fun _ => False) D X j ∧
        ∀ z ∈ A, ∃ y ∈ D, j y = z := by
  let W := room (space M X)
  have f : X ⊆ W := fun _ h => incl (letter h)
  have p : omegaZ ∈ CountableIn M W := count_of_lists m.1 m.1.omega_mem
    (fun _ h => incl (mem_union.mpr (.inl h))) (Lists.idle m.1 m.1.omega_mem)
  obtain ⟨H,h,l,r⟩ := (ready m x).sample m (room_mem m.1 (space_mem m.1 x))
    (count_binary m (count_mono a f) p)
  have e := witnesses m.1 x (fun _ i => l (mem_union.mpr (.inr i))) r
  have g := trace_count m.1 h x
  obtain ⟨i,s⟩ := countable_parts g
  have u := trace_extensional t s e
  have j := (internal m i).1
  refine ⟨_,j,transitive _,(lists_of_count m.1 g).chain (list_model m i) m.1 m.1.omega_mem i j,
    _,inverse m i u,Hull.elementary t s e,?_⟩
  intro z b
  have y := mem_inter.mpr ⟨l (mem_union.mpr (.inl b)),(countable_parts a).2 b⟩
  exact ⟨_,mem_model.mpr ⟨_,y,rfl⟩,uncollapse_collapse u y⟩

end
end UniversalDet.Foundations.Hull
