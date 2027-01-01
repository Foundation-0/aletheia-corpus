import Literature.HeightTree
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


/-- A rank into ω₁+1 on all reals. The top class is allowed. -/
def code (D K : Z) := graphOn (Cantor D) (height D K)

theorem presentation (m : ModelsZF D) (k : OmegaOne D K) :
    code D K ∈ D ∧ IsFunc (Cantor D) (insert K K) (code D K) ∧
    K ⊆ im (Cantor D) (ev (code D K)) ∧
    tree D K ∈ D ∧ tree D K ⊆ prod (Cantor D) (prod (Cantor D) (sequences D K)) ∧
    (∀ x ∈ Cantor D, ∀ y ∈ Cantor D, ∀ t ∈ sequences D K,
      (∀ n ∈ omegaZ, ∃ a ∈ Cantor D, ∃ b ∈ Cantor D, ∃ u ∈ sequences D K,
        pair a (pair b u) ∈ tree D K ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ a) ∧
          ∀ i ∈ n, (i ∈ y ↔ i ∈ b) ∧ ev t i = ev u i) →
      pair x (pair y t) ∈ tree D K) ∧
    ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      ev (code D K) x ∈ ev (code D K) y ↔
        ∃ t ∈ sequences D K, pair x (pair y t) ∈ tree D K := by
  refine ⟨graph_mem m (cantor_mem m) (height_fn m k.old),
    graph_fn (fun _ _ => allowed_sub (best k.ord).1),?_,
    tree_mem m k,sep_subset,fun _ a _ b _ c => tree_limit m a b c,?_⟩
  · intro a h
    obtain ⟨x,d,e⟩ := im_iff.mp (onto m k h)
    exact im_iff.mpr ⟨_,d,(ev_graph d).trans e⟩
  · intro x h y q
    rw [code,ev_graph h,ev_graph q]
    exact projects m k h q

end Heights
end
end UniversalDet.Literature
