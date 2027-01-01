import Literature.HeightClosed
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


def tree (D K : Z) :=
  (prod (Cantor D) (prod (Cantor D) (sequences D K))).sep fun p =>
    Valid D K (left p) (left (right p)) (right (right p))

theorem tree_mem (m : ModelsZF D) (k : OmegaOne D K) : tree D K ∈ D := by
  have w := m.omega_mem
  have n := table_mem m
  have z := m.empty
  have zero := natZ_mem m 0
  have one := natZ_mem m 1
  have two := natZ_mem m 2
  have p := k.old
  have h : Fn D (relation D) := by
    have w' := m.product w w
    unfold relation replyAt num
    model
  have c := cantor_mem m
  apply Rel.sep m (m.product c (m.product c (sequences_in m p)))
  unfold Valid Ranks Starts Step Child Node boundAt rootAt levelAt replyAt num
  model

theorem tree_iff (a : x ∈ Cantor D) (b : y ∈ Cantor D) (h : t ∈ sequences D K) :
    pair x (pair y t) ∈ tree D K ↔ Valid D K x y t := by
  rw [tree,mem_sep,left_pair,right_pair,left_pair,right_pair]
  exact and_iff_right (pair_mem_prod.mpr ⟨a,pair_mem_prod.mpr ⟨b,h⟩⟩)

theorem tree_limit (m : ModelsZF D)
    (a : x ∈ Cantor D) (b : y ∈ Cantor D) (h : t ∈ sequences D K)
    (lim : ∀ n ∈ omegaZ, ∃ a ∈ Cantor D, ∃ b ∈ Cantor D, ∃ u ∈ sequences D K,
      pair a (pair b u) ∈ tree D K ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ a) ∧
        ∀ i ∈ n, (i ∈ y ↔ i ∈ b) ∧ ev t i = ev u i) :
    pair x (pair y t) ∈ tree D K := by
  apply (tree_iff a b h).mpr
  apply closed m
  intro n d
  obtain ⟨_,p,_,q,_,r,w,g,j⟩ := lim _ d
  exact ⟨_,_,_,(tree_iff p q r).mp w,fun _ e => ⟨g _ e,j _ e⟩⟩

theorem projects (m : ModelsZF D) (k : OmegaOne D K) (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    height D K x ∈ height D K y ↔ ∃ t ∈ sequences D K, pair x (pair y t) ∈ tree D K := by
  have s := (mem_powers.mp a).1
  have q := (mem_powers.mp b).1
  constructor
  · intro e
    obtain ⟨_,h,r⟩ := complete m k s q e
    exact ⟨_,h,(tree_iff a b h).mpr r⟩
  · rintro ⟨_,h,r⟩
    exact sound m k s q (Fusion.Labels.stream.mp h).1 ((tree_iff a b h).mp r)

end Heights
end
end UniversalDet.Literature
