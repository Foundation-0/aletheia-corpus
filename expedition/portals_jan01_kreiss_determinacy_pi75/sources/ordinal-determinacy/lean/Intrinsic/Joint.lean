import Intrinsic.Exact

/-! Identify each constructed sum, including the reversed sum on the same product. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

local notation "C" => CountableIn

def TaggedImage (D X Y H : Z) :=
  push D (C D (Tagged X Y)) H (JoinTag D X Y) = quasi D (Tagged X Y) ∧
  H = push D (prod (C D X) (C D Y)) (quasi D (Tagged X Y)) (SplitTag X Y)

theorem tagged_image (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (law : TagLaw D X Y H) : TaggedImage D X Y H :=
  ⟨Tag.join_eq m dc ta m.empty (m.sing m.empty) hx hy law,tag_unique m dc ta hx hy law⟩

theorem every_law (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D)
    (h : IsMeasure D (prod (C D X) (C D Y)) H)
    (r : Rows D (C D X) (C D Y) (quasi D X) H Q)
    (c : Columns D (C D X) (C D Y) (quasi D Y) H P) :
    TaggedImage D X Y H := by
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  exact tagged_image m dc ta hx hy ⟨h,r.first m u.measure (dom v.measure),
    c.second m v.measure (dom u.measure),r.firstDiag m hx (dom v.measure) u h,
    c.jointDiag m (dom u.measure) hy v h⟩

theorem both_sums (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D)
    (w : Witness D (C D X) (quasi D X) Y F) (w' : Witness D (C D Y) (quasi D Y) X G) :
    ∃ H Q P, IsMeasure D (prod (C D X) (C D Y)) H ∧
      (∀ i ∈ C D X, ev Q i = push D (C D Y) (quasi D (ev F i)) id) ∧
      (∀ t ∈ C D Y, ev P t = push D (C D X) (quasi D (ev G t)) id) ∧
      Rows D (C D X) (C D Y) (quasi D X) H Q ∧
      Columns D (C D X) (C D Y) (quasi D Y) H P ∧ TaggedImage D X Y H := by
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  have a := dom u.measure
  have b := dom v.measure
  obtain ⟨H,Q,h,eq,q,s,j⟩ := inclusion_rows m dc ta u.measure hy w
  obtain ⟨K,P,k,ep,p,t,d⟩ := inclusion_rows m dc ta v.measure hx w'
  have law : TagLaw D X Y H := ⟨h,q.first m u.measure b,s,q.firstDiag m hx b u h,j⟩
  have rev : TagLaw D Y X K := ⟨k,p.first m v.measure a,t,p.firstDiag m hy a v k,d⟩
  refine ⟨H,Q,P,h,eq,ep,q,⟨p.1,?_⟩,tagged_image m dc ta hx hy law⟩
  intro E e
  exact (tag_swap m dc ta hx hy law rev e).trans
    ((p.2 _ (transpose_mem m a b e)).trans (AE.congr v.measure fun _ z =>
      AE.congr (p.1.atIndex z) fun _ i => transpose_pair i z))

end
end UniversalDet.Intrinsic
