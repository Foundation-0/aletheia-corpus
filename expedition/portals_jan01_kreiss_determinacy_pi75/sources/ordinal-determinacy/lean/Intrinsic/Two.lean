import Intrinsic.Tags
import Intrinsic.Rows
import Intrinsic.Calculus
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

local notation "C" => CountableIn

theorem split_law (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D)
    (c : Coupling D (C D X) (C D Y) (quasi D X) (quasi D Y) Q P) :
    (rect m (quasi_ultra m dc ta hx).measure (countable_in m hy) c.row).sum =
      push D (prod (C D X) (C D Y)) (quasi D (Tagged X Y)) (SplitTag X Y) := by
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  let H := (rect m u.measure (dom v.measure) c.row).sum
  obtain ⟨r,g⟩ := common_measure m u.measure v.measure c
  have q : Rows D (C D X) (C D Y) (quasi D X) H Q := ⟨c.row,fun _ a => (g _ a).1⟩
  have p : Columns D (C D X) (C D Y) (quasi D Y) H P := ⟨c.col,fun _ a => (g _ a).2⟩
  exact tag_unique m dc ta hx hy ⟨r,q.first m u.measure (dom v.measure),
    p.second m v.measure (dom u.measure),q.firstDiag m hx (dom v.measure) u r,
    p.jointDiag m (dom u.measure) hy v r⟩

theorem tagged_rows (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (h : R D (C D X) (quasi D X) Y) :
    ∃ H Q, TagLaw D X Y H ∧ Rows D (C D X) (C D Y) (quasi D X) H Q := by
  have u := quasi_ultra m dc ta hx
  obtain ⟨_,_,r,q,v,d⟩ := rows_of_hit m dc ta u.measure hy h
  exact ⟨_,_,⟨r,q.first m u.measure (countable_in m hy),v,
    q.firstDiag m hx (countable_in m hy) u r,d⟩,q⟩

theorem pair_of_hits (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (h : R D (C D X) (quasi D X) Y)
    (k : R D (C D Y) (quasi D Y) X) :
    ProductTest D (C D X) (C D Y) (quasi D X) (quasi D Y) := by
  obtain ⟨H,Q,r,q⟩ := tagged_rows m dc ta hx hy h
  obtain ⟨G,P,s,p⟩ := tagged_rows m dc ta hy hx k
  refine ⟨Q,P,q.1,p.1,?_⟩
  intro E a
  have b := transpose_mem m (countable_in m hx) (countable_in m hy) a
  exact (q.2 _ a).symm.trans ((tag_swap m dc ta hx hy r s a).trans
    ((p.2 _ b).trans (AE.congr (quasi_ultra m dc ta hy).measure fun _ t =>
      AE.congr (p.1.atIndex t) fun _ i => transpose_pair i t)))

theorem twohit (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) :
    Boundary.Square D (C D X) (C D Y) (quasi D X) (quasi D Y) ↔
      R D (C D X) (quasi D X) Y ∧ R D (C D Y) (quasi D Y) X := by
  have u := quasi_ultra m dc ta hx
  have v := quasi_ultra m dc ta hy
  rw [square_iff m u.measure v.measure]
  refine ⟨?_,fun h => pair_of_hits m dc ta hx hy h.1 h.2⟩
  rintro ⟨Q,P,c⟩
  exact ⟨hit_of_test m u.measure hy v ⟨_,_,c⟩,hit_of_test m v.measure hx u
    ⟨_,_,c.symm m u.measure v.measure⟩⟩

theorem nested (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (s : X ⊆ Y) :
    Disintegrates D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) ↔
      R D (C D X) (quasi D X) Y := by
  have v := quasi_ultra m dc ta hy
  rw [← square_disintegrates m hx hy s (quasi_ultra m dc ta hx) v,twohit m dc ta hx hy]
  exact and_iff_left ((R.self m hy v).subset m v.measure hx s)

end
end UniversalDet.Intrinsic
