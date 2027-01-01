import Goldberg.Match

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def ChartFor (D I R A : Z) := ∃ F ∈ D,
  (∀ x ∈ I, ev F x ∈ A) ∧ (∀ j ∈ A, ∃ x ∈ I, ev F x = j) ∧
    ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ R ↔ ev F y ∈ ev F x

def typeOfOrder (D I H R : Z) :=
  if Proper D I R then ⋃₀ (H.sep (ChartFor D I R)) else ∅

theorem type_fn (m : ModelsZF D) (i : I ∈ D) (h : H ∈ D) : Fn D (typeOfOrder D I H) := by
  have w := m.power _ i
  have z := m.empty
  unfold typeOfOrder Proper ChartFor Desc Weak Bottom
  uniform

theorem has_chart (r : Order D I R) : ChartFor D I R (lengthOf D I R) := by
  refine ⟨_,graph_mem r.model r.domain (score_fn r.model r.domain r.edges),?_,?_,?_⟩
  · intro x j
    rw [ev_graph j]
    exact r.value j
  · intro i t
    obtain ⟨y,j,rfl⟩ := im_iff.mp t
    exact ⟨y,j,ev_graph j⟩
  intro x a y b
  rw [ev_graph a,ev_graph b]
  exact (r.exact_lt a b).symm

theorem chart_eq (r : Order D I R) (o : A.IsOrdinal) (c : ChartFor D I R A) :
    A = lengthOf D I R := by
  obtain ⟨F,_,j,v,l⟩ := c
  ext z
  constructor
  · intro e
    obtain ⟨y,k,rfl⟩ := v _ e
    exact im_iff.mpr ⟨_,k,r.score_unique o j v l k⟩
  intro t
  obtain ⟨x,b,rfl⟩ := im_iff.mp t
  rw [r.score_unique o j v l b]
  exact j _ b

theorem length_exact (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (h : Hart D I H)
    (r : R ∈ D) (a : Proper D I R) : typeOfOrder D I H R = lengthOf D I R := by
  have d := order_of_proper m i r a
  rw [typeOfOrder,ite_eq_left a]
  apply singleton_union (d.bound_length o h)
  intro B b
  exact ⟨chart_eq d (h.1.mem b),by rintro rfl; exact has_chart d⟩

theorem length_nonempty (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (h : Hart D I H)
    (r : R ∈ D) (a : Proper D I R) (n : I.Nonempty) : (typeOfOrder D I H R).Nonempty := by
  rw [length_exact m i o h r a]
  obtain ⟨x,u⟩ := n
  exact ⟨_,(order_of_proper m i r a).value u⟩

theorem void_type {A : Z} (o : A.IsOrdinal) (n : A.Nonempty) : (∅ : Z) ∈ A := by
  obtain ⟨x,i⟩ := n
  rcases (isOrdinal_empty.subset_iff_eq_or_mem (o.mem i)).mp (empty_subset x) with t|t
  · rwa [t]
  exact o.mem_trans t i

end
end VerificationMaster.Goldberg
