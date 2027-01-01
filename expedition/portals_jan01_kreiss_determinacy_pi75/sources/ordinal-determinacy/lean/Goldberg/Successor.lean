import Goldberg.HartCover

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

theorem compare_types (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty)
    (h : Hart D I H) (r : R ∈ D) (s : S ∈ D) :
    typeOfOrder D I H R ∈ typeOfOrder D I H S ↔
    Proper D I S ∧ (¬ Proper D I R ∨ LessHeight D I R S) := by
  by_cases b : Proper D I S
  · rw [and_iff_right b]
    by_cases e : Proper D I R
    · rw [length_exact m i o h r e,length_exact m i o h s b,
        less_height (order_of_proper m i r e) (order_of_proper m i s b)]
      simp [e]
    have a := length_nonempty m i o h s b n
    have u : (typeOfOrder D I H S).IsOrdinal := by
      rw [length_exact m i o h s b]
      exact (order_of_proper m i s b).ordinal
    have v : typeOfOrder D I H R = ∅ := ite_eq_right e
    rw [v]
    exact iff_of_true (void_type u a) (.inl e)
  have t : typeOfOrder D I H S = ∅ := ite_eq_right b
  rw [t]
  exact iff_of_false (notMem_empty _) (fun v => b v.1)

theorem successor (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty) (d : H ∈ D) (h : Hart D I H)
    (p : RankedCover D I P) : ∃ R, RankedCover D H R := by
  have q := decodable m dc ad i o p
  obtain ⟨G,g⟩ := display m dc ad i o p
  refine ⟨_,hart_cover m i o n d h g.1,?_⟩
  apply crossed m
  have a := top m
  have u := arg_cont (A₀ := fun _ => True) m
  have v := param_cont (A₀ := fun _ => True) m
  have b := proper_test m dc ad q g a v
  have c := proper_test m dc ad q g a u
  have l := height_test m dc ad p.1 g a u v
  apply DecideOn.iff (b.and m (c.neg.or m l))
  intro z j t
  have x := u.2.1 _ j t
  have y := v.2.1 _ j t
  rw [heightMap,ev_graph x,ev_graph y]
  exact (compare_types m i o n h (mem_powers.mp (value g.1.2.1 x)).1
    (mem_powers.mp (value g.1.2.1 y)).1).symm

theorem successor_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (n : I.Nonempty) (d : H ∈ D) (h : Hart D I H)
    (p : RankedCover D I P) :
    (∃ R, RankedCover D H R) ∧ Pullback.CutTree.Available D H := by
  obtain ⟨R,r⟩ := successor lr.1.1 (Sample.dependent w lr) ad i o n d h p
  exact ⟨⟨R,r⟩,cut_ranked_relative w lr ad d h.1 r⟩

end
end VerificationMaster.Goldberg
