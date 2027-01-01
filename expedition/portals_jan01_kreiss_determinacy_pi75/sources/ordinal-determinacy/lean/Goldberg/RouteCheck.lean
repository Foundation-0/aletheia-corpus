import Goldberg.Read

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
open CodesAD
variable {n : Z}

theorem NaturalAt.up (m : ModelsZF D) (h : NaturalAt D A₀ f) :
    NaturalAt D (indexed D A₀) fun x => f (arg D x) := by
  have a := arg_cont (A₀ := indexed D A₀) m
  refine ⟨h.1.use (a.1.use (by model)),fun _ j e => h.2.1 _ (a.2.1 _ j e) e.1,?_⟩
  intro x s j e l t
  exact h.2.2 (a.2.1 _ j e) e.1 (a.2.2 j e l t)
    (t.map fun _ u => ⟨a.2.1 _ u.1 u.2,u.2.1⟩)

theorem NaturalAt.real (m : ModelsZF D) (h : NaturalAt D A₀ f) :
    ContinuousAt D A₀ f := by
  refine ⟨h.1,?_,?_⟩
  · intro x j e
    obtain ⟨k,l⟩ := omegaZ_cases (h.2.1 _ j e)
    rw [← l]
    exact tag_real m k
  intro x s j e l t y _
  exact (h.2.2 j e l t).map fun _ r => by simp only [r]

theorem leaf_test (m : ModelsZF D) (o : I.IsOrdinal) (p : RankedCover D I P)
    (a : Positive D A₀) (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun z => ev P (f z) ∈ terminals D P (g z) := by
  have t := decide_eq m a (v.col_k m 0) (constant_real (tag_real m 0))
  have e := rank_eq m p.2 o p.1.2.1 a u (v.col_k m 2)
  apply DecideOn.iff (t.and m e)
  intro x _ _
  unfold terminals
  split <;> simp [*]

theorem route_test (m : ModelsZF D) (dc : DC D) (ad : AD D) (o : I.IsOrdinal)
    (p : RankedCover D I P) (a : Positive D A₀)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) (l : ContinuousAt D A₀ h)
    (b : NaturalAt D A₀ k) :
    DecideOn D A₀ fun z => Route D P (ev P (f z)) (g z) (h z) (k z) := by
  apply DecideOn.and m (decide_eq m a (l.column m b) v)
  apply DecideOn.and m (leaf_test m o p a u (l.col_k m 0))
  apply num_all m dc ad a
  have w := nonzero_index m a
  have j := index_nat (A₀ := A₀) m
  have r := read_digit m w ((b.up m).real m) j
  have e := edges_cross m dc ad p.2
  exact r.imp m (Cross.pull (p₂ := fun x y => y ∈ edges D P x) m e w ((l.up m).column m (j.succ m)) ((l.up m).column m j))

theorem read_test (m : ModelsZF D) (dc : DC D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal)
    (p : RankedCover D I P) : Cross D fun x y => ev P x ∈ ev (cutMap D I P) y := by
  apply crossed m
  have e : DecideOn D (fun _ => True) (fun z =>
      Reachable D P (ev P (arg D z)) (param D z)) := by
    apply decide_some m dc ad
    apply num_some m dc ad (extend_pos m (top m))
    exact route_test m dc ad o p (nonzero_index m (extend_pos m (top m)))
      (((arg_cont m).shift m).up m) (((param_cont m).shift m).up m)
      ((param_cont m).up m) (index_nat m)
  apply DecideOn.iff e
  intro x j _
  have u : arg D x ∈ Cantor D := col_mem m 1 j
  have v : param D x ∈ Cantor D := col_mem m 2 j
  rw [cutMap,ev_graph v]
  exact (read_route m i p.1.1 (value p.1.2.1 u) v).symm

theorem decodable (m : ModelsZF D) (dc : DC D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal)
    (p : RankedCover D I P) : Decodable D I P (cutMap D I P) :=
  ⟨p.1.1,p.1.2.1,p.1.2.2,decoder_onto m ad i o p.1,read_test m dc ad i o p⟩

theorem cut_ranked (m : ModelsZF D) (dc : DC D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal)
    (p : RankedCover D I P) : Pullback.CutTree.Available D I :=
  available_of_decoder m dc ad i o (decodable m dc ad i o p)

theorem cut_ranked_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (p : RankedCover D I P) : Pullback.CutTree.Available D I :=
  cut_ranked lr.1.1 (Sample.dependent w lr) ad i o p

end
end VerificationMaster.Goldberg
