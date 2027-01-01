import Literature.Pairing
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation


def names (D K : Z) := (powers D (prod K K)).sep (IsFunc K K)

theorem name_iff : F ∈ names D K ↔ F ∈ D ∧ IsFunc K K F := by
  rw [names,mem_sep,mem_powers]
  exact ⟨fun s => ⟨s.1.1,s.2⟩,fun t => ⟨⟨t.1,t.2.1⟩,t.2⟩⟩

theorem names_old (m : ModelsZF D) (hk : K ∈ D) : names D K ∈ D := by
  apply Rel.sep m (m.power _ (m.product hk hk))
  uniform

def Lower (N f g : Z) := AE N fun i => ev f i ∈ ev g i

def edges (D K N : Z) :=
  (prod (names D K) (names D K)).sep fun z => Lower N (right z) (left z)

theorem edges_old (m : ModelsZF D) (n : IsMeasure D K N) : edges D K N ∈ D := by
  have a := names_old m (dom n)
  have u := n.internal
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  apply Rel.sep m (m.product a a)
  unfold Lower
  model

theorem edge (f : F ∈ names D K) (g : G ∈ names D K) :
    pair F G ∈ edges D K N ↔ Lower N G F := by
  simp only [edges,mem_sep,pair_mem_prod,f,g,true_and,left_pair,right_pair]

theorem names_good (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D I) (k : K ∈ I) (n : IsMeasure D K N) :
    names D K ⊆ Good D (names D K) (edges D K N) := by
  have m := lr.1.1
  have d := dom n
  apply Reduction.external_good w lr.1 (names_old m d) (edges_old m n)
  intro p hp bad
  have v (i : ℕ) : ev (playZ p) (natZ i) = (p i).val :=
    ev_eq (isFunc_iff.mp (play_isFunc p)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let H := fun i : Z => K.sep fun x =>
    ev (ev (playZ p) (insert i i)) x ∈ ev (ev (playZ p) i) x
  have old : graphOn omegaZ H ∈ W := by
    have r := w.1
    have a := lr.1.2.1 d
    apply graph_mem r r.omega_mem
    unfold H
    uniform
  have e (i : ℕ) : ev (graphOn omegaZ H) (natZ i) =
      K.sep fun x => ev (p (i+1)).val x ∈ ev (p i).val x := by
    rw [ev_graph (natZ_in_omega i)]
    unfold H
    rw [← natZ_step,v,v]
  obtain ⟨x,_,u⟩ := Reduction.outer w lr ad t k n _ old (by
    intro i hi
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    rw [e]
    have a := (name_iff.mp (p i).property).1
    have b := (name_iff.mp (p (i+1)).property).1
    exact AE.closed ((edge (p i).property (p (i+1)).property).mp (bad i)) m n (by model))
  obtain ⟨_,⟨i,rfl⟩,l⟩ := ZFSet.mem_wf.has_min {y : Z | ∃ i : ℕ, ev (p i).val x = y}
    ⟨_,0,rfl⟩
  have a := u _ (natZ_in_omega i)
  rw [e] at a
  exact l _ ⟨i+1,rfl⟩ (mem_sep.mp a).2

theorem trichotomy (m : ModelsZF D) (o : K.IsOrdinal) (n : IsMeasure D K N)
    (f : F ∈ names D K) (g : G ∈ names D K) :
    Lower N F G ∨ Lower N G F ∨ AE N fun i => ev F i = ev G i := by
  have a := name_iff.mp f
  have b := name_iff.mp g
  have u := a.1
  have v := b.1
  by_cases l : Lower N F G
  · exact .inl l
  by_cases r : Lower N G F
  · exact .inr (.inl r)
  refine .inr (.inr ?_)
  exact ((AE.other l m n (by model)).and n (AE.other r m n (by model))).mono n fun i hi h =>
    (((o.mem (value a.2 hi)).mem_trichotomous (o.mem (value b.2 hi))).resolve_left h.1).resolve_right h.2

end Propagation

end
end UniversalDet.Literature
