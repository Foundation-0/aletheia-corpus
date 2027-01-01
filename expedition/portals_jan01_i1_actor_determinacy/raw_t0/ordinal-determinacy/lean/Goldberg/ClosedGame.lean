import Goldberg.Conservation

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

theorem closed_game (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (l : L ∈ D) (o : L.IsOrdinal) (r : R ∈ D) (c : ClosedEdges D L R)
    {f : Z → Z} (s : Starts D L f) :
    Positive D (fun x => f x ∈ survives D L R) := by
  obtain ⟨K,k,v,E,e,h,q⟩ := conservation m dc ad l o r c
  let A := (Cantor D).sep fun x => f x ∈ survives D L R
  let G := graphOn A fun x => ev E (f x)
  have u := survives_old m l r
  have g := s.1
  have a : A ∈ D := Rel.sep m (cantor_mem m) (by model)
  have b : G ∈ D := graph_mem m a (by model)
  suffices Tracks D A G by
    obtain ⟨T,t,y⟩ := represent m a k v b (by
      intro x j
      rw [show G = graphOn A _ from rfl,ev_graph j]
      exact h _ (mem_sep.mp j).2) this
    refine ⟨K,T,t,?_⟩
    intro x j z p
    exact (mem_sep.trans (and_iff_right j)).symm.trans (y _ j _ p)
  intro x i t j p
  refine mem_sep.mpr ⟨i,q _ (s.2.1 _ i) _ j ?_⟩
  intro n w
  obtain ⟨u,r,h⟩ := s.2.2 _ i _ w
  obtain ⟨b,d,y,z⟩ : ∃ b ∈ omegaZ, n ⊆ b ∧ u ⊆ b := by
    have o := (natural_bound m).ord
    by_cases a : n ∈ u
    · exact ⟨_,r,(o.mem r).subset_of_mem a,fun _ j => j⟩
    exact ⟨_,w,fun _ j => j,((o.mem w).notMem_iff_subset (o.mem r)).mp a⟩
  obtain ⟨a',c',p',g'⟩ := p _ d
  obtain ⟨j',s'⟩ := mem_sep.mp c'
  rw [show G = graphOn A _ from rfl,ev_graph c'] at g'
  exact ⟨_,s',h _ j' (fun _ l => p' _ (z l)),fun _ l => g' _ (y l)⟩

theorem closed_game_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (l : L ∈ D) (o : L.IsOrdinal) (r : R ∈ D) (c : ClosedEdges D L R)
    {f : Z → Z} (s : Starts D L f) :
    ∃ K, Represented D K (fun x _ => ∃ A ∈ powers D (sequences D L),
      f x ∈ A ∧ ∀ a ∈ A, ∀ b ∈ Cantor D, ∃ y ∈ A, pair (pair a b) y ∈ R) := by
  obtain ⟨K,T,t,h⟩ := closed_game lr.1.1 (Sample.dependent w lr) ad l o r c s
  exact ⟨K,T,t,fun _ j _ p => (mem_sep.trans (and_iff_right (s.2.1 _ j))).symm.trans (h _ j _ p)⟩

end
end VerificationMaster.Goldberg
