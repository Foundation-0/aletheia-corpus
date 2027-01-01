import Literature.Moschovakis
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Reduction


def OuterComplete (W X Q : Z) :=
  ∀ F ∈ W, (∀ i ∈ omegaZ, ev F i ∈ Q) → ∃ x ∈ X, ∀ i ∈ omegaZ, x ∈ ev F i

theorem below_coding (m : ModelsZF D) (ad : AD D) (t : Theta D K) (hi : I ∈ K)
    (ne : I.Nonempty) : ImageOf D (Cantor D) (powers D I) :=
  coding m ad (m.trans _ t.1 hi) (t.2.1.mem hi) (t.2.2.2.2 I hi ne)

theorem outer (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D K) (hi : I ∈ K)
    (u : IsMeasure D I U) : OuterComplete W I U := by
  intro F h b
  have m := lr.1.1
  have f : IsFunc omegaZ U (graphOn omegaZ (ev F)) := graph_fn b
  have old : graphOn omegaZ (ev F) ∈ W := by
    have r := w.1
    apply graph_mem r r.omega_mem
    model
  have f' : IsFunc omegaZ (powers D I) (graphOn omegaZ (ev F)) :=
    graph_fn fun _ e => u.onAlgebra (b _ e)
  have d := list_real w lr.1 (below_coding m ad t hi u.domain) old f'
  obtain ⟨A,hA,l⟩ := u.meet_partial m d (isFunc_iff.mp f).2.1
  obtain ⟨i,e⟩ := u.nonempty hA
  exact ⟨i,(u.parts hA).2 e,fun j a => l _ (b _ a) ⟨_,a,pair_graphOn.mpr ⟨a,rfl⟩⟩ e⟩

theorem pushed_complete (w : ModelsZFC W) (lr : IsLR W D) {g : Z → Z}
    (hg : Fn D g) (b : ∀ d ∈ degrees D, g d ∈ X) :
    OuterComplete W X (push D X (Boundary.martin D) g) := by
  intro F h l
  have m := w.1
  have r := lr.1.1
  have c := lr.1.2.1 (cantor_mem r)
  have old := lr.1.2.1 (degrees_old r)
  let L := graphOn (degrees D) g
  have z : L ∈ W := lr.1.2.1 (graph_mem r (degrees_old r) hg)
  let base := fun i => (Cantor D).sep fun y => ∀ d ∈ degrees D, y ∈ d → ev L d ∈ ev F i
  have e : Fn W base := by unfold base; model
  have all (A : Z) (t : A ∈ im omegaZ base) : A.Nonempty := by
    obtain ⟨i,a,rfl⟩ := im_iff.mp t
    have ae : AE (Boundary.martin D) fun d => g d ∈ ev F i := (mem_sep.mp (l _ a)).2
    obtain ⟨y,v,k⟩ := martin_base ae
    refine ⟨_,mem_sep.mpr ⟨v,fun d u s => ?_⟩⟩
    unfold L
    rw [ev_graph u]
    exact k d u s
  obtain ⟨H,o,f,q⟩ := w.2 _ (im_mem m m.omega_mem e) all
  let G := graphOn omegaZ fun i => ev H (base i)
  have og : G ∈ W := by apply graph_mem m m.omega_mem; model
  have chosen (i : Z) (a : i ∈ omegaZ) : ev G i ∈ base i := by
    unfold G
    rw [ev_graph a]
    exact q _ (im_iff.mpr ⟨_,a,rfl⟩) _ (entry f (im_iff.mpr ⟨_,a,rfl⟩))
  have real : joinReal W G ∈ Cantor D := (reals lr.1) ▸ join_real m og
  let d := degree D (joinReal W G)
  have hd : d ∈ degrees D := im_iff.mpr ⟨_,real,rfl⟩
  refine ⟨_,b d hd,fun i a => ?_⟩
  obtain ⟨y,h⟩ := mem_sep.mp (chosen _ a)
  have u := h _ hd (mem_sep.mpr ⟨y,join_computes m a⟩)
  unfold L at u
  rwa [ev_graph hd] at u

theorem scale (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (hi : I ∈ K) (n : I.Nonempty) :
    ∃ Q, TA.Scale D I Q ∧ OuterComplete W (traces D I) Q := by
  have m := lr.1.1
  have a := m.trans _ t.1 hi
  have v := martin m ad
  obtain ⟨F,hf,f,s⟩ := below_coding m ad t hi n
  have evf : Fn D (ev F) := by model
  let g := fun d => im d (ev F)
  have hg : Fn D g := by unfold g; uniform
  have sub (d : Z) (e : d ∈ degrees D) : g d ∈ traces D I := by
    obtain ⟨x,y,rfl⟩ := im_iff.mp e
    apply small_mono (im_count m (Machine.small_degree m y) evf)
    intro j k
    obtain ⟨z,u,rfl⟩ := im_iff.mp k
    exact value f (mem_sep.mp u).1
  have l := countable_in m (m.power _ a)
  have q := push_measure m v l hg (.of_all v sub)
  refine ⟨_,⟨m,a,t.2.1.mem hi,q,?_⟩,pushed_complete w lr hg sub⟩
  intro A h
  obtain ⟨x,y,rfl⟩ := s A h
  have z := (mem_powers.mp h).1
  have old : cone D (powers D I) (ev F x) ∈ D := Rel.sep m l (by model)
  unfold push
  exact mem_sep.mpr ⟨mem_powers.mpr ⟨old,sep_subset⟩,(martin_fine m v y).mono v fun d e k =>
    mem_sep.mpr ⟨sub d e,im_iff.mpr ⟨_,k,rfl⟩⟩⟩


end Reduction

end
end UniversalDet.Literature
