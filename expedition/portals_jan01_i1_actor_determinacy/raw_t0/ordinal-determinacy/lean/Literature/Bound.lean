import Strengthening.Analytic

/-! Countable unions of countable ordinals from AD and real choice.
Each presentation gives the unique ordinal named at a natural number.
The list of codes belongs to the model. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}

theorem code_sequence (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (hf : F ∈ D) (f : IsFunc omegaZ K F) :
    ∃ G ∈ D, IsFunc omegaZ (Cantor D) G ∧ ∀ i ∈ omegaZ, Codes D (ev G i) (ev F i) := by
  let S := fun i => (Cantor D).sep (fun z => Codes D z (ev F i))
  have c := cantor_mem m
  have w := m.omega_mem
  have zero := m.empty
  have ht := table_mem m
  have t : Fn D S := by unfold S Codes Presents Boundary.Injects num; uniform
  have fam : ChoiceGame.RealFamily D (graphOn omegaZ S) := by
    refine ⟨graph_mem m w t,graph_fn fun i h => mem_powers.mpr ⟨t.val (m.trans _ w h),sep_subset⟩,?_⟩
    intro i h
    rw [ev_graph h]
    obtain ⟨z,b,p⟩ := has_code m (k.ord.mem (value f h)) (k.small _ (value f h))
    exact ⟨_,mem_sep.mpr ⟨b,p⟩⟩
  obtain ⟨G,hg,g,l⟩ := ad_real_choice m ad fam
  refine ⟨_,hg,g,fun i h => ?_⟩
  have q := l i h
  rw [ev_graph h] at q
  exact (mem_sep.mp q).2

theorem regular (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (h : s ∈ CountableIn D K) : ⋃₀ s ∈ K := by
  have w := m.omega_mem
  have zero := m.empty
  have hk := k.old
  have tab := table_mem m
  have sk := (countable_parts h).2
  obtain ⟨F,hf,u,c⟩ := lists_of_count h m
  have old := pad_mem m w hk hf (zero_in m k)
  have f := pad_func (I := omegaZ) u (zero_in m k)
  let L := pad omegaZ K F ∅
  change L ∈ D at old
  change IsFunc omegaZ K L at f
  obtain ⟨G,hg,_,codes⟩ := code_sequence m ad k old f
  let T := (prod omegaZ K).sep fun p =>
    ∃ i ∈ omegaZ, ∃ x ∈ ev L i, ∃ g ∈ D,
      Presents D (ev G i) (ev L i) g ∧ p = pair (num D i (ev g x)) x
  have ot : T ∈ D := by
    apply Rel.sep m (m.product w hk)
    unfold Presents Boundary.Injects num
    uniform
  have un : UniqueValues T := by
    intro n x y a b
    obtain ⟨_,i,hi,z,hz,g,_,p,e⟩ := mem_sep.mp a
    obtain ⟨_,j,hj,r,hr,t,_,q,l⟩ := mem_sep.mp b
    obtain ⟨e,rfl⟩ := pair_inj.mp e
    obtain ⟨l,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,o⟩ := (num_inj m hi (p.1.1 _ hz) hj (q.1.1 _ hr)).mp (e.symm.trans l)
    exact p.same q (k.ord.mem (value f hi)) (k.ord.mem (value f hi)) hz hr o
  have o := union_ord (X := s) (fun _ b => k.ord.mem (sk b))
  by_contra no
  have ge := (o.notMem_iff_subset k.ord).mp no
  apply k.large
  apply count_of_lists m hk (fun _ e => e)
  refine ⟨_,ot,un,?_⟩
  intro z hz
  obtain ⟨a,r,b⟩ := mem_sUnion.mp (ge hz)
  obtain ⟨i,hi,t⟩ := c a r
  have eq : ev L i = a := ev_eq (isFunc_iff.mp f).2.1 (pad_keeps hi (sk r) t)
  rw [← eq] at b
  obtain ⟨_,g,ng,p⟩ := codes i hi
  have j := num_mem m hi (p.1.1 _ b)
  exact ⟨_,j,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨j,hz⟩,_,hi,_,b,_,ng,p,rfl⟩⟩

theorem bounded_image (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (h : s ∈ CountableIn D X) {f : Z → Z} (hf : Fn D f)
    (maps : ∀ i ∈ s, f i ∈ K) : ⋃₀ (im s f) ∈ K := by
  apply regular m ad k
  apply small_mono (im_count m h hf)
  intro x a
  obtain ⟨i,b,rfl⟩ := im_iff.mp a
  exact maps _ b

theorem ck_total (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (a : s ∈ degrees D) : ck D K s ∈ K := by
  obtain ⟨x,hx,rfl⟩ := im_iff.mp a
  exact bounded_image m ad k (Machine.small_degree m hx) (read_fn m k.old)
    fun _ _ => read_maps m k _

end
end UniversalDet.Literature
