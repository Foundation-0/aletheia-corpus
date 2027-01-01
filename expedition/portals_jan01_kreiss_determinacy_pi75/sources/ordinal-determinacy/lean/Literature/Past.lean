import Literature.Normal
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}

open Game

def past (B i : Z) := ⋃₀ (B ∩ i)

theorem past_le (k : OmegaOne D K) (a : i ∈ K) :
    (past B i).IsOrdinal ∧ past B i ⊆ i := by
  refine ⟨union_ord (fun _ b => (k.ord.mem a).mem (mem_inter.mp b).2),?_⟩
  intro j hj
  obtain ⟨x,h,e⟩ := mem_sUnion.mp hj
  exact (k.ord.mem a).mem_trans e (mem_inter.mp h).2

theorem past_eq (k : OmegaOne D K) (a : i ∈ K) (h : Club K B) (e : i.Nonempty)
    (l : past B i ∉ i) : i ∈ B := by
  have r := ((past_le (B := B) k a).1.notMem_iff_subset (k.ord.mem a)).mp l
  apply h.2.2 _ a e
  intro j b
  obtain ⟨x,hx,t⟩ := mem_sUnion.mp (r b)
  exact ⟨_,(mem_inter.mp hx).1,t,(mem_inter.mp hx).2⟩

theorem club_large (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K)
    (hb : B ∈ D) (h : Club K B) : B ∈ omegaPush D K := by
  have v := (pushed m ad k).1
  have beyond {j : Z} (r : j ∈ K) : AE (omegaPush D K) (fun i => j ∈ i) := by
    have b := m.trans _ k.old r
    exact (push_iff m ad k (by model)).mpr (high m ad k r)
  apply AE.to_mem (u := v) (ha := mem_powers.mpr ⟨hb,h.1⟩)
  by_contra no
  have misses := AE.other no m v (by model)
  have f : Fn D (past B) := by unfold past; model
  have tot (i : Z) (a : i ∈ K) : past B i ∈ K := by
    have ⟨o,s⟩ := past_le (B := B) k a
    by_contra t
    exact mem_irrefl i (s ((o.notMem_iff_subset k.ord).mp t a))
  have reg : AE (omegaPush D K) (fun i => ev (graphOn K (past B)) i ∈ i) := by
    apply (misses.and v (beyond (zero_in m k))).mono v
    intro i a b
    rw [ev_graph a]
    exact Classical.byContradiction fun t => b.1 (past_eq k a h ⟨_,b.2⟩ t)
  obtain ⟨x,eq⟩ := normal m ad k _ (graph_mem m k.old f) (graph_fn tot) reg
  obtain ⟨i,a,r⟩ := eq.get v
  rw [ev_graph a] at r
  obtain ⟨y,b,g⟩ := h.2.1 x (r ▸ tot i a)
  obtain ⟨j,l,q,u⟩ := (eq.and v (beyond (h.1 b))).get v
  rw [ev_graph l] at q
  have e : x ∈ past B j := mem_sUnion.mpr ⟨_,mem_inter.mpr ⟨b,u⟩,g⟩
  exact mem_irrefl x (q ▸ e)

end
end UniversalDet.Literature
