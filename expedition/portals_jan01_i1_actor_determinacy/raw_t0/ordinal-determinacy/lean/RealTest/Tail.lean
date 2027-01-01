import RealTest.Bounds

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

/-- Any internal embedding into K can be moved away from b. For each
index look at the first argument of its pairing column avoiding b. -/
theorem tail (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal) (n : Initial D K)
    (a : A ∈ D) (s : Emb D A K) (l : b ∈ K) :
    ∃ E ∈ D, Injects A K E ∧ ∀ i ∈ A, b ⊆ ev E i := by
  obtain ⟨F,h,f,g⟩ := s
  obtain ⟨P,p,u,v⟩ := pairing m k o (o.subset_of_mem n.1)
  let B (i : Z) := K.sep fun j => ev P (pair (ev F i) j) ∉ b
  have hB (i) (d : i ∈ A) : firstIn (B i) ∈ B i := by
    apply Coding.minimum o sep_subset
    by_contra w
    have y := m.trans _ a d
    apply n.2 _ l
    apply emb_of_fn m k (q := fun j => ev P (pair (ev F i) j)) (by model)
    · exact fun j r => Classical.byContradiction fun e => w ⟨j,mem_sep.mpr ⟨r,e⟩⟩
    intro j r x z e
    exact (pair_inj.mp (v _ (pair_mem_prod.mpr ⟨f _ d,r⟩) _
      (pair_mem_prod.mpr ⟨f _ d,z⟩) e)).2
  let q (i : Z) := ev P (pair (ev F i) (firstIn (B i)))
  have hq : Fn D q := by
    have y := m.trans _ k l
    unfold q firstIn B
    model
  have member (i) (d : i ∈ A) : pair (ev F i) (firstIn (B i)) ∈ prod K K :=
    pair_mem_prod.mpr ⟨f _ d,(mem_sep.mp (hB _ d)).1⟩
  refine ⟨_,graph_mem m a hq,⟨fun _ d => by rw [ev_graph d]; exact u _ (member _ d),?_⟩,?_⟩
  · intro i d j r e
    rw [ev_graph d,ev_graph r] at e
    exact g _ d _ r (pair_inj.mp (v _ (member _ d) _ (member _ r) e)).1
  intro i d
  rw [ev_graph d]
  exact ((o.mem (u _ (member _ d))).notMem_iff_subset (o.mem l)).mp (mem_sep.mp (hB _ d)).2

end
end VerificationMaster.RealTest
