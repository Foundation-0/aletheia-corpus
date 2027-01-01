import RealTest.Samples

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

theorem indices_into (o : H.IsOrdinal) (s : H ⊆ L) (z : (∅ : Z) ∈ L) :
    indices D H X G F R ⊆ L := by
  intro i u
  obtain ⟨q,_,rfl⟩ := im_iff.mp u
  unfold witness
  let A := options H X G F R (left q) (left (right q)) (right (right q))
  change firstIn A ∈ L
  by_cases h : A.Nonempty
  · have r : A ⊆ H := sep_subset
    exact s (r (Coding.minimum o r h))
  have e : A = ∅ := ZFSet.ext fun _ => iff_of_false (fun b => h ⟨_,b⟩) (notMem_empty _)
  simpa [e,firstIn] using z

theorem small_indices (m : ModelsZF D) (t : Theta D T) (a : X ∈ D) (h : H ∈ D)
    (o : H.IsOrdinal) (f : F ∈ D) (g : G ∈ D) (q : R ∈ D) :
    ∃ i ∈ T, Emb D (indices D H X G F R) i := by
  have w : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have z : (∅ : Z) ∈ omegaZ := by simpa [natZ] using natZ_in_omega 0
  have l := indices_mem m a h f g q
  have b := indices_image m a h f g q
  by_cases e : omegaZ ∈ H
  · exact Reduction.small_order m t h o l (indices_into o (fun _ v => v) (o.mem_trans z e)) b
  exact Reduction.small_order m t m.omega_mem w l (indices_into o (by
    rcases o.mem_trichotomous w with k|k|k
    · exact w.subset_of_mem k
    · exact fun _ v => k ▸ v
    exact (e k).elim) z) b

def Bounded (D H X G F R : Z) (size : Z → Z) (b : Z) :=
  ∀ q ∈ samples D, witnessValue H X G F R q ∈ X → size (witnessValue H X G F R q) ∈ b

theorem bounds (lr : IsLR W D) (t : Theta D T) (a : X ∈ D) (h : H ∈ D)
    (o : H.IsOrdinal) (f : F ∈ D) (g : G ∈ D) (q : R ∈ D)
    (s : Fn D size) (e : ∀ x ∈ X, size x ∈ T) :
    ∃ b ∈ T, Emb D (indices D H X G F R) b ∧ Bounded D H X G F R size b := by
  let m := lr.1.1
  obtain ⟨i,r,M,c⟩ := small_indices m t a h o f g q
  have k := witnessValue_fn m a h f g q
  obtain ⟨j,v,u⟩ := Exclusion.real_bound m t (Support.covers lr)
    (samples_mem m) (samples_image m) (g := fun z => size (witnessValue H X G F R z)) (s.use k)
  have b : i ∪ j ∈ T := by
    rcases either_union (t.2.1.mem r) (t.2.1.mem v) with l|l <;> rwa [l]
  exact ⟨_,b,⟨_,c.1,fun x y => mem_union.mpr (.inl (c.2.1 x y)),c.2.2⟩,
    fun x y z => mem_union.mpr (.inr (u _ y (e _ z)))⟩

end
end VerificationMaster.RealTest
