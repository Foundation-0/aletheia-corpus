import Exclusion.Read

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B j k x y z a b q r : Z}
set_option maxHeartbeats 1900000

theorem orbit (m : ModelsZF D) (t : Theta D T) (c : Coding.Covers D) (h : x ∈ T)
    {f : Z → Z} (w : Fn D f) (r : ∀ y ∈ T, f y ∈ T ∧ y ∈ f y) :
    ∃ S ∈ CountableIn D T, ⋃₀ S ∈ T ∧ x ∈ ⋃₀ S ∧ ∀ j ∈ S, f j ⊆ ⋃₀ S := by
  have rightFn : Fn D right := by unfold right; model
  obtain ⟨p,⟨g,k,o⟩,st,nx⟩ := recurse m (m.trans _ t.1 h)
    (g := fun _ a => f a) (by model)
  have pT (n : ℕ) : p n ∈ T := by
    induction n with
    | zero => rwa [st]
    | succ n ih => rw [nx]; exact (r _ ih).1
  have s (i : Z) (a : i ∈ omegaZ) : g i ∈ T := by
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    rw [o]
    exact pT n
  let S := im omegaZ g
  have sub : S ⊆ T := by
    intro v b
    obtain ⟨i,a,rfl⟩ := im_iff.mp b
    exact s _ a
  have small : S ∈ CountableIn D T :=
    small_mono (im_count m (omega_small m (X := omegaZ) (fun _ a => a)) k) sub
  have y (n : ℕ) : p n ∈ S := im_iff.mpr ⟨_,natZ_in_omega n,o n⟩
  refine ⟨S,small,?_,?_,?_⟩
  · obtain ⟨z,b,q⟩ := Coding.bounded m t c (Coding.initial m t).1
      (graph_mem m m.omega_mem k) (graph_fn s)
    have inc : ⋃₀ S ⊆ z := by
      intro i a
      obtain ⟨v,d,e⟩ := mem_sUnion.mp a
      obtain ⟨j,l,rfl⟩ := im_iff.mp d
      exact q _ l (by rwa [ev_graph l])
    have oo := union_ord (X := S) fun _ h => t.2.1.mem (sub h)
    rcases (oo.subset_iff_eq_or_mem (t.2.1.mem b)).mp inc with e|e
    · rwa [e]
    exact t.2.1.mem_trans e b
  · refine mem_sUnion.mpr ⟨_,y (0+1),?_⟩
    rw [nx,st]
    exact (r _ h).2
  intro j a i b
  obtain ⟨z,d,rfl⟩ := im_iff.mp a
  obtain ⟨n,rfl⟩ := omegaZ_cases d
  refine mem_sUnion.mpr ⟨_,y (n+1),?_⟩
  rwa [nx,← o]

theorem one_level (m : ModelsZF D) (u : IsMeasure D L U) (h : X ∈ CountableIn D T)
    (ht : T ∈ D) {f : Z → Z} (p : Fn D f) (a : AE U fun i => f i ∈ ⋃₀ X) :
    ∃ j ∈ X, AE U fun i => f i ∈ j := by
  by_contra! no
  have s := AE.count m u h (P := fun j i => f i ∉ j) (by model) fun j q =>
    AE.other (no j q) m u (by have z := m.trans _ ht ((countable_parts h).2 q); model)
  obtain ⟨i,_,k,w⟩ := (a.and u s).get u
  obtain ⟨j,b,l⟩ := mem_sUnion.mp k
  exact w j b l

end
end VerificationMaster.Exclusion
