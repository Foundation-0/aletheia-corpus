import Coding.Surjections
import Coding.Cover

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

/-- An unbounded image of a shorter ordinal would make Θ a real image.
Read a domain index and the two inputs to its candidate from disjoint columns. -/
theorem bounded (m : ModelsZF D) (t : Theta D K) (c : Covers D)
    (a : A ∈ K) (u : G ∈ D) (g : IsFunc A K G) : ∃ b ∈ K, ∀ i ∈ A, ev G i ⊆ b := by
  by_contra n
  have v (x : Z) (e : x ∈ K) : ∃ i ∈ A, x ∈ ev G i := by
    by_contra! l
    exact n ⟨_,e,fun i a => ((t.2.1.mem e).notMem_iff_subset
      (t.2.1.mem (value g a))).mp (l i a)⟩
  obtain ⟨x,e⟩ := t.2.2.1
  obtain ⟨i,d,_⟩ := v x e
  obtain ⟨H,h,_,p⟩ := t.2.2.2.2 _ a ⟨_,d⟩
  obtain ⟨I,s,F,r,w⟩ := simultaneous m t c
  have emb : Emb D K K :=
    emb_of_fn m t.1 (q := fun x => x) (by model) (fun _ a => a) fun _ _ _ _ j => j
  obtain ⟨J,b,q⟩ := emb
  apply no_cover m t b q (read_fn m s r u h)
  intro j k
  obtain ⟨i,l,z⟩ := v _ (q.1 _ k)
  obtain ⟨y,o,f⟩ := p i l
  obtain ⟨a,ha,b,hb,d⟩ := w _ (value g l) ⟨_,z⟩ _ z
  obtain ⟨p₀,p₁,p₂⟩ := find_cols m o ha hb
  refine ⟨_,triple_old m (mem_powers.mp o).1 (mem_powers.mp ha).1 (mem_powers.mp hb).1,?_⟩
  rwa [candidateRead,p₀,p₁,p₂,f]

theorem cardinal (m : ModelsZF D) {κ : Ord} (t : Theta D κ.toZFSet) : CardinalIn D κ := by
  refine ⟨t.1,?_⟩
  rintro α l ⟨F,h,f,v⟩
  obtain ⟨x,e⟩ := t.2.2.1
  obtain ⟨z,a,_⟩ := v _ e
  apply t.2.2.2.1
  apply ImageOf.comp m (cantor_mem m)
    (t.2.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) ⟨z,a⟩)
  refine ⟨F,h,f,?_⟩
  intro i c
  obtain ⟨j,k,u⟩ := v i c
  exact ⟨j,k,ev_eq (isFunc_iff.mp f).2.1 u⟩

theorem regular (m : ModelsZF D) (t : Boundary.Theta D K) (c : Covers D) :
    ∃ κ : Ord, K = κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧ CardinalIn D κ ∧
      Iteration.RegularBound D κ := by
  obtain ⟨κ,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp t.2.1
  refine ⟨κ,rfl,?_,cardinal m t,?_⟩
  · by_contra! l
    exact mem_irrefl _ (infinite m t (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))
  intro α l G h g
  obtain ⟨b,v,d⟩ := bounded m t c (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) h g
  obtain ⟨β,e,rfl⟩ := Ordinal.mem_toZFSet_iff.mp v
  refine ⟨β,e,?_⟩
  intro i a y k
  rw [← ev_eq (isFunc_iff.mp g).2.1 k]
  exact d _ a

/-- No closure hypotheses on H are needed to pass to fewer functions. -/
theorem downward (m : ModelsZF D) (t : Boundary.Theta D K) (c : Covers D)
    (s : H ⊆ D) (h : K ∈ H) :
    ∃ κ : Ord, K = κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧ CardinalIn H κ ∧
      Iteration.RegularBound H κ := by
  obtain ⟨κ,rfl,w,r,p⟩ := regular m t c
  refine ⟨κ,rfl,w,⟨h,?_⟩,fun α l F a f => p _ l F (s a) f⟩
  rintro α l ⟨F,a,f,u⟩
  exact r.2 α l ⟨_,s a,f,u⟩

end
end VerificationMaster.Coding
