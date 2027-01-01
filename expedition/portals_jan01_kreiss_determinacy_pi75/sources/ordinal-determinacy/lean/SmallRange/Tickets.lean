import SmallRange.Ground

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- A finite tuple realizes a condition via B. Only T, the order and the conditions must be old. -/

def Tuple (D s : Z) := s ∈ D ∧ ∃ n ∈ omegaZ, IsFunc n (Cantor D) s

structure Tickets (D H P R T B : Z) : Prop where
  starts : ∀ p ∈ P, ∃ s, Tuple D s ∧ pair p s ∈ B
  extend : ∀ s t, Tuple D s → Tuple D t → s ⊆ t →
    ∀ p ∈ P, pair p s ∈ B → pair p t ∈ B
  weaker : ∀ s, Tuple D s → ∀ p ∈ P, ∀ q ∈ P,
    relates R p q → pair p s ∈ B → pair q s ∈ B
  joint : ∀ s, Tuple D s → ∀ p ∈ P, ∀ q ∈ P, pair p s ∈ B → pair q s ∈ B →
    ∃ r ∈ P, relates R r p ∧ relates R r q ∧ pair r s ∈ B
  dense : ∀ E ∈ H, Dense (fun p => p ∈ P) (relates R) E → ∀ s, Tuple D s →
    ∃ t, Tuple D t ∧ s ⊆ t ∧ ∃ p ∈ E, pair p t ∈ B
  bits : ∀ s, Tuple D s → ∀ k ∈ omegaZ, ∀ y ∈ Cantor D, pair k y ∈ s →
    ∀ n ∈ omegaZ, (n ∈ y ↔ ∃ p ∈ P, pair p s ∈ B ∧ pair (pair k n) p ∈ T)

theorem Tuple.uni (s' : Tuple D s) : UniqueValues s := by
  obtain ⟨_,_,_,l⟩ := s'
  exact (isFunc_iff.mp l).2.1

theorem Tuple.next (d : ModelsZF D) (s' : Tuple D s) (hy : y ∈ Cantor D) :
    ∃ t, Tuple D t ∧ s ⊆ t ∧ ∃ k ∈ omegaZ, pair k y ∈ t ∧ ∀ x, pair k x ∉ s := by
  obtain ⟨a,_,n,f⟩ := s'
  obtain ⟨j,rfl⟩ := omegaZ_cases n
  let t := insert (pair (natZ j) y) s
  have k := natZ_in_omega j
  have r : t ∈ D := d.adjoin (d.ordered (natZ_mem d j) (mem_powers.mp hy).1) a
  refine ⟨t,⟨r,_,natZ_in_omega (j+1),?_⟩,fun _ h => mem_insert_of_mem _ h,_,k,mem_insert _ _,
    fun _ l => mem_irrefl _ (pair_mem_prod.mp (f.1 l)).1⟩
  rw [natZ_step]
  constructor
  · intro z h
    rcases mem_insert_iff.mp h with rfl|e
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,hy⟩
    obtain ⟨_,l,_,p,rfl⟩ := mem_prod.mp (f.1 e)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ l,p⟩
  intro i h
  rcases mem_insert_iff.mp h with rfl|e
  · refine ⟨_,mem_insert _ _,?_⟩
    intro z l
    rcases mem_insert_iff.mp l with l|l
    · exact (pair_inj.mp l).2
    exact (mem_irrefl _ (pair_mem_prod.mp (f.1 l)).1).elim
  obtain ⟨b,r,v⟩ := f.2 i e
  refine ⟨b,mem_insert_of_mem _ r,?_⟩
  intro z l
  rcases mem_insert_iff.mp l with l|l
  · exact (mem_irrefl _ ((pair_inj.mp l).1 ▸ e)).elim
  exact v _ l

end
end VerificationMaster.SmallRange.Prefix
