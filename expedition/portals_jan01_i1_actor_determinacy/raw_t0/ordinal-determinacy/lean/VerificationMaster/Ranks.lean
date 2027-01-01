import VerificationMaster.Ambient

namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport
variable {a b : Ord} {X Y f i t : Z} {j : Z → Z}

theorem is_graphOn (X : Z) (j : Z → Z) :
    Sieve.graph World (graphOn X j) (Sieve.inside X) := by
  have h : graphOn X j = graph X (fun z => j z.val) := by
    ext p
    constructor
    · intro k
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp k
      exact mem_range.mpr ⟨⟨x,hx⟩,rfl⟩
    intro k
    obtain ⟨x,rfl⟩ := mem_range.mp k
    exact pair_graphOn.mpr ⟨x.property,rfl⟩
  rw [h]
  exact isGraph _ _

theorem rank_step {x : Z} :
    x ∈ vonNeumann a ↔ ∃ i ∈ a.toZFSet, Sieve.sub x (vonNeumann i.rank) := by
  constructor
  · intro k
    refine ⟨x.rank.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr (mem_vonNeumann.mp k),?_⟩
    rw [Ordinal.rank_toZFSet]
    exact fun _ h => mem_vonNeumann.mpr (rank_lt_of_mem h)
  rintro ⟨i,h,p⟩
  have e := (rank_mono (show x ⊆ vonNeumann i.rank from p)).trans_eq (rank_vonNeumann _)
  exact mem_vonNeumann.mpr (e.trans_lt ((rank_lt_of_mem h).trans_eq (Ordinal.rank_toZFSet _)))

theorem cumulative : Sieve.cumulative World a.toZFSet X ↔ X = vonNeumann a := by
  constructor
  · rintro ⟨_,_,h,g,d,r⟩
    have p (i : Z) (k : Sieve.leOrd i a.toZFSet) (t : Z) (l : Sieve.atGraph h i t) :
        t = vonNeumann i.rank := by
      induction i using ZFSet.inductionOn generalizing t with
      | h i ih =>
        have o : i.IsOrdinal :=
          k.elim (fun e => e.symm ▸ isOrdinal_toZFSet _) (isOrdinal_toZFSet _).mem
        ext x
        rw [r i t l x,rank_step,o.toZFSet_rank_eq]
        constructor
        · rintro ⟨_,j,s,v,u,b⟩
          have hj := ((isOrdinal_toZFSet a).isTransitive)
          have w := ih j v (Or.inr (k.elim (fun q => q ▸ v) (fun q => hj _ q v))) s u
          exact ⟨j,v,w ▸ b⟩
        rintro ⟨j,v,b⟩
        have hj : Sieve.leOrd j a.toZFSet := Or.inr
          (k.elim (fun q => q ▸ v) (fun q => (isOrdinal_toZFSet _).isTransitive _ q v))
        obtain ⟨s,u,_⟩ := g.2.2 _ hj
        exact ⟨trivial,j,s,v,u,(ih j v hj s u).symm ▸ b⟩
    exact (p _ (.inl rfl) _ d).trans (congrArg _ (Ordinal.rank_toZFSet _))
  rintro rfl
  let X := insert a.toZFSet a.toZFSet
  let j (z : Z) := vonNeumann z.rank
  have g : Sieve.graph World (graphOn X j) (fun i => Sieve.leOrd i a.toZFSet) := by
    have w : Sieve.inside X = (fun i => Sieve.leOrd i a.toZFSet) :=
      funext fun _ => propext mem_insert_iff
    rw [←w]
    exact is_graphOn X j
  refine ⟨ord_iff.mpr ⟨trivial,isOrdinal_toZFSet _⟩,trivial,_,g,
    at_iff.mpr (pair_graphOn.mpr ⟨mem_insert _ _,by simp [j]⟩),?_⟩
  intro i t l x
  obtain ⟨hi,rfl⟩ := pair_graphOn.mp (at_iff.mp l)
  have o : i.IsOrdinal := (mem_insert_iff.mp hi).elim
    (fun h => h.symm ▸ isOrdinal_toZFSet _) (isOrdinal_toZFSet _).mem
  unfold j
  rw [rank_step,o.toZFSet_rank_eq]
  constructor
  · rintro ⟨b,h,q⟩
    have u : b ∈ X := mem_insert_iff.mpr (Or.inr ((mem_insert_iff.mp hi).elim
      (fun p => p ▸ h) (fun p => (isOrdinal_toZFSet _).isTransitive _ p h)))
    exact ⟨trivial,b,_,h,at_iff.mpr (pair_graphOn.mpr ⟨u,rfl⟩),q⟩
  rintro ⟨_,b,s,v,w,q⟩
  exact ⟨b,v,(pair_graphOn.mp (at_iff.mp w)).2 ▸ q⟩

end
end VerificationMaster
