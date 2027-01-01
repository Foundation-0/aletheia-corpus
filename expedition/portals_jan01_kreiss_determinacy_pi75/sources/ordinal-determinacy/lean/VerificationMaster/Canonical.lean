import VerificationMaster.Transport

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

theorem many (m : ModelsZFC M) :
    Sieve.properClass (Sieve.inside M) (Sieve.supercompact (Sieve.inside M)) ↔
      UnboundedSupercompacts M := by
  constructor
  · intro p α a
    obtain ⟨k,o,h,s⟩ := p _ (ord_iff.mpr ⟨a,isOrdinal_toZFSet _⟩)
    obtain ⟨κ,rfl⟩ : ∃ κ : Ord, κ.toZFSet = k := ⟨_,(ord_iff.mp o).2.toZFSet_rank_eq⟩
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp h,SC.toSmall m s⟩
  intro u a h
  obtain ⟨w,o⟩ := ord_iff.mp h
  obtain ⟨α,rfl⟩ : ∃ α : Ord, α.toZFSet = a := ⟨_,o.toZFSet_rank_eq⟩
  obtain ⟨κ,v,s⟩ := u _ w
  exact ⟨_,ord_iff.mpr ⟨s.2.1.1,isOrdinal_toZFSet _⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr v,SC.fromSmall m.1 s⟩

theorem canonical (m : ModelsZFC M) (u : UnboundedSupercompacts M) (hy : Y ∈ M) (o : Y.IsOrdinal) :
    Sieve.canonicalSet (Sieve.inside M) Y A ↔ A ∈ Berkeley.sets M Y := by
  rw [Berkeley.mem_sets]
  constructor
  · rintro ⟨a,q,h⟩
    obtain ⟨δ,k,s⟩ := u Y.rank (o.toZFSet_rank_eq.symm ▸ hy)
    have l : Y ∈ δ.toZFSet := o.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr k
    exact ⟨⟨q,a⟩,(test m u s hy o a q).mp (h _ (SC.fromSmall m.1 s) l)⟩
  rintro ⟨⟨q,a⟩,h⟩
  refine ⟨a,fun _ k => q k,?_⟩
  intro d s _
  obtain ⟨δ,rfl⟩ : ∃ δ : Ord, δ.toZFSet = d := ⟨_,(ord_iff.mp s.1.1.1).2.toZFSet_rank_eq⟩
  exact (test m u (SC.toSmall m s) hy o a q).mpr h

theorem seeds (m : ModelsZFC M) (u : UnboundedSupercompacts M) (hy : Y ∈ M) (o : Y.IsOrdinal) :
    Sieve.collect C (Sieve.canonicalSet (Sieve.inside M) Y) ↔ C = Berkeley.sets M Y :=
  ⟨fun p => ZFSet.ext fun _ => (p _).trans (canonical m u hy o),
    fun p => p.symm ▸ fun _ => (canonical m u hy o).symm⟩

theorem filter (m : ModelsZF M) (hy : Y ∈ M) :
    Sieve.clubFilter (Sieve.inside M) (Berkeley.sets M Y) A ↔ A ∈ Berkeley.filter M Y := by
  have x := Berkeley.sets_in m hy
  rw [Berkeley.mem_filter]
  constructor
  · rintro ⟨a,b,C,h,s⟩
    exact ⟨⟨fun _ p => (small_iff m x).mp (b _ p),a⟩,C,(club_iff m x).mp h,s⟩
  rintro ⟨⟨b,a⟩,C,h,s⟩
  exact ⟨a,fun _ p => (small_iff m x).mpr (b p),C,(club_iff m x).mpr h,fun _ p => s p⟩

end
end VerificationMaster.GH
