import Continuum.ShiftIndex

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet

theorem triple_computed (m : ModelsZF M) (h : ι₀ ∈ M) :
    process tripleRule M ∅ ι₀ = (3*i).toZFSet := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply process_eq triple_code m m.empty (isOrdinal_toZFSet _) h (scale_mem m h)
    constructor
    · rcases Stages.branch i with rfl|⟨j,rfl⟩|l
      · exact .inl ⟨.inl (Stages.vacant_iff.mpr rfl),by rw [mul_zero]⟩
      · have w := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ j)
        have v := m.trans _ h w
        have x := scale_mem m v
        exact .inr ⟨_,w,(Stages.last_iff (lt_succ j)).mpr rfl,_,x,
          pair_graphOn.mpr ⟨w,(ih j (lt_succ _) v).symm⟩,_,succ_mem m x,_,succ_mem m (succ_mem m x),
          step_ordinal.mpr rfl,step_ordinal.mpr rfl,step_ordinal.mpr (by rw [next_block])⟩
      · exact .inl ⟨.inr ((Limit.noLast_iff i).mpr l),by rw [fixed l]⟩
    rintro y _ (⟨n,rfl⟩|⟨j,u,e,x,_,f,a,_,b,_,s,t,p⟩)
    · rcases n with z|l
      · rw [Stages.vacant_iff.mp z, mul_zero]
      · rw [fixed ((Limit.noLast_iff i).mp l)]
    obtain ⟨j,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
    rw [(pair_graphOn.mp f).2, ih j l (m.trans _ h u)] at s
    obtain rfl := step_ordinal.mp s
    obtain rfl := step_ordinal.mp t
    rw [← (Stages.last_iff l).mp e,next_block]
    exact step_ordinal.mp p

def Scale (M b x : Z) :=
  Listing.OrdinalTest b ∧ ∃ z ∈ M, Stages.Vacant z ∧ Recurrence.Value tripleRule M z b x

theorem scale_code (b x : ι) : Expressible (fun M v => Scale M (v b) (v x)) := by
  unfold Scale Listing.OrdinalTest Stages.Vacant
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Recurrence.value_code triple_code

theorem scale_iff (m : ModelsZF M) (hb : b ∈ M) (hx : x ∈ M) :
    Scale M b x ↔ ∃ i : Ord, b = i.toZFSet ∧ x = (3*i).toZFSet := by
  constructor
  · rintro ⟨o,z,hz,l,e⟩
    have eq : z = ∅ := by
      ext t
      exact iff_of_false (fun v => l ⟨t,v,rfl⟩) (notMem_empty _)
    subst z
    have r := Listing.ordinal_iff.mp o
    have k := (value_iff triple_code m m.empty r hb hx).mp e
    refine ⟨b.rank,r.toZFSet_rank_eq.symm,k.trans ?_⟩
    simpa only [r.toZFSet_rank_eq] using triple_computed (i := b.rank) m (by rwa [r.toZFSet_rank_eq])
  rintro ⟨i,rfl,rfl⟩
  exact ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,m.empty,
    fun ⟨y,h,_⟩ => notMem_empty y h,
    (value_iff triple_code m m.empty (isOrdinal_toZFSet _) hb hx).mpr (triple_computed m hb).symm⟩

end
end CanonicalContinuum.Flat.Shift
