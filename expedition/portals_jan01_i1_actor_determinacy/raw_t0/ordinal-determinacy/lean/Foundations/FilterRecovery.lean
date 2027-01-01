import Foundations.NamedCover
import UniversalDet.FixedTrace

/-! Recover the canonical alphabet from the section of the predicate
at its index. This uses the full space as a club and does not require
the identification of canonical sets with all internal subsets. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M C F : Z} {η : Ord} {ι : Type}

def Recovers (J F C : Z) :=
  ∀ x ∈ J, x ∈ C ↔ ∃ A ∈ F, ∃ a ∈ A, x ∈ a

theorem recovers_code (f c : ι) : Expressible (fun W v => Recovers W (v f) (v c)) := by
  unfold Recovers
  firstOrder

theorem space_mem (m : ModelsZF M) (large : LargeSections M) (hd : η.toZFSet ∈ M) :
    CountableIn M (sets M η.toZFSet) ∈ (N M).carrier := by
  obtain ⟨γ,lt,k,old⟩ := large _ hd
  exact into m k (small_space m k (component_ordinal m k hd) (Limit.Packing.sub lt.le) old)

theorem whole (m : ModelsZFC M) (high : Companion.Abundant M) (large : LargeSections M)
    (hd : η.toZFSet ∈ M) :
    CountableIn M (sets M η.toZFSet) ∈ traceFilter M η.toZFSet := by
  have c := sets_in m.1 hd
  have u := countable_in m.1 c
  obtain ⟨δ,lt,_,⟨s⟩⟩ := high _ (m.1.rankOrdinal c)
  have l := s.criterion _ c lt _ u (fun _ h => h) (s.domain _ c lt)
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨⟨fun _ h => h,u⟩,l⟩,space_mem m.1 large hd⟩

theorem recover_letters (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (hd : η.toZFSet ∈ M) (hc : C ∈ (N M).carrier) :
    Recovers (N M).carrier (traceFilter M η.toZFSet) C ↔ C = sets M η.toZFSet := by
  have h : Recovers (N M).carrier (traceFilter M η.toZFSet) (sets M η.toZFSet) := by
    intro x _
    constructor
    · intro k
      exact ⟨_,whole m high large hd,_,adjoin_countable m.1 (sets_in m.1 hd)
        (Fixed.empty_count m.1) k,mem_insert _ _⟩
    rintro ⟨A,hA,a,ha,u⟩
    have l := (mem_filter.mp (mem_inter.mp hA).1).1.1 ha
    exact (countable_parts l).2 u
  exact ⟨fun r => Names.determine (union_zf m high large) (sets_mem m.1 hd) hc h r,
    fun e => e.symm ▸ h⟩

theorem recover_filter (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (hd : η.toZFSet ∈ M) (hf : F ∈ (N M).carrier) :
    (∀ A ∈ (N M).carrier, A ∈ F ↔ (N M).predicate (pair η.toZFSet A)) ↔
      F = traceFilter M η.toZFSet := by
  have j := union_zf m high large
  have d := ordinals m.1 hd (isOrdinal_toZFSet _)
  have h (A : Z) (ha : A ∈ (N M).carrier) :
      A ∈ traceFilter M η.toZFSet ↔ (N M).predicate (pair η.toZFSet A) := by
    rw [traceFilter,mem_inter,predicate_iff m.1]
    exact ⟨fun l => ⟨j.ordered d ha,hd,isOrdinal_toZFSet _,l.1⟩,fun l => ⟨l.2.2.2,ha⟩⟩
  exact ⟨fun r => Names.determine j (filter_mem m high large hd) hf h r,fun e => e.symm ▸ h⟩

end
end UniversalDet.Foundations.Berkeley
