import UniversalDet.IterationRestrict
import UniversalDet.LimitRankInternal

/-! Extraction of the true rank ordinal inside a transitive ZF model
and transport of the hierarchy by elementary maps. -/
namespace UniversalDet
open ZFSet Limit.Hierarchy
noncomputable section
variable {M N W X x : Z} {S : Z → Prop} {j : Z → Z} {a b : Ord}

namespace Iteration

def RankIs (W x a : Z) : Prop :=
  (∀ u ∈ a, ∀ v ∈ u, v ∈ a ∧ ∀ w ∈ v, w ∈ u) ∧
    ∃ R ∈ W, Value W a R ∧ (∀ y ∈ x, y ∈ R) ∧ x ∉ R

theorem rank_is {α : Type} (i k : α) :
    Expressible (fun V v => RankIs V (v i) (v k)) := by
  unfold RankIs
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply code_value
  · firstOrder

theorem rankIs_iff (m : ModelsZF M) (hx : x ∈ M) (hX : X ∈ M) :
    RankIs M x X ↔ X = x.rank.toZFSet := by
  constructor
  · rintro ⟨h,R,hr,he,hs,hn⟩
    have ht := ((ordinal_iff X).mpr h).toZFSet_rank_eq
    have hval : Value M X.rank.toZFSet R := by rwa [ht]
    obtain rfl := value_eq m.trans hr hval
    have hle := (subset_rank m.trans hx).mp hs
    have hh : X.rank ≤ x.rank := le_of_not_gt (fun hh => hn (rankIn_iff.mpr ⟨hx,hh⟩))
    exact ht.symm.trans (congrArg Ordinal.toZFSet (le_antisymm hh hle))
  · rintro rfl
    obtain ⟨hr,hval⟩ := built m hX
    exact ⟨(ordinal_iff _).mp (isOrdinal_toZFSet _),_,hr,hval,
      (subset_rank m.trans hx).mpr le_rfl,fun h => lt_irrefl _ (rankIn_iff.mp h).2⟩

end Iteration

theorem ModelsZF.rankOrdinal (m : ModelsZF M) (hx : x ∈ M) : x.rank.toZFSet ∈ M := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    let v : Fin 0 → Z := Fin.elim0
    have hv : InModel M v := fun i => Fin.elim0 i
    have total : ∀ y ∈ x, ∃! a, a ∈ M ∧ Iteration.RankIs M y a := by
      intro y hy
      have h := m.trans _ hx hy
      have hi := ih _ hy h
      exact ⟨_,⟨hi,(Iteration.rankIs_iff m h hi).mpr rfl⟩,
        fun a ha => (Iteration.rankIs_iff m h ha.1).mp ha.2⟩
    obtain ⟨A,hA,h⟩ := (Iteration.rank_is (some none) none).repl m hx v hv total
    have hmem : ∀ a, a ∈ A ↔ ∃ y ∈ x, a = y.rank.toZFSet := by
      intro a
      rw [h]
      constructor
      · rintro ⟨ha,y,hy,he⟩
        exact ⟨y,hy,(Iteration.rankIs_iff m (m.trans _ hx hy) ha).mp he⟩
      · rintro ⟨y,hy,rfl⟩
        have hm := m.trans _ hx hy
        have hi := ih _ hy hm
        exact ⟨hi,y,hy,(Iteration.rankIs_iff m hm hi).mpr rfl⟩
    have eq : x.rank.toZFSet = A ∪ ⋃₀ A := by
      ext z
      rw [mem_union]
      constructor
      · intro hz
        obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        by_contra! neg
        apply (not_le_of_gt hα)
        rw [rank_le_iff]
        intro y hy
        have hya := (hmem _).mpr ⟨y,hy,rfl⟩
        exact lt_of_not_ge fun he => (he.eq_or_lt.elim
          (fun eq => neg.1 ((congrArg Ordinal.toZFSet eq).symm ▸ hya))
          (fun lt => neg.2 (mem_sUnion_of_mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) hya)))
      · rintro (hz|hz)
        · obtain ⟨y,hy,rfl⟩ := (hmem _).mp hz
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem hy)
        · obtain ⟨a,ha,hza⟩ := mem_sUnion.mp hz
          obtain ⟨y,hy,rfl⟩ := (hmem _).mp ha
          exact (isOrdinal_toZFSet x.rank).mem_trans hza
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem hy))
    rw [eq]
    exact m.un hA (m.union _ hA)

namespace Iteration

theorem map_rankIn (e : Elementary S M N j) (m : ModelsZF M)
    (hn : N.IsTransitive) (ha : a.toZFSet ∈ M) :
    j (rankIn M a) = rankIn N (j a.toZFSet).rank := by
  obtain ⟨hr,hv⟩ := built m ha
  let v := ![a.toZFSet,rankIn M a]
  have h : InModel M v := by
    intro i
    fin_cases i
    · exact ha
    · exact hr
  have hval : Value N (j a.toZFSet) (j (rankIn M a)) :=
    ((code_value 0 1).transfer e m.trans hn v h).mp hv
  apply value_eq hn (e.maps hr)
  rwa [(maps_ordinal e m.trans hn ha (isOrdinal_toZFSet _)).toZFSet_rank_eq]

theorem map_rank (e : Elementary S M N j) (m : ModelsZF M)
    (n : ModelsZF N) (hx : x ∈ M) :
    j x.rank.toZFSet = (j x).rank.toZFSet := by
  have hr := m.rankOrdinal hx
  let v := ![x,x.rank.toZFSet]
  have h : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hr
  exact (rankIs_iff n (e.maps hx) (e.maps hr)).mp
    (((rank_is 0 1).transfer e m.trans n.trans v h).mp ((rankIs_iff m hx hr).mpr rfl))

theorem rank_restrict (e : Elementary S M N j) (m : ModelsZF M)
    (hn : N.IsTransitive) (ha : a.toZFSet ∈ M) :
    Elementary (fun _ => False) (rankIn M a) (rankIn N (j a.toZFSet).rank) j := by
  rw [← map_rankIn e m hn ha]
  exact restriction e m.trans hn (m.rank_mem ha)

end Iteration
end
end UniversalDet
