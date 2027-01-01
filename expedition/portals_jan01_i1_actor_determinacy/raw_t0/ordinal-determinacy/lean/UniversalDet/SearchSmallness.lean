import UniversalDet.SearchSizes

/-! No ordinal enumeration of a bounded rank can reach the critical point. -/
namespace UniversalDet.Search.Code.Bounds
noncomputable section
open ZFSet Limit.Hierarchy
variable {M G D F X : Z} {δ η ζ α : Ord} {j : Z → Z}
local notation "P₂" => ZFSet.pair

def Injects (D X F : Z) :=
  (∀ i ∈ D, ∃ x ∈ X, P₂ i x ∈ F) ∧
  ∀ i ∈ D, ∀ k ∈ D, ∀ x ∈ X, P₂ i x ∈ F → P₂ k x ∈ F → i = k

theorem bijection (e : El D ≃ El X) : Onto D X (letterZ e) ∧ Injects D X (letterZ e) := by
  have hit (i : Z) (hi : i ∈ D) :=
    (letterZ_at e ⟨i,hi⟩ _).mpr rfl
  refine ⟨⟨⟨?_,?_⟩,?_⟩,fun i hi => ⟨_,(e ⟨i,hi⟩).property,hit i hi⟩,?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := mem_range.mp hz
    exact pair_mem_prod.mpr ⟨i.property,(e i).property⟩
  · intro i hi
    exact ⟨_,hit i hi,fun y hy => ((letterZ_at e ⟨i,hi⟩ y).mp hy).symm⟩
  · intro x hx
    obtain ⟨i,h⟩ := e.surjective ⟨x,hx⟩
    exact ⟨_,i.property,(letterZ_at e i x).mpr (congrArg Subtype.val h)⟩
  · intro i hi k hk x _ a b
    have eq := ((letterZ_at e ⟨i,hi⟩ x).mp a).trans ((letterZ_at e ⟨k,hk⟩ x).mp b).symm
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))

theorem misses (m : ModelsZF M) (hδ : δ.toZFSet ∈ rankIn M η)
    (e : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j)
    (jump : MovesPast j δ η) {i : Z} (hi : i ∈ rankIn M η) (o : i.IsOrdinal)
    (h : δ.toZFSet ∈ j δ.toZFSet) : j i ≠ δ.toZFSet := by
  intro eq
  rcases o.mem_trichotomous (isOrdinal_toZFSet δ) with a|a|a
  · obtain ⟨β,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
    exact hb.ne (Ordinal.toZFSet_injective ((jump.1 β hb).symm.trans eq))
  · rw [a] at eq
    exact ZFSet.mem_irrefl _ (eq ▸ h)
  · have k := Iteration.maps_ordinal e (rankIn_trans m.trans η) (rankIn_trans m.trans ζ) hi o
    have b := k.mem_trans h ((e.mem hδ hi).mp a)
    exact ZFSet.mem_irrefl _ (eq ▸ b)

theorem bounded_domain (m : ModelsZF M) (h : ExtendibleIn M δ) (ha : α < δ)
    (hd : D ∈ M) (o : D.IsOrdinal) (hf : F ∈ M)
    (surj : Onto D (rankIn M α) F) (inj : Injects D (rankIn M α) F) : D.rank < δ := by
  by_contra! bad
  have hδ := h.2.1.1
  obtain ⟨G,hg,hc⟩ := entries m hδ
    (fun _ hb => built m (m.trans _ hδ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)))
  let a := ({δ.toZFSet,G} : Z)
  let b := ({D,F} : Z)
  let η := ({a,b} : Z).rank
  have hm := m.pair _ (m.pair _ hδ _ hg) _ (m.pair _ hd _ hf)
  have ma : a ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.pair _ hδ _ hg,rank_lt_of_mem (show a ∈ ({a,b} : Z) by simp)⟩
  have mb : b ∈ rankIn M η := rankIn_iff.mpr
    ⟨m.pair _ hd _ hf,rank_lt_of_mem (show b ∈ ({a,b} : Z) by simp)⟩
  have src := rankIn_trans m.trans η
  have ds := src _ ma (show δ.toZFSet ∈ a by simp [a])
  have gs := src _ ma (show G ∈ a by simp [a])
  have dm := src _ mb (show D ∈ b by simp [b])
  have fm := src _ mb (show F ∈ b by simp [b])
  have lt := (Ordinal.rank_toZFSet δ).symm.trans_lt (rankIn_iff.mp ds).2
  obtain ⟨ζ,j,_,_,e,jump⟩ := h.2.2 η lt (m.rankOrdinal hm)
  have dst := rankIn_trans m.trans ζ
  have mov := (Iteration.maps_ordinal e src dst ds (isOrdinal_toZFSet _)).mem_trans
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) jump.2
  have gap : δ.toZFSet ∈ j D := by
    rcases bad.eq_or_lt with hi|hi
    · rwa [← o.toZFSet_rank_eq,← hi]
    · have h' : δ.toZFSet ∈ D := by
        rw [← o.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
      exact (Iteration.maps_ordinal e src dst dm o).mem_trans mov ((e.mem ds dm).mp h')
  have xm := rankIn_iff.mpr ⟨(hc _ ha).1,(rankIn_le M α).trans_lt (ha.trans lt)⟩
  have code : Expressible (fun _ (v : Fin 3 → Z) => Injects (v 0) (v 1) (v 2)) := by
    unfold Injects
    firstOrder
  have hv : InModel (rankIn M η) ![D,rankIn M α,F] :=
    by intro i; fin_cases i; exact dm; exact xm; exact fm
  have inj' : Injects (j D) (j (rankIn M α)) (j F) :=
    (code.transfer e src dst _ hv).mp inj
  rw [fixed_levels m hc lt ds gs e jump ha] at inj'
  obtain ⟨x,hx,hp⟩ := inj'.1 _ gap
  obtain ⟨i,hi,k⟩ := surj.2 _ hx
  have ent := e.entry src dst fm k
  have mem := rankIn_iff.mp hx
  rw [fixed_points m hc lt ds gs e jump mem.1 (mem.2.trans ha)] at ent
  have im := src _ dm hi
  exact misses m ds e jump im (o.mem hi) mov
    (inj'.2 _ ((e.mem im dm).mp hi) _ gap _ hx ent hp)

theorem small_rank (m : ModelsZFC M) (h : ExtendibleIn M δ) (ha : α < δ) :
    ∃ β < δ, ∃ f ∈ M, Onto β.toZFSet (rankIn M α) f := by
  have hr := m.1.rank_mem (m.1.trans _ h.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))
  obtain ⟨D,hd,o,e,he⟩ := Listing.wellorder m.1 m.2 hr
  obtain ⟨surj,inj⟩ := bijection e
  exact ⟨D.rank,bounded_domain m.1 h ha hd o he surj inj,_,he,by rwa [o.toZFSet_rank_eq]⟩

end
end UniversalDet.Search.Code.Bounds
