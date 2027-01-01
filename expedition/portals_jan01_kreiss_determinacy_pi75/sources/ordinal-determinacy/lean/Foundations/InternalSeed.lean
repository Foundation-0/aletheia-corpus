import Foundations.SeedSeparation

/-! For each alphabet of the hierarchy, the internal trace of the
filter represents the seed test at every sufficiently high tower
with the comparison and representation properties. -/
namespace UniversalDet.Foundations.AtSeed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Berkeley
variable {M J X : Z} {δ : Ord} {s : OrdinaryTower M δ} {α : Type}

def Internal (J X : Z) (j : Image M) :=
  ∃ D ∈ J, ∃ E ∈ J, Represents J D E j (imageSupport j.map X)

theorem Internal.collect {j : Image M} {R : Test α} [Fintype α] {v : α → Z} {Y : Z}
    (i : Internal J X j) (m : ModelsZF M) (d : ModelsZF J) (sub : J ⊆ M)
    (c : Code R) (hy : Y ∈ J) (hv : InModel J v) :
    Y.sep (fun y => R (imageSupport j.map X) (j.map y) (j.map ∘ v)) ∈ J := by
  obtain ⟨_,hd,_,he,t⟩ := i
  exact separation m d sub hd he t c hy hv

theorem internal (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem)
    (sc : SupercompactIn M δ) (u : InvarianceAt s)
    (hx : X ∈ (N M).carrier) (a : Alphabet (N M).carrier X) (lt : X.rank < δ)
    (i : s.Index) : Internal (N M).carrier X (s.images i) := by
  have supply := h _ m cnt unb
  have high := abundant m.1 unb supply.hereditary
  have large := large_sections m cnt unb supply.hereditary sc s u.1.reps u.2.1
  have b := canonical_of_supply m cnt unb supply
  have w := at_tower m cnt unb h sc u
  obtain ⟨η,hd,k⟩ := a
  have e : X = sets M η.toZFSet := by
    ext x
    exact (k x).trans ((algebra_at m cnt unb supply.hereditary sc s u.1.reps u.2.1
      u.comparison η x).symm)
  subst X
  have v := sub M hd
  have t := sets_in m.1 v
  refine ⟨_,space_mem m.1 large v,_,filter_mem m high large v,s.domain _ t lt i,?_⟩
  intro A ha p
  rw [mem_inter,mem_filter,and_iff_left ha,and_iff_right (show A ⊆ _ ∧ A ∈ M from ⟨p,sub M ha⟩)]
  exact single_seed m cnt sc w b ⟨η,hd,k⟩ t lt ha p i

theorem choose (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem)
    (hx : X ∈ (N M).carrier) (a : Alphabet (N M).carrier X)
    {Y : Z} (hy : Y ∈ M) :
    ∃ δ : Ord, Y.rank < δ ∧ ∃ s : OrdinaryTower M δ, ∃ i : s.Index,
      Internal (N M).carrier X (s.images i) := by
  obtain ⟨β,l,k,v⟩ := Levy.larger m.1 (m.1.rankOrdinal (sub M hx)) (m.1.rankOrdinal hy)
  obtain ⟨δ,r,sc⟩ := unb _ v
  obtain ⟨s,w⟩ := h _ m cnt unb δ sc
  obtain ⟨i⟩ := s.system.some_index cnt
  exact ⟨δ,k.trans r,s,i,internal m cnt unb h sc w hx a (l.trans r) i⟩

end
end UniversalDet.Foundations.AtSeed
