import Continuum.DoubleSeeds
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {q : Cross.Supported M δ} {e r : Z}
local notation "X₀" => q.f.support
local notation "U₀" => CountableIn M X₀
local notation "h₀" => q.f.graph

theorem cut_seed (m : ModelsZF M) (j : Image M) (x : X ∈ M) (b : D ∈ M) :
    Restricts (j.map X) (imageSupport j.map D) (imageSupport j.map (D ∩ X)) := by
  constructor
  · intro z hz
    obtain ⟨u,rfl⟩ := mem_range.mp hz
    have h := mem_inter.mp u.property
    exact ⟨(j.elem.mem (m.trans _ b h.1) x).mp h.2,mem_range.mpr ⟨⟨u.val,h.1⟩,rfl⟩⟩
  intro z hz t
  obtain ⟨u,rfl⟩ := mem_range.mp hz
  exact mem_range.mpr
    ⟨⟨u.val,mem_inter.mpr ⟨u.property,(j.elem.mem (m.trans _ b u.property) x).mpr t⟩⟩,rfl⟩

theorem range_cut (m : ModelsZF M) (j : Image M) (b : I ∈ M) (x : X ∈ M)
    (d : D ∈ M) (k : e ∈ M) (t : Onto I D e) :
    RangeTest (j.map X) (j.map e) (imageSupport j.map I) (imageSupport j.map (D ∩ X)) := by
  have z := range_image m j b d k t
  have a := cut_seed m j x d
  intro u l
  constructor
  · intro w
    have p := (a.1 u w).2
    obtain ⟨v,eq⟩ := mem_range.mp p
    subst u
    exact (z _ ((j.elem.mem (m.trans _ d v.property) d).mp v.property)).mp p
  rintro ⟨i,hi,r⟩
  have h := (pair_mem_prod.mp ((lift m j b d k t.1).1 r)).2
  exact a.2 _ ((z u h).mpr ⟨i,hi,r⟩) l

theorem reindexed (m : ModelsZF M) (j : Image M) (v : V ∈ M) (b : Y ∈ M)
    (k : e ∈ M) (a : y ∈ Y) {i₁ u : Z} (i : i₁ ∈ j.map V)
    (w : u ∈ j.map U₀) (test : RangeTest (j.map X₀) (j.map e) i₁ u)
    (t : pair u r ∈ j.map h₀) (l : r ∈ j.map Y) :
    pair i₁ r ∈ j.map (reindex V X₀ U₀ Y e h₀ y) := by
  let g := reindex V X₀ U₀ Y e h₀ y
  have z := countable_in m q.f.inside
  have p := reindex_in m v q.f.inside z b k q.vis a
  have c : Expressible (fun _ (z : Fin 7 → Z) =>
      ∀ i ∈ z 0, ∀ r ∈ z 3,
        Successor.Candidate (z 1) (z 2) (z 4) (z 5) i r → pair i r ∈ z 6) := by
    unfold Successor.Candidate RangeTest
    firstOrder
  have hv : InModel M ![V,X₀,U₀,Y,e,h₀,g] := by
    intro i; fin_cases i
    · exact v
    · exact q.f.inside
    · exact z
    · exact b
    · exact k
    · exact q.vis
    exact p
  exact (c.transfer j.elem m.trans j.trans _ hv).mp
    (fun _ u _ t h => reindex_iff.mpr ⟨u,t,.inl h⟩) _ i _ l ⟨_,w,test,t⟩

end
end CanonicalContinuum.Seeds
