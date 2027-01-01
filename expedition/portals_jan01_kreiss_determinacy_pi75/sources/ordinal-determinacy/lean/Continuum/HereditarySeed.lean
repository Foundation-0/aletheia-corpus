import Continuum.RangeCut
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

theorem hereditary (m : ModelsZFC M) (her : Cross.Hereditary s q) (d : D ∈ M) :
    ∃ ξ : UniversalDet.Ord, Represents s (D ∩ X₀) h₀ ξ.toZFSet := by
  let L := D ∩ X₀
  have u : L ⊆ X₀ := fun _ k => (mem_inter.mp k).2
  have z := (rank_mono u).trans_lt q.f.small
  have a := m.1.intersection d q.f.inside
  have w := (Validation.basic m.1.trans (Validation.finite_of_zfc m)).identity a
  let g := graphOn L id
  have f : Onto L L g := by
    refine ⟨⟨?_,fun i h => ⟨i,pair_graphOn.mpr ⟨h,rfl⟩,fun _ l => (pair_graphOn.mp l).2⟩⟩,
      fun i h => ⟨i,h,pair_graphOn.mpr ⟨h,rfl⟩⟩⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hi,hi⟩
  have b : IsFunc L X₀ g := by
    refine ⟨?_,f.1.2⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hi,u hi⟩
  obtain ⟨y,l⟩ := q.ne
  obtain ⟨ξ,c⟩ := her _ a z _ w b y l
  refine ⟨ξ,fun k => ?_⟩
  let j := s.images k
  have h := countable_in m.1 q.f.inside
  have v := countable_in m.1 a
  have dom := sub_seed m.1 s q.f.inside a u z k
  have fn := lift m.1 j h q.hy q.vis q.f.fn
  obtain ⟨r,t,_⟩ := fn.2 _ dom
  have range := range_cut m.1 j a q.f.inside a w f
  have eq : L ∩ X₀ = L :=
    ZFSet.ext fun _ => ⟨fun i => (mem_inter.mp i).1,fun i => mem_inter.mpr ⟨i,u i⟩⟩
  change RangeTest _ _ _ (imageSupport j.map (L ∩ X₀)) at range
  rw [eq] at range
  have p := reindexed (q := q) m.1 j v q.hy w l (s.domain _ a z k) dom range t
    (pair_mem_prod.mp (fn.1 t)).2
  have mem := reindex_in m.1 v q.f.inside h q.hy w q.vis l
  have act := lift m.1 j v q.hy mem (reindex_fn _ _ q.f.fn l)
  obtain rfl := isFunc_unique act p (c k)
  exact t

end
end CanonicalContinuum.Seeds
