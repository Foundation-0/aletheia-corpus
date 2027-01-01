import Continuum.HereditarySeed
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
namespace Point
variable (p : Point M α δ s)
include p

theorem project (b : E ∈ M) (a : y ∈ E) (d : D ∈ M) (k : e ∈ M) (t : Onto Λ D e)
    (u : Represents s (D ∩ X₀) h₀ r) (w : ∀ i, r ∈ (s.images i).map E) :
    ∃ f ∈ F₀, ∀ i, (score s Λ f i).toZFSet = r := by
  have m := p.model.1
  have z := countable_in m q.f.inside
  have mem := reindex_in m p.first.mem q.f.inside z b k q.vis a
  have fn := reindex_fn Λ e q.f.fn a
  have h := Long.lists_iff.mpr ⟨mem,fn⟩
  refine ⟨_,h,fun i => ?_⟩
  let j := s.images i
  have g := range_cut m j p.first.mem q.f.inside d k t
  have sub : D ∩ X₀ ⊆ X₀ := fun _ x => (mem_inter.mp x).2
  have v := sub_seed m s q.f.inside (m.intersection d q.f.inside) sub
    ((rank_mono sub).trans_lt q.f.small) i
  exact isFunc_unique (p.lifted b h i) (p.entry b h i)
    (reindexed (q := q) m j p.first.mem b k a (p.seed i) v g (u i) (w i))

theorem smaller (b : E ∈ M) (a : (E : Z).Nonempty) (h : Fixed s E)
    (d : D ∈ M) (k : ∃ e ∈ M, Onto Λ D e) (t : Cross.Hereditary s q)
    (m : s.Index) (z : r ∈ (s.images m).map E)
    (l : pair (imageSupport (s.images m).map (D ∩ X₀)) r ∈ (s.images m).map h₀) :
    ∃ f ∈ F₀, Constant (score s Λ) f ∧ ∀ i,
      pair (imageSupport (s.images i).map (D ∩ X₀)) (score s Λ f i).toZFSet ∈
        (s.images i).map h₀ := by
  obtain ⟨y,u⟩ := a
  obtain ⟨e,g,c⟩ := k
  obtain ⟨ξ,w⟩ := hereditary p.model t d
  have eq := isFunc_unique (lift p.model.1 (s.images m) (countable_in p.model.1 q.f.inside)
    q.hy q.vis q.f.fn) l (w m)
  obtain rfl := eq
  obtain ⟨f,bf,ef⟩ := p.project (q := q) b u d g c w (fun i => by rw [h i m]; exact z)
  refine ⟨_,bf,fun i j => Ordinal.toZFSet_injective ((ef i).trans (ef j).symm),fun i => ?_⟩
  rw [ef]
  exact w i

end Point
end
end CanonicalContinuum.Seeds
