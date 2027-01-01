import Continuum.StationaryName
namespace CanonicalContinuum.Reflection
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
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂
local notation "Q₀" => Collapse.conditions M Λ Θ
local notation "C₁" => prod P Q₀
local notation "S₁" => pairOrder P R Q₀ C₁
local notation "H₁" => project Q₀ (reverse Q₀) H π₂
local notation "K₁" => CountableIn M Θ
local notation "W₁" => extension M G₁
local notation "W₂" => extension W₁ H₁
local notation "N₀" => mark Λ Θ K₁ P Q₀ T
local notation "A₀" => readBits K₁ G₁ T

theorem mark_positive (w : Step M P R t α) (o : Collapse.Context M α β)
    (l : Λ ⊆ Θ) (g : Forcing.Generic M C₁ S₁ H) (k : T ∈ M)
    (a : Meets W₁ Θ A₀) : Meets (extension M H) Λ (readBits Λ H N₀) := by
  obtain ⟨u,h⟩ := both_generics w.base o.od.1 g
  have v := w.outer u
  have b := w.base.ground u
  have z := w.collapse u o.target
  have c : Collapse.Context W₁ α β :=
    ⟨v.model,Collapse.first_big v.model v.first,b o.target,o.positive⟩
  have d : Step W₁ Q₀ (reverse Q₀) ∅ α := by
    have r : Step W₁ (Collapse.conditions W₁ Λ Θ)
      (reverse (Collapse.conditions W₁ Λ Θ)) ∅ α := ⟨v,c.base,c.greatest,c.closed⟩
    rwa [z] at r
  have e := d.outer h
  have sub := d.base.ground h
  have full : ⋃₀ H₁ ∈ W₂ ∧ Onto Λ Θ (⋃₀ H₁) := by
    apply c.union_generic
    rwa [z]
  have l₁ := countable_in w.model.1 o.target
  have aa : A₀ ∈ W₁ := read_mem v.model.1 (b l₁) (w.base.generic_mem u) (b k)
  have q := survives (d.agree h) (b o.target) aa a
  have D : A₀ ⊆ CountableIn W₂ Θ := by
    rw [same_countable v.model.1 sub (d.agree h).old (b o.target),
      same_countable w.model.1 b (w.agree u).old o.target]
    exact sep_subset
  have tm := mark_mem w.model.1 w.first.mem o.target l₁ w.base.order.conditions o.od.1 k
  have m := (rectangle w.base o.od.1).order
  have st := read_mem (m.zf g) (m.ground g w.first.mem) (m.generic_mem g) (m.ground g tm)
  have eq := double_extension w.base o.od.1 g
  rw [eq] at st ⊢
  exact (reads_iff e.model e.count (unbounded_supercompacts e.model.1 e.high) e.first
    (sub (b o.target)) (sub (b o.target)) (fun _ p => p) full.1 full.2
    (sub aa) D st (computed w.base o l g (isFunc_unique full.2.1))).mpr q

end
end CanonicalContinuum.Reflection
