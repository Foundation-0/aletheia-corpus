import Continuum.FamilyCollapse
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
local notation "proj₁" => Tower.values H P (graphOn C₀ π₁)
local notation "proj₂" => Tower.values H Q (graphOn C₀ π₂)
local notation "Z₀" => Tower.values H Q₀ (graphOn C₁ π₂)
local notation "E₀" => ⋃₀ Z₀
local notation "D₀" => Tower.values Λ Θ E₀
local notation "A₀" => readBits K₁ G T
local notation "N₀" => mark Λ Θ K₁ P Q₀ T
local notation "B₀" => demands Λ Θ P Q₀

theorem lift_test (w : World M α) (x : X ∈ M) (y : Y ∈ M) (s : Y ⊆ X)
    (f : e ∈ M) (v : Onto Λ Y e) (u : A ∈ M) (d : A ⊆ CountableIn M X)
    (sub : T ⊆ Λ) (k : ∀ i ∈ T, ∃ a ∈ A, RangeTest X e i a) (h : Meets M Λ T) :
    Meets M Y A := by
  let J := (Λ : Z).sep fun i => ∃ a ∈ A, RangeTest X e i a
  have m := w.model.1
  have j : J ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
        ∃ a ∈ v (some 0), RangeTest (v (some 1)) (v (some 2)) (v none) a) := by
      unfold RangeTest
      firstOrder
    exact c.sep m w.first.mem ![A,X,e] (by intro i; fin_cases i; exact u; exact x; exact f)
  have r : Reads Λ X e A J := fun _ i => mem_sep.trans (and_iff_right i)
  exact (reads_iff w.model w.count (unbounded_supercompacts m w.high) w.first x y s f v u d j r).mp
    (meets_mono h (fun i l => mem_sep.mpr ⟨sub l,k _ l⟩))

theorem reflects_at (b : Step M P R t α) (o : Collapse.Context M α β)
    (h : H ∈ M) (s : H ⊆ C₁) (w : Refines H S₁) (d : HitAll Λ H B₀)
    (l : ∀ x y, pair x y ∈ H → relates R r x)
    (g : Forcing.Generic M P R G) (k : r ∈ G) (a : T ∈ M)
    (z : Meets M Λ (readBits Λ H N₀)) : Meets V₁ D₀ A₀ := by
  obtain ⟨u,y,j,_,f⟩ := collapse_map b.base o h s w d
  have v := b.outer g
  have p := b.agree g
  have n := countable_in b.model.1 o.target
  have m := read_mem v.model.1 (p.sub n) (b.base.generic_mem g) (p.sub a)
  have eq := same_countable b.model.1 p.sub p.old o.target
  have tm := mark_mem b.model.1 b.first.mem o.target n b.base.order.conditions o.od.1 a
  have e := read_mem b.model.1 b.first.mem h tm
  exact lift_test v (p.sub o.target) (p.sub y) j (p.sub u) f m (by rw [eq]; exact sep_subset)
    sep_subset (below b.base o s w l g k) (survives p b.first.mem e z)

end
end CanonicalContinuum.Reflection
