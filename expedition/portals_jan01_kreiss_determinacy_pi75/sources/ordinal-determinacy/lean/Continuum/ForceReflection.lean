import Continuum.Together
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

def Success (M I X A B : Z) :=
  ∃ D ∈ M, I ⊆ D ∧ D ⊆ X ∧ (∃ e ∈ M, Onto I D e) ∧ Meets M D A ∧ Meets M D B

theorem requirements (b : Base M P R) (o : Collapse.Context M α β)
    (l : Λ ⊆ Θ) : DenseRows Λ C₁ S₁ B₀ := by
  intro i u z t
  obtain ⟨p,h,q,k,rfl⟩ := mem_prod.mp t
  obtain ⟨r,v,w,a⟩ := prepare o u l k
  exact ⟨_,pair_mem_prod.mpr ⟨h,v⟩,(rectangle_iff b o.od.1).mpr ⟨b.reflexive h,w⟩,
    demand_iff.mpr ⟨u,h,v,a⟩⟩

theorem force_both (w : Step M P R t α) (l : Directed.Bounded M P R α)
    (o : Collapse.Context M α β) (inc : Λ ⊆ Θ) (mm : TwoNames M α)
    (a : T ∈ M) (c : U ∈ M) (k : p ∈ P)
    (pos : ∀ G, Forcing.Generic M P R G → p ∈ G →
      Meets (extension M G) Θ (readBits K₁ G T) ∧ Meets (extension M G) Θ (readBits K₁ G U)) :
    ∃ r ∈ P, relates R r p ∧ ∀ G, Forcing.Generic M P R G → r ∈ G →
      Success (extension M G) Λ Θ (readBits K₁ G T) (readBits K₁ G U) := by
  have b := w.base
  have m := w.model.1
  have u := product_step w (show Step M Q₀ (reverse Q₀) ∅ α from
    ⟨w.toWorld,o.base,o.greatest,o.closed⟩)
  have d := demand_mem m o.row o.target b.order.conditions o.od.1
  have markM (S) (j : S ∈ M) := mark_mem m o.row o.target (countable_in m o.target)
    b.order.conditions o.od.1 j
  obtain ⟨F,h,e⟩ := mm _ _ _ u.base u.top u.closed _
    (pair_mem_prod.mpr ⟨k,o.greatest.1⟩) _ d (by unfold demands filterPairs; exact sep_subset)
    (requirements b o inc) _ (markM _ a) (by unfold mark filterPairs; exact sep_subset)
    _ (markM _ c) (by unfold mark filterPairs; exact sep_subset) (by
      intro H g z
      have i := (first b o.od.1).image g z
      rw [Validation.first_pair] at i
      obtain ⟨v,v'⟩ := pos _ ((first b o.od.1).generic g) i
      exact ⟨mark_positive w o inc g a v,mark_positive w o inc g c v'⟩)
  obtain ⟨H,j,z,s,hp,r,d₁,e₁,e₂⟩ := thin w.model w.first u.base.order.order d
    (markM _ a) (markM _ c) h e
  obtain ⟨y,v,f⟩ := common_lower b o.od.1 w.first l j s r z
  refine ⟨y,v,f _ _ hp,?_⟩
  intro G g k
  obtain ⟨u,i,t,b',n⟩ := collapse_map b o j s r d₁
  exact ⟨_,b.ground g i,b',t,⟨_,b.ground g u,n⟩,
    reflects_at w o j s r d₁ f g k a e₁,reflects_at w o j s r d₁ f g k c e₂⟩

end
end CanonicalContinuum.Reflection
