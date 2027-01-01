import Continuum.ProductExtension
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

def TotalAt (I X q : Z) := ∀ i ∈ I, ∃ y ∈ X, pair i y ∈ q

def Ready (L X i q : Z) := TotalAt i X q ∧ ∃ j ∈ L, pair j i ∈ q

theorem fill (o : Collapse.Context M α β) (h : i ∈ Λ) (w : p ∈ Q₀) :
    ∃ q ∈ Q₀, relates (reverse Q₀) q p ∧ TotalAt i Θ q := by
  have m := o.model.1
  have y : (0 : UniversalDet.Ord).toZFSet ∈ Θ := Ordinal.toZFSet_mem_toZFSet_iff.mpr o.positive
  let L := i.sep fun j => ∀ x ∈ Θ, pair j x ∉ p
  let B : Z := {(0 : UniversalDet.Ord).toZFSet}
  have l : L ∈ M := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ x ∈ v (some 0), pair (v none) x ∉ v (some 1)) := by firstOrder
    exact e.sep m (m.trans _ o.row h) ![Θ,p] (by
      intro j; fin_cases j; exact o.target; exact (Collapse.mem.mp w).1.2)
  have b : prod L B ∈ Q₀ := by
    refine Collapse.mem.mpr ⟨⟨?_,m.product l (m.sing (m.trans _ o.target y))⟩,?_,i,h,?_⟩
    · intro z hz
      obtain ⟨j,k,u,a,rfl⟩ := mem_prod.mp hz
      obtain rfl := mem_singleton.mp a
      exact pair_mem_prod.mpr ⟨(isOrdinal_toZFSet α).mem_trans (mem_sep.mp k).1 h,y⟩
    · intro j x z r s
      exact (mem_singleton.mp (pair_mem_prod.mp r).2).trans
        (mem_singleton.mp (pair_mem_prod.mp s).2).symm
    exact fun _ _ _ _ r => (mem_sep.mp (pair_mem_prod.mp r).1).1
  have z := Collapse.unite m w b (fun _ _ _ k t => (mem_sep.mp (pair_mem_prod.mp t).1).2 _
    (pair_mem_prod.mp ((Collapse.mem.mp w).1.1 k)).2 k)
  refine ⟨_,z,reverse_mem.mpr ⟨z,w,fun _ k => mem_union.mpr (.inl k)⟩,?_⟩
  intro j e
  by_cases v : ∃ x ∈ Θ, pair j x ∈ p
  · obtain ⟨x,a,k⟩ := v
    exact ⟨x,a,mem_union.mpr (.inl k)⟩
  have j₁ : j ∈ L := mem_sep.mpr ⟨e,fun x a g => v ⟨x,a,g⟩⟩
  exact ⟨_,y,mem_union.mpr (.inr (pair_mem_prod.mpr ⟨j₁,mem_singleton.mpr rfl⟩))⟩

theorem prepare (o : Collapse.Context M α β) (h : i ∈ Λ) (l : Λ ⊆ Θ) (w : p ∈ Q₀) :
    ∃ q ∈ Q₀, relates (reverse Q₀) q p ∧ Ready Λ Θ i q := by
  obtain ⟨c,m,k,t⟩ := fill o h w
  obtain ⟨a,b,r⟩ := (Collapse.mem.mp m).2.2
  have j (z) (e : pair a z ∈ c) : False :=
    mem_irrefl _ (r _ b _ (pair_mem_prod.mp ((Collapse.mem.mp m).1.1 e)).2 e)
  obtain ⟨q,n,u,v⟩ := o.add m b (l h) j
  refine ⟨_,n,o.base.chain v k,?_,a,b,u⟩
  intro i w
  obtain ⟨x,s,y⟩ := t _ w
  exact ⟨x,s,(reverse_mem.mp v).2.2 y⟩

end
end CanonicalContinuum.Reflection
