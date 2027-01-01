import Continuum.PrepareCollapse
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

/-- A row of dense requirements at each countable ordinal. -/
def demands (I X P Q : Z) :=
  filterPairs (prod I (prod P Q)) fun i z =>
    ∃ p ∈ P, ∃ q ∈ Q, z = pair p q ∧ Ready I X i q

theorem demand_iff : pair i (pair p q) ∈ demands I X P Q ↔
    i ∈ I ∧ p ∈ P ∧ q ∈ Q ∧ Ready I X i q := by
  rw [demands,pair_filterPairs,pair_mem_prod,pair_mem_prod]
  constructor
  · rintro ⟨⟨i,_,_⟩,p,h,q,k,e,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨i,h,k,v⟩
  exact fun ⟨l,h,k,v⟩ => ⟨⟨l,h,k⟩,_,h,_,k,rfl,v⟩

theorem demand_mem (m : ModelsZF M) (l : I ∈ M) (x : X ∈ M) (b : P ∈ M) (d : Q ∈ M) :
    demands I X P Q ∈ M := by
  have e : Expressible (fun _ (v : Three (Fin 4) → Z) =>
      ∃ p ∈ v (some (some (some 2))), ∃ q ∈ v (some (some (some 3))),
      v none = pair p q ∧ Ready (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some none)) q) := by
    unfold Ready TotalAt
    firstOrder
  have u : InModel M ![I,X,P,Q] := by intro i; fin_cases i; exact l; exact x; exact b; exact d
  exact Long.filter_in m (m.product l (m.product b d)) e u (fun _ _ _ => Iff.rfl)

theorem ready_generic (b : Base M P R) (o : Collapse.Context M α β)
    (l : Λ ⊆ Θ) (g : Forcing.Generic M C₁ S₁ H) (h : i ∈ Λ) :
    ∃ q ∈ H₁, TotalAt i Θ q := by
  let D := (C₁).sep fun z => pair i z ∈ demands Λ Θ P Q₀
  have m := b.model
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) => pair (v (some 0)) (v none) ∈ v (some 1)) :=
    by firstOrder
  let a := rectangle b o.od.1
  have d : D ∈ M := e.sep m a.points ![i,demands Λ Θ P Q₀] (by
    intro k; fin_cases k
    · exact m.trans _ o.row h
    exact demand_mem m o.row o.target b.order.conditions o.od.1)
  obtain ⟨z,j,k⟩ := a.order.meet g d (by
    intro z u
    obtain ⟨p,r,q,s,rfl⟩ := mem_prod.mp (g.cond _ u)
    obtain ⟨c,f,t,v⟩ := prepare o h l s
    exact ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨r,f⟩,demand_iff.mpr ⟨h,r,f,v⟩⟩,
      (rectangle_iff b o.od.1).mpr ⟨b.reflexive r,t⟩⟩)
  obtain ⟨p,_,q,_,rfl⟩ := mem_prod.mp (g.cond _ j)
  have w := (second b o.od.1 g).image (exact_data (first b o.od.1) g).generic j
  rw [Coding.second_pair] at w
  exact ⟨_,w,(demand_iff.mp (mem_sep.mp k).2).2.2.2.1⟩

end
end CanonicalContinuum.Reflection
