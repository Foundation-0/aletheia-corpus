import Continuum.SSPFormula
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
open UniversalDet.Foundations.OrderTest
variable {φ : Form (Fin 4)} {σ : Z → Z}

def Table (M I P T : Z) :=
  ∀ z ∈ T, ∃ i ∈ I, ∃ j ∈ I, ∃ p ∈ P, ∃ v ∈ M, v = pair j p ∧ z = pair i v

def MeetsAll (M I P R D T H : Z) :=
  (∃ p ∈ H, p = p) ∧ (∀ p ∈ H, p ∈ P) ∧ Refines H R ∧
    (∀ p ∈ H, ∀ q ∈ P, relates R p q → q ∈ H) ∧
    HitAll I H D ∧ EvaluatesAll M I P T H

def Instance (M w I P R : Z) :=
  Validation.Ordered P R → (∃ p ∈ P, p = p) → Safe M w I P R →
    ∀ D ∈ M, (∀ z ∈ D, ∃ i ∈ I, ∃ p ∈ P, z = pair i p) → DenseRows I P R D →
    ∀ T ∈ M, Table M I P T → Every M P R namesφ I P T →
    ∃ H ∈ M, MeetsAll M I P R D T H

def Internal (M w I : Z) :=
  Rows.NextTest M w I ∧ ∀ P ∈ M, ∀ R ∈ M, Instance M w I P R

theorem meets_all_code (i p r d t h : ι) :
    Expressible (fun M v => MeetsAll M (v i) (v p) (v r) (v d) (v t) (v h)) := by
  unfold MeetsAll Refines relates HitAll
  iterate 5 apply Expressible.conj (by firstOrder)
  exact evaluates_code _ _ _ _

theorem instance_code (w i p r : ι) :
    Expressible (fun M v => Instance M (v w) (v i) (v p) (v r)) := by
  unfold Instance Validation.Ordered DenseRows relates Table
  iterate 2 apply Expressible.impl (by firstOrder)
  apply Expressible.impl (safe_code _ _ _ _)
  apply Expressible.univ
  iterate 2 apply Expressible.impl (by firstOrder)
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (every_code _ _ _ _ _ _)
  apply Expressible.bound
  exact meets_all_code _ _ _ _ _ _

theorem internal_code (w i : ι) :
    Expressible (fun M v => Internal M (v w) (v i)) := by
  unfold Internal
  apply Expressible.conj (Rows.next_code _ _)
  iterate 2 apply Expressible.univ
  exact instance_code _ _ _ _

theorem table_iff (m : ModelsZF M) (i : I ∈ M) (p : P ∈ M) :
    Table M I P T ↔ T ⊆ prod I (prod I P) := by
  constructor
  · intro h z u
    obtain ⟨a,j,b,k,c,l,_,_,rfl,rfl⟩ := h z u
    exact pair_mem_prod.mpr ⟨j,pair_mem_prod.mpr ⟨k,l⟩⟩
  intro h z u
  obtain ⟨a,j,y,d,rfl⟩ := mem_prod.mp (h u)
  obtain ⟨b,k,c,l,rfl⟩ := mem_prod.mp d
  exact ⟨a,j,b,k,c,l,_,m.trans _ (m.product i p) d,rfl,rfl⟩

theorem meets_all_iff (m : ModelsZF M) (i : Λ ∈ M) (p : P ∈ M) :
    MeetsAll M Λ P R D T H ↔ FilterOn P R H ∧ HitAll Λ H D ∧
      ∀ j ∈ Λ, Stationary M α (readBits Λ H (row Λ P T j)) := by
  constructor
  · rintro ⟨⟨q,f,_⟩,s,r,u,h,e⟩
    exact ⟨⟨⟨q,f⟩,fun _ a => s _ a,r,u⟩,h,(evaluates_iff m i p).mp e⟩
  rintro ⟨⟨⟨q,f⟩,s,r,u⟩,h,e⟩
  exact ⟨⟨q,f,rfl⟩,fun _ a => s a,r,u,h,(evaluates_iff m i p).mpr e⟩

end
end CanonicalContinuum.Reflection
