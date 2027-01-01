import Continuum.CollapseRows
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

/-- Positive table. A single product condition certifies an entire range. -/
def mark (I X K P Q T : Z) :=
  filterPairs (prod I (prod P Q)) fun i z => ∃ p ∈ P, ∃ q ∈ Q,
    z = pair p q ∧ TotalAt i X q ∧ ∃ a ∈ K, pair a p ∈ T ∧ RangeTest X q i a

theorem mark_iff : pair i (pair p q) ∈ mark I X K P Q T ↔
    i ∈ I ∧ p ∈ P ∧ q ∈ Q ∧ TotalAt i X q ∧
      ∃ a ∈ K, pair a p ∈ T ∧ RangeTest X q i a := by
  rw [mark,pair_filterPairs,pair_mem_prod,pair_mem_prod]
  constructor
  · rintro ⟨⟨i,_,_⟩,p,h,q,k,e,v⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨i,h,k,v⟩
  exact fun ⟨l,h,k,v⟩ => ⟨⟨l,h,k⟩,_,h,_,k,rfl,v⟩

theorem mark_mem (m : ModelsZF M) (l : I ∈ M) (x : X ∈ M) (u : K ∈ M) (b : P ∈ M) (d : Q ∈ M)
    (w : T ∈ M) : mark I X K P Q T ∈ M := by
  have e : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      ∃ p ∈ v (some (some (some 2))), ∃ q ∈ v (some (some (some 3))),
      v none = pair p q ∧ TotalAt (v (some none)) (v (some (some (some 0)))) q ∧
      ∃ a ∈ v (some (some (some 1))), pair a p ∈ v (some (some (some 4))) ∧
        RangeTest (v (some (some (some 0)))) q (v (some none)) a) := by
    unfold TotalAt RangeTest
    firstOrder
  have v : InModel M ![X,K,P,Q,T] := by intro i; fin_cases i; exact x; exact u; exact b; exact d; exact w
  exact Long.filter_in m (m.product l (m.product b d)) e v (fun _ _ _ => Iff.rfl)

theorem expands (h : TotalAt i X q) (l : q ⊆ e) (u : UniqueValues e) :
    RangeTest X q i a ↔ RangeTest X e i a := by
  have r (j) (v : j ∈ i) (x : Z) : pair j x ∈ q ↔ pair j x ∈ e := by
    obtain ⟨y,_,w⟩ := h _ v
    exact ⟨fun k => l k,fun k => u (l w) k ▸ w⟩
  exact forall_congr' fun _ => forall_congr' fun _ =>
    iff_congr Iff.rfl (exists_congr fun _ => and_congr_right fun b => r _ b _)

theorem computed (b : Base M P R) (o : Collapse.Context M α β)
    (l : Λ ⊆ Θ) (g : Forcing.Generic M C₁ S₁ H) (v : UniqueValues (⋃₀ H₁)) :
    Reads Λ Θ (⋃₀ H₁) (readBits K G₁ T) (readBits Λ H (mark Λ Θ K P Q₀ T)) := by
  have z := projections b o.od.1 g
  intro i hi
  constructor
  · intro a
    obtain ⟨_,r,u,k⟩ := mem_sep.mp a
    rw [z] at u
    obtain ⟨p,h,q,j,rfl⟩ := mem_prod.mp u
    obtain ⟨_,_,_,f,x,y,m,n⟩ := mark_iff.mp k
    exact ⟨_,mem_sep.mpr ⟨y,_,h,m⟩,(expands f (fun _ k => mem_sUnion_of_mem k j) v).mp n⟩
  rintro ⟨x,y,n⟩
  obtain ⟨a,p,u,k⟩ := mem_sep.mp y
  obtain ⟨q,j,f⟩ := ready_generic b o l g hi
  have w : pair p q ∈ H := by rw [z]; exact pair_mem_prod.mpr ⟨u,j⟩
  obtain ⟨r,t⟩ := pair_mem_prod.mp (g.cond _ w)
  exact mem_sep.mpr ⟨hi,_,w,mark_iff.mpr ⟨hi,r,t,f,x,a,k,
    (expands f (fun _ k => mem_sUnion_of_mem k j) v).mpr n⟩⟩

end
end CanonicalContinuum.Reflection
