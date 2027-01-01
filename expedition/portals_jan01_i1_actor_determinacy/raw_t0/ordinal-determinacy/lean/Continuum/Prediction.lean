import Continuum.CofinalTables
namespace CanonicalContinuum.Recovery
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet

def Dictionary (M T D U : Z) := ∀ Y ∈ M, Y ⊆ D → ∃ y ∈ T, slot D U y = Y

def outputAt (M K D R U i x y : Z) := ∃ t ∈ D, AtIndex M K R i x t ∧ pair y t ∈ U

def predictions (M J K T D R U : Z) := filterPairs (prod (prod J K) T) fun p y =>
  ∃ i ∈ J, ∃ x ∈ K, p = pair i x ∧ outputAt M K D R U i x y

theorem predictions_mem (m : ModelsZF M) (j : J ∈ M) (k : K ∈ M) (t : T ∈ M)
    (d : D ∈ M) (r : R ∈ M) (u : U ∈ M) : predictions M J K T D R U ∈ M := by
  let w := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun M (v : Option (Option (Option (Fin 5))) → Z) =>
    ∃ i ∈ v (w 0), ∃ x ∈ v (w 1), v (some none) = pair i x ∧
      outputAt M (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) i x (v none)) := by
    unfold outputAt AtIndex Sorted; firstOrder
  have l : InModel M ![J,K,D,R,U] := by intro i; fin_cases i; exact j; exact k; exact d; exact r; exact u
  have p := m.product (m.product j k) t
  obtain ⟨φ,c⟩ := e
  apply m.filter p _ _ l φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((l.cons (m.trans _ p r)).cons x).cons y)

theorem prediction_iff (a : i ∈ J) (b : x ∈ K) (c : y ∈ T) :
    pair (pair i x) y ∈ predictions M J K T D R U ↔ outputAt M K D R U i x y := by
  rw [predictions,pair_filterPairs]
  constructor
  · rintro ⟨_,i',_,x',_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  exact fun h => ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,c⟩,_,a,_,b,rfl,h⟩

theorem index_value (m : ModelsZFC M) (h : slot Λ R i ∈ M)
    (q : Sorted (slot Λ R i) Λ (graphOn (slot Λ R i) f₁)) :
    AtIndex M Λ R i x t ↔ x ∈ slot Λ R i ∧ t = f₁ x := by
  obtain ⟨_,u,p⟩ := sorted m h (show slot Λ R i ⊆ Λ from sep_subset)
  rw [at_iff h,← pair_graphOn]
  constructor
  · rintro ⟨F,_,s,z⟩
    exact sorted_unique (isOrdinal_toZFSet κ) s q ▸ z
  exact fun z => ⟨_,u.source,p,sorted_unique (isOrdinal_toZFSet κ) q p ▸ z⟩

theorem predictions_same (m : ModelsZFC M) (n : ModelsZFC N) (j : J ∈ M)
    (j' : J ∈ N) (k : Λ ∈ M) (k' : Λ ∈ N) (r : R ∈ M) (r' : R ∈ N) :
    predictions M J Λ T D R U = predictions N J Λ T D R U := by
  have eq (i) (i' : i ∈ J) (x y : Z) : outputAt M Λ D R U i x y ↔ outputAt N Λ D R U i x y := by
    have a := slot_mem m.1 k r (m.1.trans _ j i')
    have b := slot_mem n.1 k' r' (n.1.trans _ j' i')
    obtain ⟨_,_,q⟩ := sorted m a (show slot Λ R i ⊆ Λ from sep_subset)
    unfold outputAt
    apply exists_congr
    intro t
    rw [index_value m a q,index_value n b q]
  have f (W) : predictions W J Λ T D R U ⊆ prod (prod J Λ) T := by
    unfold predictions filterPairs; exact sep_subset
  ext z
  by_cases h : z ∈ prod (prod J Λ) T
  · obtain ⟨p,w,y,y',rfl⟩ := mem_prod.mp h
    obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp w
    rw [prediction_iff a b y',prediction_iff a b y',eq _ a]
  exact iff_of_false (fun v => h (f M v)) (fun v => h (f N v))

end
end CanonicalContinuum.Recovery
