import Continuum.BlockSecond
namespace CanonicalContinuum.Obstruction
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

open CanonicalContinuum.Stationary hiding turn
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}

local notation "Τ₀" => τ.toZFSet
variable {s₁ : Strategy (Letter κ.toZFSet)} {r₁ : Play (Letter η.toZFSet)}

def Exceeds (T C F y : Z) := ∀ i ∈ T, ∀ x ∈ C, pair i x ∈ F → x ∈ y

def stairs (M T C a : Z) :=
  filterPairs (prod (histories M T C) C) fun F y => a ∈ y ∧ Exceeds T C F y

theorem stairs_mem (m : ModelsZF M) (t : T ∈ M) (c : C ∈ M) (h : a ∈ M) :
    stairs M T C a ∈ M := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    v (w 2) ∈ v none ∧ Exceeds (v (w 0)) (v (w 1)) (v (some none)) (v none)) := by
    unfold Exceeds; firstOrder
  have u : InModel M ![T,C,a] := by intro i; fin_cases i; exact t; exact c; exact h
  have z := m.product (histories_mem m t c) c
  obtain ⟨φ,g⟩ := e
  apply m.filter z _ _ u φ
  exact fun _ x _ y _ i => g _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z i)).cons x).cons y)

def Row (T C F : Z) := IsFunc T C F ∧ ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ C, ∀ y ∈ C,
    i ∈ j → pair i x ∈ F → pair j y ∈ F → x ∈ y

def rows (M T C : Z) := (histories M T C).sep (Row T C)

theorem rows_mem (m : ModelsZF M) (t : T ∈ M) (c : C ∈ M) : rows M T C ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    Row (v (some 0)) (v (some 1)) (v none)) := by unfold Row; firstOrder
  exact e.sep m (histories_mem m t c) ![T,C] (by intro i; fin_cases i; exact t; exact c)

theorem row_bound (m : ModelsZFC M) (b : Omega.Big M κ) (c : Omega.Club M κ C)
    (l : τ < κ) (f : F ∈ M) (u : UniqueValues F) : ∃ y ∈ Λ, Exceeds Τ₀ C F y := by
  have t := m.1.trans _ b.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  obtain ⟨z,q⟩ := Recovery.observed m.1 t c.mem f u
  have s := higher ((lists_iff m.1 t z).mp q) (Order.succ_le_iff.mpr l)
  obtain ⟨y,v,w⟩ := (regular_tall m b).bound _ z (fun _ i => c.sub (mem_sep.mp i).1) s
  exact ⟨y,v,fun _ i _ x r => w (mem_sep.mpr ⟨x,_,i,r⟩)⟩

theorem make_row (m : ModelsZFC M) (b : Omega.Big M κ) (c : Omega.Club M κ C)
    (l : τ < κ) (h : a ∈ Λ) :
    ∃ F ∈ rows M Τ₀ C, ∀ i ∈ Τ₀, ∀ y ∈ C, pair i y ∈ F → a ∈ y := by
  have t := m.1.trans _ b.card.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have s := stairs_mem m.1 t c.mem (m.1.trans _ b.card.1 h)
  have step : ∀ i ∈ Τ₀, ∀ f ∈ M, IsFunc i C f → ∃ y ∈ C, pair f y ∈ stairs M Τ₀ C a := by
    intro i v f z g
    obtain ⟨x,x',q⟩ := row_bound m b c l z (isFunc_unique g)
    obtain ⟨α,p,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨β,r,rfl⟩ := Ordinal.mem_toZFSet_iff.mp x'
    obtain ⟨γ,_,w,j⟩ := c.unbounded _ (max_lt p r)
    obtain ⟨u₁,u₂⟩ := max_lt_iff.mp w
    have d := in_histories ((isOrdinal_toZFSet τ).isTransitive _ v) z g
    exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨d,j⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr u₁,fun _ r₀ _ x p₀ => sub u₂.le (q _ r₀ _ x p₀)⟩⟩
  obtain ⟨F,f,u,d⟩ := history m t _ c.mem _ s step
  refine ⟨F,mem_sep.mpr ⟨in_histories (fun _ h => h) f u,u,?_⟩,
    fun _ i _ _ r => (pair_filterPairs.mp (d _ i _ r)).2.1⟩
  intro i i' j j' x x' y _ v r w
  exact (pair_filterPairs.mp (d _ j' _ w)).2.2 _ i' _ x' (take_pair.mpr ⟨r,v⟩)

end
end CanonicalContinuum.Obstruction
