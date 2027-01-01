import Continuum.OwnIndex
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

namespace CofIndex
variable (d : CofIndex M K I)
include d

def BoundsTo (K F i z : Z) :=
  ∀ j ∈ i, ∀ x ∈ K, pair j x ∈ F → x ∈ z

def Point (K F i z : Z) := BoundsTo K F i z ∧ ∀ y ∈ z, ¬ BoundsTo K F i y

structure CofMap (M K I F : Z) : Prop where
  mem : F ∈ M
  unique : UniqueValues F
  high : ∀ z ∈ K, ¬ BoundsTo K F I z

theorem cofinal : ∃ F, CofMap M K I F := by
  by_contra g
  apply d.large
  intro R r u
  by_contra p
  exact g ⟨_,r,u,fun z h b => p ⟨_,h,b⟩⟩

theorem point (f : CofMap M K I F) (j : i ∈ I) :
    ∃ z ∈ K, Point K F i z := by
  obtain ⟨x,a,b⟩ := d.below _ j _ f.mem f.unique
  obtain ⟨z,⟨r,s⟩,u⟩ := mem_wf.has_min {y | y ∈ K ∧ BoundsTo K F i y}
    ⟨x,a,b⟩
  exact ⟨_,r,s,fun y l p => u _ ⟨d.ord.isTransitive _ r l,p⟩ l⟩

theorem point_mono (a : x ∈ K) (b : y ∈ K) (u : Point K F i x) (v : Point K F j y)
    (p : i ⊆ j) : x ⊆ y := by
  rw [(d.ord.mem a).subset_iff_eq_or_mem (d.ord.mem b)]
  rcases (d.ord.mem a).mem_trichotomous (d.ord.mem b) with l|l|l
  · exact .inr l
  · exact .inl l
  exact (u.2 _ l (fun _ h => v.1 _ (p h))).elim

def line (K I F : Z) := filterPairs (prod I K) (Point K F)
def points (K I F : Z) := K.sep fun x => ∃ i ∈ I, Point K F i x

theorem line_in (f : CofMap M K I F) : line K I F ∈ M := by
  let c := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      Point (v (c 0)) (v (c 1)) (v (some none)) (v none)) := by
    unfold Point BoundsTo; firstOrder
  exact Long.filter_in d.model (d.model.product d.inside d.alpha) e (i := ![K,F])
    (by intro i; fin_cases i; exact d.alpha; exact f.mem) (fun _ _ _ => Iff.rfl)

theorem points_in (f : CofMap M K I F) : points K I F ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), Point (v (some 1)) (v (some 2)) i (v none)) := by
    unfold Point BoundsTo; firstOrder
  exact e.sep d.model d.alpha ![I,K,F] (by
    intro i; fin_cases i; exact d.inside; exact d.alpha; exact f.mem)

end CofIndex

end
end CanonicalContinuum.OwnMoves
