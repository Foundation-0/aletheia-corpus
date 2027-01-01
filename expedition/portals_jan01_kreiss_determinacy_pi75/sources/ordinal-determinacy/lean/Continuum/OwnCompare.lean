import Continuum.OwnLanes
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
variable {f g : ℕ → ℕ} {c : Play (Letter K)} {c₁ : Play (Letter κ.toZFSet)}

theorem lane_mem (m : ModelsZF M) (k : K ∈ M) (v : playZ c ∈ M)
    (a : A ∈ M) (d : Bool) : playZ (c ∘ lane A d) ∈ M := by
  let g := fun l : Fin 3 => some (some l)
  apply reindex m k v (index_code (g 0) (g 1) (g 2) (some none) none d)
    (u := ![omegaZ,natZ 0,A])
  · intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0; exact a
  exact fun _ _ => index_iff m d

def comparison (F G : Z) := omegaZ.sep (fun i =>
  ∃ j ∈ omegaZ, Succ i j ∧ ∃ x ∈ ⋃₀ ⋃₀ F, ∃ y ∈ ⋃₀ ⋃₀ G,
    pair j x ∈ F ∧ pair j y ∈ G ∧ x ∈ y)

theorem comparison_in (m : ModelsZF M) (f : F ∈ M) (g : G ∈ M) : comparison F G ∈ M := by
  let p := fun i : Fin 5 => some i
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ j ∈ v (p 0), Succ (v none) j ∧ ∃ x ∈ v (p 1), ∃ y ∈ v (p 2),
        pair j x ∈ v (p 3) ∧ pair j y ∈ v (p 4) ∧ x ∈ y) := by unfold Succ; firstOrder
  exact e.sep m m.omega_mem ![omegaZ,⋃₀ ⋃₀ F,⋃₀ ⋃₀ G,F,G] (by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact m.union _ (m.union _ f)
    · exact m.union _ (m.union _ g)
    · exact f
    exact g)

theorem comparison_iff : natZ n ∈ comparison (playZ x₁) (playZ x₂) ↔
    (x₁ (n+1)).val ∈ (x₂ (n+1)).val := by
  constructor
  · intro h
    obtain ⟨_,j,_,s,x,_,y,_,a,b,l⟩ := mem_sep.mp h
    obtain rfl := (succ_iff _ _).mp s
    obtain rfl := (at_nat _ _).mp a
    obtain rfl := (at_nat _ _).mp b
    exact l
  intro h
  have a := (at_nat x₁ (n+1)).mpr rfl
  have b := (at_nat x₂ (n+1)).mpr rfl
  exact mem_sep.mpr ⟨natZ_in_omega _,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,
    _,Referee.beneath a,_,Referee.beneath b,a,b,h⟩

theorem exact_comparison (o : K.IsOrdinal) (k : Increasing c) (a : A ⊆ omegaZ)
    (u : Placed M K X c (lane A true) x₁) (v : Placed M K X c (lane A false) x₂) :
    comparison (playZ x₁) (playZ x₂) = A := by
  ext i
  by_cases b : i ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases b
    rw [comparison_iff]
    by_cases h : natZ n ∈ A
    · exact iff_of_true (u.less v o k (by simp [lane,h])) h
    exact iff_of_false (mem_asymm (v.less u o k (by simp [lane,h]))) h
  exact iff_of_false (fun t => b (mem_sep.mp t).1) (fun t => b (a t))

end
end CanonicalContinuum.OwnMoves
