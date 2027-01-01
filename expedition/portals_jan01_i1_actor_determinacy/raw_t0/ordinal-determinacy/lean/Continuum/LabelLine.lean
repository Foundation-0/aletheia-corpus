import Continuum.LabelDisjoint
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

def Line (M K B : Z) (n : ℕ) (p : Z) :=
  FitsRow K B (Positions M K) (Positions M B) (natZ n) (natZ (n+1)) p

def records (M K B : Z) := (cell M K B).sep fun p =>
  ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, Succ i j ∧
    FitsRow K B (Positions M K) (Positions M B) i j p

theorem records_in (m : ModelsZF M) (k : K ∈ M) (b : B ∈ M) : records M K B ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), Succ i j ∧
        FitsRow (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) i j (v none)) := by
    unfold Succ FitsRow; firstOrder
  exact e.sep m (cell_in m k b) ![omegaZ,K,B,H₀,V₀] (by
    intro i; fin_cases i; exact m.omega_mem; exact k; exact b
    · exact positions_in m k
    exact positions_in m b)

theorem Line.index (a : Line M K B n p) (b : Line M K B l p) : n = l := by
  obtain ⟨_,_,_,_,rfl,i,_⟩ := a
  obtain ⟨_,_,_,_,t,j,_⟩ := b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  exact natZ_inj.mp (equal_length i j)

theorem records_iff : p ∈ records M K B ↔ ∃ n, Line M K B n p := by
  constructor
  · intro t
    obtain ⟨_,_,i,_,_,e,h⟩ := mem_sep.mp t
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    obtain rfl := (succ_iff _ _).mp e
    exact ⟨n,h⟩
  rintro ⟨n,d⟩
  refine mem_sep.mpr ⟨?_,_,natZ_in_omega n,_,natZ_in_omega _,(succ_iff _ _).mpr rfl,d⟩
  obtain ⟨_,i,_,j,rfl,_⟩ := d
  exact pair_mem_prod.mpr ⟨i,j⟩

def Act (M K B H V R w o i j p q : Z) :=
  ∃ X ∈ H, ∃ Y ∈ V, p = pair X Y ∧ IsFunc i K X ∧ IsFunc j B Y ∧
  ∃ U ∈ H, ∃ T ∈ V, q = pair U T ∧ ∃ a ∈ K, ∃ u ∈ B, ∃ v ∈ B,
    pair i u ∈ Y ∧ AddAt i a X U ∧ AddAt j v Y T ∧
      ((RightTurn M w o i ∧ pair (pair X u) (pair v a) ∈ R) ∨ (¬ RightTurn M w o i ∧ v = u))

def LineStep (w : Weak.Program M K) (n : ℕ) (p q : Z) :=
  Act M K w.state (Positions M K) (Positions M w.state) w.rule omegaZ (natZ 0)
    (natZ n) (natZ (n+1)) p q

def walks (w : Weak.Program M K) :=
  filterPairs (prod (records M K w.state) (records M K w.state)) fun p q =>
    ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, Succ i j ∧
      Act M K w.state (Positions M K) (Positions M w.state) w.rule omegaZ (natZ 0) i j p q

end
end CanonicalContinuum.Labels
