import Continuum.BranchCoding
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

/-- A model-internal graph on the entire Cantor space of M. The external
function merely displays the values on arguments that belong to M. -/
structure Copy (M K G Y : Z) (f : Z → Play (Letter K)) : Prop where
  model : ModelsZF M
  alphabet : K ∈ M
  graph : G ∈ M
  family : Y ∈ M
  function : IsFunc (space M omegaZ) Y G
  at_bit : ∀ A ∈ space M omegaZ, pair A (playZ (f A)) ∈ G
  onto : ∀ z ∈ Y, ∃ A ∈ space M omegaZ, playZ (f A) = z
  agreement : ∀ A ∈ space M omegaZ, ∀ B ∈ space M omegaZ, ∀ n,
    Agree A B n ↔ Initial (f A) (f B) (n+2)

structure AtLevel (K D X R Y : Z) : Prop where
  sub : Y ⊆ X
  level : ∀ y ∈ Y, ∃ x : Play (Letter K), playZ x = y ∧ Approaches D x
  apart : ∀ x y : Play (Letter K), playZ x ∈ Y → playZ y ∈ Y → x ≠ y → Apart x y
  compare : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Reads R x y
  decode : ∀ N, ModelsZF N → ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → x ∈ N → y ∈ N → R ∈ N

def outputs (M X G : Z) := X.sep fun y => ∃ A ∈ space M omegaZ, pair A y ∈ G

theorem outputs_in (m : ModelsZF M) (x : X ∈ M) (g : G ∈ M) : outputs M X G ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ A ∈ v (some 0), pair A (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep m x ![space M omegaZ,G] (by intro i; fin_cases i; exact m.power _ m.omega_mem; exact g)

theorem build (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (x : X ∈ M) (r : R ∈ M)
    (v : playZ c ∈ M) (w : WinsWith M K X .first σ)
    (b : Bounds M K {strategyZ σ} .first c) :
    ∃ G, Copy M K G (outputs M X G) (branch σ c R) := by
  let G := coding M K X R (playZ c) (strategyZ σ)
  have g : G ∈ M := coding_in m k x r v w.1
  have h (A B) : pair A B ∈ G ↔ A ∈ re ∧ playZ (branch σ c R A) = B :=
    coding_iff m k r v w b
  have t (A) (a : A ∈ re) := place_branch m k v w b r (in_space.mp a).2
  have j (A) (a : A ∈ re) := (h A _).mpr ⟨a,rfl⟩
  refine ⟨G,m,k,g,outputs_in m x g,⟨?_,?_⟩,j,?_,?_⟩
  · intro p i
    have s : G ⊆ prod re X := by unfold G coding filterPairs; exact sep_subset
    obtain ⟨_,a,_,l,rfl⟩ := mem_prod.mp (s i)
    exact pair_mem_prod.mpr ⟨a,mem_sep.mpr ⟨l,_,a,i⟩⟩
  · exact fun A a => ⟨_,j A a,fun _ i => ((h _ _).mp i).2.symm⟩
  · intro y i
    obtain ⟨_,A,a,p⟩ := mem_sep.mp i
    exact ⟨_,a,((h A _).mp p).2⟩
  intro A a B p n
  exact ⟨depends σ c R,decodes o b.increasing (in_space.mp a).1 (in_space.mp p).1
    (t _ a) (t _ p)⟩

end
end CanonicalContinuum.Branches
