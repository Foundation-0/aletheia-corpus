import Continuum.BranchChildren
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
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


def Split (w T p q : Z) := ∃ i ∈ w, ∃ j ∈ w, Succ i j ∧ ∃ A ∈ T, ∃ B ∈ T,
  p = pair i A ∧ q = pair j B ∧ Links A B i

def tree (M S : Z) := filterPairs (prod S S) (Split omegaZ (space M omegaZ))

theorem tree_in (m : ModelsZF M) (s : S ∈ M) : tree M S ∈ M := by
  let f := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      Split (v (f 0)) (v (f 1)) (v (some none)) (v none)) := by
    unfold Split Succ Links; firstOrder
  exact Long.filter_in m (m.product s s) e (i := ![omegaZ,re])
    (by intro i; fin_cases i; exact m.omega_mem; exact m.power _ m.omega_mem)
    (fun _ _ _ => Iff.rfl)

theorem tree_total (m : ModelsZF M) (p₀ : p ∈ bad M Y G U) :
    ∃ q ∈ bad M Y G U, pair p q ∈ tree M (bad M Y G U) := by
  obtain ⟨_,_,i,_,a,rfl,_⟩ := mem_sep.mp p₀
  obtain ⟨n,rfl⟩ := omegaZ_cases i
  obtain ⟨_,b,c,d⟩ := bad_next m a p₀
  exact ⟨_,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p₀,d⟩,_,i,_,natZ_in_omega _,
    (succ_iff n _).mpr rfl,_,a,_,b,rfl,rfl,links_iff.mpr c⟩⟩

theorem split_read (v : Split w₀ T (pair (natZ n) A) (pair i B)) :
    i = natZ (n+1) ∧ Agree A B n := by
  obtain ⟨_,_,_,_,e,_,_,_,_,p,q,t⟩ := v
  obtain ⟨rfl,rfl⟩ := pair_inj.mp p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp q
  exact ⟨((succ_iff n _).mp e).symm,links_iff.mp t⟩

def limitBits (M S F : Z) := omegaZ.sep fun n =>
  ∃ j ∈ omegaZ, Succ n j ∧ ∃ A ∈ space M omegaZ, n ∈ A ∧ ∃ p ∈ S, p = pair j A ∧ pair j p ∈ F

theorem limit_in (m : ModelsZF M) (s : S ∈ M) (f : F ∈ M) : limitBits M S F ∈ re := by
  let p := fun i : Fin 4 => some i
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ j ∈ v (p 0), Succ (v none) j ∧ ∃ A ∈ v (p 1), v none ∈ A ∧
        ∃ u ∈ v (p 2), u = pair j A ∧ pair j u ∈ v (p 3)) := by
    unfold Succ; firstOrder
  exact in_space.mpr ⟨sep_subset,e.sep m m.omega_mem ![omegaZ,re,S,F] (by
    intro i; fin_cases i; exact m.omega_mem; exact m.power _ m.omega_mem; exact s; exact f)⟩

end
end CanonicalContinuum.Branches
