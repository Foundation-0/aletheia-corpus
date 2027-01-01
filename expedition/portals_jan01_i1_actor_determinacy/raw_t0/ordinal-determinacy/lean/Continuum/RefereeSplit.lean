import Continuum.BranchResult
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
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

theorem split_seq (m : ModelsZF M) (a : A ∈ M) (b : B ∈ M) (p : ∀ n, f n ∈ A)
    (q : ∀ n, g n ∈ B) (t : seqZ (fun n => pair (f n) (g n)) ∈ M) :
    seqZ f ∈ M ∧ seqZ g ∈ M := by
  let X := prod A B
  let H := seqZ (fun n => pair (f n) (g n))
  have d := m.product a b
  let L := filterPairs (prod omegaZ A) fun i x => ∃ y ∈ B, ∃ z ∈ X, pair i z ∈ H ∧ z = pair x y
  let R := filterPairs (prod omegaZ B) fun i y => ∃ x ∈ A, ∃ z ∈ X, pair i z ∈ H ∧ z = pair x y
  let c := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ y ∈ v (c 0), ∃ z ∈ v (c 1), pair (v (some none)) z ∈ v (c 2) ∧ z = pair (v none) y) := by
    firstOrder
  have u : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ x ∈ v (c 0), ∃ z ∈ v (c 1), pair (v (some none)) z ∈ v (c 2) ∧ z = pair x (v none)) := by
    firstOrder
  have l : L ∈ M := Long.filter_in m (m.product m.omega_mem a) e (i := ![B,X,H])
    (by intro i; fin_cases i; exact b; exact d; exact t) (fun _ _ _ => Iff.rfl)
  have r : R ∈ M := Long.filter_in m (m.product m.omega_mem b) u (i := ![A,X,H])
    (by intro i; fin_cases i; exact a; exact d; exact t) (fun _ _ _ => Iff.rfl)
  have j (n) : pair (f n) (g n) ∈ X := pair_mem_prod.mpr ⟨p n,q n⟩
  have h (n) : pair (natZ n) (pair (f n) (g n)) ∈ H := (seqZ_apply _ _ _).mpr rfl
  have s : seqZ f = L := by
    ext x
    constructor
    · intro i
      obtain ⟨n,rfl⟩ := mem_range.mp i
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,p _⟩,_,q _,_,j n,h n,rfl⟩
    intro i
    have v : L ⊆ prod omegaZ A := by unfold L filterPairs; exact sep_subset
    obtain ⟨_,k,_,_,rfl⟩ := mem_prod.mp (v i)
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    obtain ⟨_,_,_,_,_,t,rfl⟩ := pair_filterPairs.mp i
    exact (seqZ_apply f n _).mpr (pair_inj.mp ((seqZ_apply _ n _).mp t)).1
  have v : seqZ g = R := by
    ext x
    constructor
    · intro i
      obtain ⟨n,rfl⟩ := mem_range.mp i
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,q _⟩,_,p _,_,j n,h n,rfl⟩
    intro i
    have v : R ⊆ prod omegaZ B := by unfold R filterPairs; exact sep_subset
    obtain ⟨_,k,_,_,rfl⟩ := mem_prod.mp (v i)
    obtain ⟨n,rfl⟩ := omegaZ_cases k
    obtain ⟨_,_,_,_,_,t,rfl⟩ := pair_filterPairs.mp i
    exact (seqZ_apply g n _).mpr (pair_inj.mp ((seqZ_apply _ n _).mp t)).2
  rw [s,v]; exact ⟨l,r⟩

end
end CanonicalContinuum.RefereePlay
