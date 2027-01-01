import Continuum.OwnEdges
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

namespace Family
variable (d : Family M K Y)
include d

theorem edge : pair (posZ b₀) B ∈ edges M K Y seat ↔
    ∃ a : Letter K, Safe M K Y seat b₀ a.val ∧ B = posZ (b₀ ++ [a]) := by
  constructor
  · intro h
    obtain ⟨_,n,j,v,z,i,l,p,r,t⟩ := pair_filterPairs.mp h
    obtain rfl := length_of_func j v
    refine ⟨⟨_,i⟩,d.gate_iff.mp l,?_⟩
    rw [extend_pos]
    ext x
    rw [mem_insert_iff]
    exact ⟨t _,by rintro (rfl|k); exact p; exact r _ k⟩
  rintro ⟨a,l,rfl⟩
  have z₀ (b : List (Letter K)) := position d.model.1 d.alphabet b
  apply pair_filterPairs.mpr
  refine ⟨pair_mem_prod.mpr ⟨z₀ _,z₀ _⟩,_,natZ_in_omega _,posZ_isFunc _,_,a.property,
    d.gate_iff.mpr l,?_⟩
  rw [extend_pos]
  exact ⟨mem_insert _ _,fun _ i => mem_insert_of_mem _ i,fun _ i => mem_insert_iff.mp i⟩

theorem serial (seat : Seat) : ∀ x ∈ H₀, ∃ y ∈ H₀, pair x y ∈ edges M K Y seat := by
  intro x i
  obtain ⟨l,rfl⟩ := as_list i
  obtain ⟨a,j,w⟩ := d.extend seat l
  let u : Letter K := ⟨a,j⟩
  exact ⟨_,position d.model.1 d.alphabet (l ++ [u]),d.edge.mpr ⟨u,w,rfl⟩⟩

end Family

theorem join_prefix (x : Play (Letter K)) (n : ℕ) :
    prefixAt x (n+1) = prefixAt x n ++ [x n] := by
  unfold prefixAt
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem assemble {f : Play (Letter H)} (d : ModelsZF D) (k : K ∈ D) (a : H ∈ D)
    (w : playZ f ∈ D) (p : ∀ n, (f n).val = posZ (prefixAt x₁ n)) : playZ x₁ ∈ D := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ b ∈ v (some 1), pair i b ∈ v (some 2) ∧ v none ∈ b) := by firstOrder
  have h : playZ x₁ = (prod omegaZ K).sep
      (fun z => ∃ i ∈ omegaZ, ∃ b ∈ H, pair i b ∈ playZ f ∧ z ∈ b) := by
    ext z
    rw [mem_sep]
    constructor
    · intro v
      obtain ⟨j,rfl⟩ := mem_range.mp v
      exact ⟨(play_isFunc _).1 v,_,natZ_in_omega (j+1),_,(f (j+1)).property,
        (at_nat _ _).mpr rfl,by rw [p]; exact (Match.history_mem _ _ _).mpr ⟨j,Nat.lt_succ_self _,rfl⟩⟩
    rintro ⟨_,i,t,_,_,r,g⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases t
    obtain rfl := (at_nat f _).mp r
    rw [p] at g
    obtain ⟨j,_,rfl⟩ := (Match.history_mem _ _ _).mp g
    exact (at_nat _ _).mpr rfl
  rw [h]
  exact e.sep d (d.product d.omega_mem k) ![omegaZ,H,playZ f]
    (by intro i; fin_cases i; exact d.omega_mem; exact a; exact w)

end
end CanonicalContinuum.OwnMoves
