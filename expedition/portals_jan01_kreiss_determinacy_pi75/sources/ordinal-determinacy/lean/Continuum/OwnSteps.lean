import Continuum.OwnWalk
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

def Accumulates (R z : Z) :=
  Limit.NoLast z ∧ ∀ x ∈ z, ∃ y ∈ z, ∃ w ∈ z, x ∈ y ∧ pair y w ∈ R

theorem club_of_steps (m : ModelsZFC M) (k : Λ ∈ M) (s : SmallAt M Λ omegaZ) (r : R ∈ M)
    (total : ∀ x ∈ Λ, ∃ y ∈ Λ, pair x y ∈ R)
    (inc : ∀ x ∈ Λ, ∀ y ∈ Λ, pair x y ∈ R → x ∈ y) :
    ∃ C, Omega.Club M κ C ∧ ∀ z ∈ C, Accumulates R z := by
  let C := (Λ).sep (Accumulates R)
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      Accumulates (v (some 0)) (v none)) := by
    unfold Accumulates Limit.NoLast; firstOrder
  have a : C ∈ M := e.sep m.1 k (fun _ => R) (fun _ => r)
  refine ⟨C,⟨a,sep_subset,?_,?_⟩,fun _ i => (mem_sep.mp i).2⟩
  · intro β h
    obtain ⟨α,v,l,u,p⟩ := walk m k s r total inc h
    exact ⟨_,v,l,mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr v,
      (Limit.noLast_iff _).mpr u.1,p⟩⟩
  intro α v l c
  refine mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr v,(Limit.noLast_iff _).mpr l,?_⟩
  intro x p
  obtain ⟨y,j,g,t⟩ := Omega.unbounded_iff.mpr c _ p
  obtain ⟨_,b,_,h,z,w⟩ := (mem_sep.mp t).2.2 _ g
  have sub := (isOrdinal_toZFSet α).isTransitive _ j
  exact ⟨_,sub b,_,sub h,z,w⟩

theorem limit_points (m : ModelsZFC M) (k : Λ ∈ M) (s : SmallAt M Λ omegaZ)
    (a : Omega.Club M κ C) :
    ∃ D, Omega.Club M κ D ∧ ∀ z ∈ D, Limit.NoLast z ∧ Omega.Unbounded z C := by
  let R := filterPairs (prod Λ Λ) fun x y => x ∈ y ∧ y ∈ C
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      v (some none) ∈ v none ∧ v none ∈ v (some (some (some 0)))) := by firstOrder
  have r : R ∈ M := Long.filter_in m.1 (m.1.product k k) e (i := fun _ => C)
    (fun _ => a.mem) (fun _ _ _ => Iff.rfl)
  have t (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ R := by
    obtain ⟨_,p,q,b⟩ := Omega.unbounded_iff.mpr a.unbounded x i
    exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,p⟩,q,b⟩⟩
  obtain ⟨D,d,h⟩ := club_of_steps m k s r t (fun _ _ _ _ v => (pair_filterPairs.mp v).2.1)
  refine ⟨D,d,fun z p => ⟨(h z p).1,?_⟩⟩
  intro x i
  obtain ⟨y,_,w,j,u,v⟩ := (h z p).2 _ i
  obtain ⟨_,b,c⟩ := pair_filterPairs.mp v
  exact ⟨_,j,((isOrdinal_toZFSet κ).mem (a.sub c)).isTransitive _ b u,c⟩

end
end CanonicalContinuum.OwnMoves
