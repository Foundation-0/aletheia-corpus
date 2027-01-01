import Continuum.ScaleClub
namespace CanonicalContinuum.Stationary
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

namespace Scale
variable (d : Scale M κ.toZFSet K f₁)
include d

omit d in
def indices (L K C F A B : Z) := filterPairs (prod B L) fun x i =>
  i ∈ C ∧ ∃ y ∈ K, pair i y ∈ F ∧ x ∈ y ∧ y ∈ A

omit d in
theorem indices_mem (m : ModelsZF M) (l : L ∈ M) (k : K ∈ M) (h : C ∈ M)
    (w : F ∈ M) (a' : A ∈ M) (b' : B ∈ M) : indices L K C F A B ∈ M := by
  let w' := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 4))) → Z) =>
    r none ∈ r (w' 1) ∧ ∃ y ∈ r (w' 0), pair (r none) y ∈ r (w' 2) ∧
      r (some none) ∈ y ∧ y ∈ r (w' 3)) := by firstOrder
  have v : InModel M ![K,C,F,A] := by intro i; fin_cases i; exact k; exact h; exact w; exact a'
  have t' := m.product b' l
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

theorem select (m : ModelsZFC M) (l : Omega.Big M κ)
    (c : C ∈ M) (a' : a ∈ K) (w : Omega.Count M omegaZ a)
    (hits : ∀ x ∈ a, ∃ i ∈ Λ, i ∈ C ∧ x ∈ f₁ i ∧ f₁ i ∈ a) :
    ∃ F ∈ M, IsFunc omegaZ Λ F ∧
    (∀ n ∈ omegaZ, ∀ i, pair n i ∈ F → i ∈ C ∧ f₁ i ∈ a) ∧
    ∀ x ∈ a, ∃ n ∈ omegaZ, ∃ i ∈ Λ, pair n i ∈ F ∧ x ∈ f₁ i := by
  let R := indices Λ K C (graphOn Λ f₁) a a
  have h := m.1.trans _ d.mem a'
  have r : R ∈ M := indices_mem m.1 l.card.1 d.mem c d.graph h h
  have p (x) (j : x ∈ a) : ∃ i ∈ Λ, pair x i ∈ R := by
    obtain ⟨i,k,y,e,b⟩ := hits _ j
    exact ⟨i,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,k⟩,y,_,d.into _ k,
      pair_graphOn.mpr ⟨k,rfl⟩,e,b⟩⟩
  obtain ⟨G,g,u,v⟩ := Omega.select m h l.card.1 r p
  have read (x i) (y : pair x i ∈ G) : i ∈ C ∧ x ∈ f₁ i ∧ f₁ i ∈ a := by
    obtain ⟨_,b,_,_,j,k⟩ := pair_filterPairs.mp (v y)
    exact ⟨b,(pair_graphOn.mp j).2 ▸ k⟩
  obtain ⟨_,F,z,b,t⟩ := w
  refine ⟨_,m.1.compose_mem m.1.omega_mem h l.card.1 z g,compose_function b u,?_,?_⟩
  · intro n _ i q
    obtain ⟨_,_,_,_,_,y⟩ := pair_mem_compose.mp q
    exact ⟨(read _ _ y).1,(read _ _ y).2.2⟩
  intro x i
  obtain ⟨n,j,y,k,q,e⟩ := t _ i
  obtain ⟨s,r',o⟩ := (isFunc_iff.mp u).2.2 _ k
  exact ⟨n,j,s,r',pair_mem_compose.mpr ⟨j,r',y,k,q,o⟩,(d.ord.mem (d.into _ r')).mem_trans e (read _ _ o).2.1⟩
end Scale
end
end CanonicalContinuum.Stationary
