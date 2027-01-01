import Continuum.ContinuousRange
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

theorem tall (m : ModelsZFC M) (l : Omega.Big M κ) (k : Ordinal.omega0 < μ)
    (i' : μ ≤ κ) : Tall M K μ := by
  have a := regular_tall m l
  have n : Limit.NoLast K := by
    obtain ⟨j,u,_⟩ := a.limit.1
    refine ⟨⟨_,d.into _ u,rfl⟩,?_⟩
    intro x p
    obtain ⟨i,r,s⟩ := d.high _ p
    exact ⟨_,d.into _ r,s⟩
  refine ⟨d.mem,d.ord,n,k,?_⟩
  intro X x' s' z
  let E := (prod X Λ).sep fun p =>
    ∃ x ∈ X, ∃ i ∈ Λ, p = pair x i ∧ ∃ y ∈ K, pair i y ∈ graphOn Λ f₁ ∧ x ∈ y
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ x ∈ v (some 0), ∃ i ∈ v (some 1), v none = pair x i ∧
      ∃ y ∈ v (some 2), pair i y ∈ v (some 3) ∧ x ∈ y) := by firstOrder
  have u : E ∈ M := e.sep m.1 (m.1.product x' l.card.1) ![X,Λ,K,graphOn Λ f₁] (by
    intro i; fin_cases i; exact x'; exact l.card.1; exact d.mem; exact d.graph)
  have co (x) (h : x ∈ X) : ∃ i ∈ Λ, pair x i ∈ E := by
    obtain ⟨i,r,t⟩ := d.high _ (s' h)
    exact ⟨_,r,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,r⟩,_,h,_,r,rfl,_,d.into _ r,
      pair_graphOn.mpr ⟨r,rfl⟩,t⟩⟩
  obtain ⟨i,r,p⟩ := Gap.bounded m l x' (higher z i') u co
  refine ⟨_,d.into _ r,?_⟩
  intro x w
  obtain ⟨j,b,t⟩ := p _ w
  obtain ⟨_,_,_,_,y,eq,_,_,f,h⟩ := mem_sep.mp t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact (d.ord.mem (d.into _ r)).mem_trans ((pair_graphOn.mp f).2 ▸ h) ((d.lt _ y _ r).mpr b)

omit d in
def across (I K C F : Z) := filterPairs (prod I I) fun x y =>
  ∃ a ∈ K, ∃ b ∈ K, pair x a ∈ F ∧ pair y b ∈ F ∧ ∃ v ∈ C, a ∈ v ∧ v ∈ b

omit d in
theorem across_mem (m : ModelsZF M) (l : I ∈ M) (k : K ∈ M) (h : C ∈ M) (p : F ∈ M) :
    across I K C F ∈ M := by
  let w := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 3))) → Z) =>
    ∃ a ∈ r (w 0), ∃ b ∈ r (w 0), pair (r (some none)) a ∈ r (w 2) ∧
      pair (r none) b ∈ r (w 2) ∧ ∃ v ∈ r (w 1), a ∈ v ∧ v ∈ b) := by firstOrder
  have v : InModel M ![K,C,F] := by intro i; fin_cases i; exact k; exact h; exact p
  have t' := m.product l l
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

local notation "R₀" => across Λ K C (graphOn Λ f₁)

omit d in
theorem read (r : pair x y ∈ R₀) : ∃ v ∈ C, f₁ x ∈ v ∧ v ∈ f₁ y := by
  obtain ⟨_,_,_,_,_,p,q,v,u,h,g⟩ := pair_filterPairs.mp r
  exact ⟨v,u,(pair_graphOn.mp p).2 ▸ h,(pair_graphOn.mp q).2 ▸ g⟩

theorem inverse (m : ModelsZFC M) (l : Omega.Big M κ) (c : C ∈ M) (h : Omega.Closed K C) :
    ∃ D ∈ M, Omega.Closed Λ D ∧ ∀ a ∈ Λ, a ∈ D → Omega.Count M omegaZ a → f₁ a ∈ C := by
  have r := across_mem m.1 l.card.1 d.mem c d.graph
  have next (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ R₀ := by
    obtain ⟨v,j,p,q⟩ := h.2.1 _ (d.into _ i)
    obtain ⟨y,u,t⟩ := d.high _ j
    exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,u⟩,_,d.into _ i,_,d.into _ u,
      pair_graphOn.mpr ⟨i,rfl⟩,pair_graphOn.mpr ⟨u,rfl⟩,v,q,p,t⟩⟩
  have inc (x) (i : x ∈ Λ) (y) (j : y ∈ Λ) (z : pair x y ∈ R₀) : x ∈ y := by
    obtain ⟨_,_,p,q⟩ := read z
    exact (d.lt _ i _ j).mp ((d.ord.mem (d.into _ j)).mem_trans p q)
  refine ⟨_,cluster_mem m.1 l.card.1 r,(regular_tall m l).club m r next inc,?_⟩
  intro a j e w
  obtain ⟨t,p⟩ := d.cont _ j w
  apply h.2.2 _ (d.into _ j) t.1
  intro x i
  obtain ⟨u,g,q⟩ := p _ i
  obtain ⟨v,y,z,b,v',r'⟩ := (mem_sep.mp e).2.2 _ g
  obtain ⟨c,o,n,s⟩ := read r'
  have sub' := (isOrdinal_toZFSet κ).isTransitive _ j
  have u' := (d.lt _ (sub' g) _ (sub' y)).mpr v'
  have z' := (d.lt _ (sub' b) _ j).mpr b
  exact ⟨c,(d.ord.mem (d.into _ j)).mem_trans s z',
    (d.ord.mem (h.1 _ o)).mem_trans ((d.ord.mem (d.into _ (sub' y))).mem_trans q u') n,o⟩
end Scale
end
end CanonicalContinuum.Stationary
