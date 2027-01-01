import Continuum.CountLimit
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
def past (K C F : Z) := filterPairs (prod K K) fun x y => x ∈ y ∧ ∃ i ∈ C, pair i y ∈ F

omit d in
theorem past_mem (m : ModelsZF M) (k : K ∈ M) (h : C ∈ M) (w : F ∈ M) : past K C F ∈ M := by
  let g := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 2))) → Z) =>
    r (some none) ∈ r none ∧ ∃ i ∈ r (g 0), pair i (r none) ∈ r (g 1)) := by firstOrder
  have v : InModel M ![C,F] := by intro i; fin_cases i; exact h; exact w
  have t' := m.product k k
  obtain ⟨φ,c⟩ := e
  apply m.filter t' _ _ v φ
  exact fun _ x _ y _ r => c _ m.trans (fun _ => False) _ (((v.cons (m.trans _ t' r)).cons x).cons y)

local notation "T₀" => past K C (graphOn Λ f₁)

theorem direct (m : ModelsZFC M) (l : Omega.Big M κ) (c : C ∈ M) (r : Omega.Closed Λ C) :
    ∃ D ∈ M, Omega.Closed K D ∧ ∀ a ∈ K, a ∈ D → Omega.Count M omegaZ a →
      ∃ b ∈ Λ, b ∈ C ∧ Omega.Count M omegaZ b ∧ f₁ b = a := by
  have h := past_mem m.1 d.mem c d.graph
  have next (x) (i : x ∈ K) : ∃ y ∈ K, pair x y ∈ T₀ := by
    obtain ⟨t,j,p⟩ := d.high _ i
    obtain ⟨b,u,q,y⟩ := r.2.1 _ j
    have z := (d.ord.mem (d.into _ u)).mem_trans p ((d.lt _ j _ u).mpr q)
    exact ⟨_,d.into _ u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,d.into _ u⟩,
      z,b,y,pair_graphOn.mpr ⟨u,rfl⟩⟩⟩
  have t := d.tall m l l.uncountable le_rfl
  refine ⟨_,cluster_mem m.1 d.mem h,t.club m h next (fun _ _ _ _ p => (pair_filterPairs.mp p).2.1),?_⟩
  intro a j q e
  apply d.limit m l c r j e
  intro x i
  obtain ⟨y,_,z,b,g,w⟩ := (mem_sep.mp q).2.2 _ i
  obtain ⟨_,o,u,v,s⟩ := pair_filterPairs.mp w
  obtain ⟨u',rfl⟩ := pair_graphOn.mp s
  exact ⟨u,u',v,(d.ord.mem (d.into _ u')).mem_trans g o,b⟩

theorem inj (u : i ∈ Λ) (v : j ∈ Λ) (e : f₁ i = f₁ j) : i = j := by
  rcases ((isOrdinal_toZFSet κ).mem u).mem_trichotomous ((isOrdinal_toZFSet κ).mem v) with h|h|h
  · have p := (d.lt _ u _ v).mpr h
    rw [e] at p
    exact (mem_irrefl _ p).elim
  · exact h
  have p := (d.lt _ v _ u).mpr h
  rw [e] at p
  exact (mem_irrefl _ p).elim

theorem test (m : ModelsZFC M) (l : Omega.Big M κ)
    (r : ∀ a ∈ Λ, ∀ z ∈ K, pair (f₁ a) z ∈ S ↔ ∃ y ∈ Λ, pair a y ∈ R ∧ f₁ y = z)
    (w : z ∈ K) :
    Often M omegaZ K S z ↔ ∃ y ∈ colors M Λ R, f₁ y = z := by
  constructor
  · intro c
    have pull (C) (h : C ∈ M) (p : Omega.Closed Λ C) :
        ∃ b ∈ Λ, b ∈ C ∧ Omega.Count M omegaZ b ∧ ∃ y ∈ Λ, pair b y ∈ R ∧ f₁ y = z := by
      obtain ⟨D,v,t,q⟩ := d.direct m l h p
      obtain ⟨a,u,aa,ac,j⟩ := c _ v t
      obtain ⟨b,i,e,o,rfl⟩ := q _ u aa ac
      exact ⟨b,i,e,o,(r _ i _ w).mp j⟩
    obtain ⟨_,_,_,_,y,j,_,eq⟩ := pull _ l.card.1 ((Omega.closed_iff l.card.1).mpr (l.top m.1))
    refine ⟨y,mem_sep.mpr ⟨j,?_⟩,eq⟩
    intro C h p
    obtain ⟨a,u,v,t,x,i,g,ex⟩ := pull _ h p
    exact ⟨a,u,v,t,d.inj i j (ex.trans eq.symm) ▸ g⟩
  rintro ⟨y,i,rfl⟩ C h p
  obtain ⟨D,v,t,q⟩ := d.inverse m l h p
  obtain ⟨j,c⟩ := mem_sep.mp i
  obtain ⟨a,u,e,o,g⟩ := c _ v t
  exact ⟨_,d.into _ u,q _ u e o,(d.cont _ u o).1,(r _ u _ w).mpr ⟨y,j,g,rfl⟩⟩
end Scale
end
end CanonicalContinuum.Stationary
