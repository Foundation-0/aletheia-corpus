import Continuum.ColorAgreement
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

def Ladder (ω a F : Z) :=
  IsFunc ω a F ∧ ∀ x ∈ a, ∃ n ∈ ω, ∃ y ∈ a, pair n y ∈ F ∧ x ∈ y

theorem continuous (d : Images M N γ η θ ζ f₁) (h : a ∈ M₀)
    (c : Omega.Count M omegaZ a) :
    Omega.Count M omegaZ (f₁ a) ∧ ∀ x ∈ f₁ a, ∃ i ∈ a, x ∈ f₁ i := by
  have s := d.source.1
  have t := d.target
  obtain ⟨l,F,v,r,q⟩ := c
  have p := (full_rank d.model.1 s).graph s.omega_mem h v r
  have code : Expressible (fun _ (w : Fin 3 → Z) => Limit.NoLast (w 1) ∧
      Ladder (w 0) (w 1) (w 2)) := by unfold Ladder Limit.NoLast; firstOrder
  have u : InModel M₀ ![omegaZ,a,F] := by intro i; fin_cases i; exact s.omega_mem; exact h; exact p
  have o : f₁ omegaZ = omegaZ := d.moves.1 _ d.original.1
  have z : Limit.NoLast (f₁ a) ∧ Ladder (f₁ omegaZ) (f₁ a) (f₁ F) :=
    (code.transfer d.elem s.trans t.trans _ u).mp ⟨l,r,q⟩
  rw [o] at z
  refine ⟨⟨z.1,_,Preserve.low (d.elem.maps p),z.2⟩,?_⟩
  intro x j
  obtain ⟨n,a',y,_,w,e⟩ := z.2.2 _ j
  obtain ⟨b,i,k⟩ := (isFunc_iff.mp r).2.2 _ a'
  have y' := d.elem.entry s.trans t.trans p k
  have eq : f₁ n = n := by
    obtain ⟨α,v,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a'
    exact d.moves.1 _ (v.trans d.original.1)
  rw [eq] at y'
  exact ⟨b,i,isFunc_unique z.2.1 w y' ▸ e⟩

structure Scale (M L K : Z) (f : Z → Z) : Prop where
  mem : K ∈ M
  ord : K.IsOrdinal
  graph : graphOn L f ∈ M
  into : ∀ i ∈ L, f i ∈ K
  lt : ∀ i ∈ L, ∀ j ∈ L, f i ∈ f j ↔ i ∈ j
  high : ∀ x ∈ K, ∃ i ∈ L, x ∈ f i
  cont : ∀ a ∈ L, Omega.Count M omegaZ a →
    Omega.Count M omegaZ (f a) ∧ ∀ x ∈ f a, ∃ i ∈ a, x ∈ f i

theorem scale (d : Images M N γ η θ ζ f₁) (l : Omega.Big M κ) (ht : κ < θ) :
    ∃ K, Scale M Λ K f₁ := by
  have s := d.source.1
  have t := d.target
  have k := ranked l.card.1 ht
  have low' : Λ ⊆ M₀ := fun _ i => s.trans _ k i
  have h := d.model.1.restrictGraph d.graph l.card.1 low'
  have q := Preserve.low (d.elem.maps k)
  have o := maps_ordinal d.elem s.trans t.trans k (isOrdinal_toZFSet _)
  have z (i) (j : i ∈ Λ) := (d.elem.mem (low' j) k).mp j
  let K := (f₁ Λ).sep fun x => ∃ i ∈ Λ, ∃ y ∈ f₁ Λ, pair i y ∈ graphOn Λ f₁ ∧ x ∈ y
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ y ∈ v (some 1), pair i y ∈ v (some 2) ∧ v none ∈ y) := by firstOrder
  have a : K ∈ M := e.sep d.model.1 q ![Λ,f₁ Λ,graphOn Λ f₁] (by
    intro i; fin_cases i; exact l.card.1; exact q; exact h)
  have hi (x) (u : x ∈ K) : ∃ i ∈ Λ, x ∈ f₁ i := by
    obtain ⟨_,i,j,_,_,p,b⟩ := mem_sep.mp u
    exact ⟨i,j,(pair_graphOn.mp p).2 ▸ b⟩
  have enter (x i) (j : i ∈ Λ) (b : x ∈ f₁ i) : x ∈ K :=
    mem_sep.mpr ⟨o.mem_trans b (z _ j),i,j,_,z _ j,pair_graphOn.mpr ⟨j,rfl⟩,b⟩
  have inc (i) (j : i ∈ Λ) (a) (b : a ∈ Λ) := (d.elem.mem (low' j) (low' b)).symm
  refine ⟨K,a,⟨?_,?_⟩,h,?_,inc,hi,fun _ j => continuous d (low' j)⟩
  · intro x u y v
    obtain ⟨i,j,w⟩ := hi _ u
    exact enter _ _ j ((o.mem (z _ j)).mem_trans v w)
  · exact fun i j w => (o.mem (mem_sep.mp w).1).mem_trans i j
  intro i j
  obtain ⟨b,u,v⟩ := (regular_tall d.model l).limit.2 _ j
  exact enter _ _ u ((inc _ j _ u).mpr v)
end
end CanonicalContinuum.Stationary
