import Continuum.Viable
namespace CanonicalContinuum.Recovery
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

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet

def FirstError (K F P X a y i : Z) :=
  (∃ x ∈ K, pair i x ∈ F ∧ ¬ Right P X a y x) ∧
    ∀ j ∈ i, ∀ z ∈ K, pair j z ∈ F → Right P X a y z

def errors (I K T F P X a : Z) := filterPairs (prod T I) (FirstError K F P X a)

theorem errors_mem (m : ModelsZF M) (l : I ∈ M) (k : K ∈ M) (t : T ∈ M)
    (f : F ∈ M) (p : P ∈ M) (b : X ∈ M) (w : a ∈ M) : errors I K T F P X a ∈ M := by
  let w' := fun i : Fin 5 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 5))) → Z) =>
    FirstError (v (w' 0)) (v (w' 1)) (v (w' 2)) (v (w' 3)) (v (w' 4)) (v (some none)) (v none)) := by
    unfold FirstError Right; firstOrder <;> apply Limit.pair_link
  have u : InModel M ![K,F,P,X,a] := by
    intro i; fin_cases i; exact k; exact f; exact p; exact b; exact w
  have z := m.product t l
  obtain ⟨φ,c⟩ := e
  apply m.filter z _ _ u φ
  exact fun _ x _ y _ i => c _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z i)).cons x).cons y)

theorem errors_unique (o : I.IsOrdinal) : UniqueValues (errors I K T F P X a) := by
  have no (y i j) (e : pair y i ∈ errors I K T F P X a)
      (f : pair y j ∈ errors I K T F P X a) (p : i ∈ j) : False := by
    obtain ⟨x,x',w,h⟩ := (pair_filterPairs.mp e).2.1
    exact h ((pair_filterPairs.mp f).2.2 _ p _ x' w)
  intro y i j u v
  have t := o.mem (pair_mem_prod.mp (pair_filterPairs.mp u).1).2
  have r := o.mem (pair_mem_prod.mp (pair_filterPairs.mp v).1).2
  exact ((t.mem_trichotomous r).resolve_left (no _ _ _ u v)).resolve_right (no _ _ _ v u)

theorem all_errors (o : I.IsOrdinal) (a' : a ∈ J) (s : seen I K F ⊆ slot K R a)
    (f : IsFunc I K F) (d : ∀ i ∈ I, ∀ x, pair i x ∈ F →
      Dispute I J K T R P H X (takeBelow i F) x) :
    Iteration.Covers (slot T H a) I (errors I K T F P X a) := by
  intro i i'
  obtain ⟨x,x',v⟩ := (isFunc_iff.mp f).2.2 _ i'
  obtain ⟨b,_,z,_,q,w,u,h⟩ := d _ i' _ v
  obtain ⟨y,y',t,r⟩ := q.2 _ a'
  have k (j) (p : j ∈ I) (x) (g : x ∈ K) (b : pair j x ∈ F) :=
    (mem_sep.mp (s (mem_sep.mpr ⟨g,j,p,b⟩))).2
  refine ⟨y,mem_sep.mpr ⟨y',t⟩,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨y',i'⟩,⟨x,x',v,?_⟩,?_⟩⟩
  · exact fun e => h ((r _ x' w (k _ i' _ x' v)).trans e)
  intro j p x g b
  have j' := o.mem_trans p i'
  obtain ⟨s',u'⟩ := u _ j' _ g (take_pair.mpr ⟨b,p⟩)
  exact (r _ g s' (k _ j' _ g b)).symm.trans u'

end
end CanonicalContinuum.Recovery
