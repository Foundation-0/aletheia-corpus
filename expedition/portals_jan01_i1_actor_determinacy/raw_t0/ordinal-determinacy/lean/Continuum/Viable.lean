import Continuum.CorrectRows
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

def Right (P X i y x : Z) := pair (pair i x) y ∈ P ↔ x ∈ X

def Viable (J K T R P H i y : Z) :=
  pair i y ∈ H ∧ ∀ j ∈ J, ∃ z ∈ T, pair j z ∈ H ∧
    ∀ x ∈ K, pair i x ∈ R → pair j x ∈ R →
      (pair (pair i x) y ∈ P ↔ pair (pair j x) z ∈ P)

theorem viable_code (j k t r p h i y : ι) : Expressible (fun _ v =>
    Viable (v j) (v k) (v t) (v r) (v p) (v h) (v i) (v y)) := by
  unfold Viable; firstOrder <;> apply Limit.pair_link

theorem Choices.viable (c : Choices M I J K T R P X H) (b : pair i y ∈ H)
    (v : Correct K R P X i y) : Viable J K T R P H i y := by
  refine ⟨b,?_⟩
  intro j j'
  obtain ⟨z,z',t,p⟩ := c.correct _ j'
  exact ⟨z,z',t,fun _ x r s => (v _ x r).trans (p _ x s).symm⟩

def Settles (J K T R P H X A : Z) :=
  ∀ x ∈ K, ∀ i ∈ J, ∀ y ∈ T, Viable J K T R P H i y → pair i x ∈ R →
    (∀ z ∈ A, pair i z ∈ R ∧ Right P X i y z) → Right P X i y x

def Dispute (I J K T R P H X F x : Z) :=
  ∃ i ∈ J, ∃ y ∈ T, Viable J K T R P H i y ∧ pair i x ∈ R ∧
    (∀ j ∈ I, ∀ z ∈ K, pair j z ∈ F → pair i z ∈ R ∧ Right P X i y z) ∧ ¬ Right P X i y x

def contests (M I J K T R P H X : Z) :=
  filterPairs (prod (histories M I K) K) (Dispute I J K T R P H X)

theorem contests_mem (m : ModelsZF M) (l : I ∈ M) (j : J ∈ M) (k : K ∈ M) (t : T ∈ M)
    (r : R ∈ M) (p : P ∈ M) (h : H ∈ M) (b : X ∈ M) :
    contests M I J K T R P H X ∈ M := by
  let w := fun i : Fin 8 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 8))) → Z) =>
    Dispute (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) (v (w 6)) (v (w 7))
      (v (some none)) (v none)) := by
    unfold Dispute Right
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (viable_code _ _ _ _ _ _ _ _)
    firstOrder <;> apply Limit.pair_link
  have u : InModel M ![I,J,K,T,R,P,H,X] := by
    intro i; fin_cases i; exact l; exact j; exact k; exact t; exact r; exact p; exact h; exact b
  have z := m.product (histories_mem m l k) k
  obtain ⟨φ,c⟩ := e
  apply m.filter z _ _ u φ
  exact fun _ x _ y _ i => c _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z i)).cons x).cons y)

def seen (I K F : Z) := K.sep fun x => ∃ i ∈ I, pair i x ∈ F

theorem observed (m : ModelsZF M) (l : I ∈ M) (k : K ∈ M) (f : F ∈ M)
    (u : UniqueValues F) : seen I K F ∈ M ∧ Lists M I (seen I K F) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  exact ⟨e.sep m k ![I,F] (by intro i; fin_cases i; exact l; exact f),
    F,f,u,fun _ j => (mem_sep.mp j).2⟩

end
end CanonicalContinuum.Recovery
