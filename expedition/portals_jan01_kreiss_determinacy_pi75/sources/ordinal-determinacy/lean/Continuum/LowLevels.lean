import Continuum.LowPredicates
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}

def DefinedAt (ξ : Form (Fin 2)) (H w C X B : Z) :=
  ∃ T ∈ H, Part ξ H C X T ∧ FiniteTest H w X T B

theorem defined_code (ξ : Form (Fin 2)) (w c x b : ι) :
    Expressible (fun H v => DefinedAt ξ H (v w) (v c) (v x) (v b)) := by
  unfold DefinedAt
  apply Expressible.bound
  apply Expressible.conj (part_code _ _ _ _)
  apply finite_code

theorem defined_iff {ξ : Form (Fin 2)} (r : Sound D H V) (a : Interprets D H C F ξ)
    (x : X ∈ D) (f : F ∈ D) : DefinedAt ξ H omegaZ C X B ↔ Definable X F B := by
  have k := r.inner.intersection f x
  rw [def_restrict (X := X) (V := X) (fun _ h => h),← r.test x k]
  constructor
  · rintro ⟨_,t,y,u⟩
    obtain rfl := (part_iff r a x t).mp y
    exact u
  exact fun t => ⟨_,r.up k,(part_iff r a x (r.up k)).mpr rfl,t⟩

def Earlier (ξ : Form (Fin 2)) (H w C X i L x : Z) :=
  x ∈ X ∨ ∃ j ∈ i, ∃ Y ∈ H, pair j Y ∈ L ∧ DefinedAt ξ H w C Y x

def Levels (ξ : Form (Fin 2)) (H w C X I L : Z) :=
  (∀ i ∈ I, ∃ Y ∈ H, pair i Y ∈ L) ∧
  ∀ i ∈ I, ∀ Y ∈ H, pair i Y ∈ L → ∀ x ∈ H, x ∈ Y ↔ Earlier ξ H w C X i L x

theorem earlier_code (ξ : Form (Fin 2)) (w c x i l z : ι) :
    Expressible (fun H v => Earlier ξ H (v w) (v c) (v x) (v i) (v l) (v z)) := by
  unfold Earlier
  apply Expressible.disj
  · firstOrder
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply defined_code

theorem levels_code (ξ : Form (Fin 2)) (w c x i l : ι) :
    Expressible (fun H v => Levels ξ H (v w) (v c) (v x) (v i) (v l)) := by
  unfold Levels
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply earlier_code

def Accurate (H X F I L : Z) :=
  ∀ α : UniversalDet.Ord, α.toZFSet ∈ I → ∀ Y ∈ H,
    pair α.toZFSet Y ∈ L ↔ Y = Construct.stage X F α

theorem earlier_iff {ξ : Form (Fin 2)} (r : Sound D H V) (a : Interprets D H C F ξ)
    (m : X ∈ D) (f : F ∈ D) (i : A₀ ∈ D) (q : Accurate H X F A₀ L) :
    Earlier ξ H omegaZ C X A₀ L x ↔ x ∈ Construct.stage X F α := by
  rw [Earlier,Construct.mem_stage]
  apply or_congr_right
  constructor
  · rintro ⟨j,k,Y,y,h,e⟩
    obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
    obtain rfl := (q β k Y y).mp h
    exact ⟨β,l,(defined_iff r a (stage_value r.inner m f (r.inner.trans _ i k)).1 f).mp e⟩
  rintro ⟨β,l,t⟩
  have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  have b := (stage_value r.inner m f (r.inner.trans _ i k)).1
  exact ⟨_,k,_,r.up b,(q _ k _ (r.up b)).mpr rfl,(defined_iff r a b f).mpr t⟩

end
end CanonicalContinuum.Low
