import Continuum.LowPersist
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

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
/-- For each name we may use a different countable witnessing model N. -/
def Checks (K V M P R : Z) (ρ α η : UniversalDet.Ord) :=
  ∀ U ∈ M, ∃ N : Z, (N : Set Z).Countable ∧ U ∈ N ∧
    ∀ H, Forcing.Generic N P R H →
      ListsFrom K (extension N H) ρ ∧
      result (extension N H) α.toZFSet η.toZFSet = Berkeley.sets V η.toZFSet

theorem via_checks (l : ListsFrom K V ρ) (m : (M : Set Z).Countable)
    (p : Criterion V A₀ Y₀) (o : α ≤ ρ) (a : A₀ ∈ K) (y : Y₀ ∈ K)
    (k : Berkeley.sets V Y₀ ∈ K) (s : K ⊆ M)
    (b : Base M P R) (h : IsTop P R t) (g : Forcing.Generic M P R G)
    (u : ∀ H, Forcing.Generic M P R H → ListsFrom K (extension M H) ρ)
    (d : Checks K V M P R ρ α η) :
    result V₁ A₀ Y₀ = Berkeley.sets V Y₀ := by
  ext x
  have v := p.full l.outer.1 (l.sub a) (l.sub y)
  constructor
  · intro z
    by_contra e
    obtain ⟨F,f,rfl⟩ := (eval_extension _ _ _).mp (result_iff.mp z).1.2
    obtain ⟨r,w,i⟩ := persist b h (s a) (s y) (s k) f g z e
    obtain ⟨N,n,j,q⟩ := d F f
    obtain ⟨H,g₁,g₂,t⟩ := through_both b m n w
    obtain ⟨r₁,r₂⟩ := q H g₂
    obtain ⟨x',y'⟩ := i H g₁ t
    obtain ⟨⟨sub,_⟩,x⟩ := result_iff.mp x'
    have test := (compare_tests p l (u H g₁) a (Limit.Packing.sub o) y).mpr x
    apply y'
    rw [← r₂]
    exact result_iff.mpr ⟨⟨sub,(eval_extension N H _).mpr ⟨_,j,rfl⟩⟩,
      (compare_tests p l r₁ a (Limit.Packing.sub o) y).mp test⟩
  intro z
  have i := l.ground.trans _ k z
  rw [← v] at z
  obtain ⟨⟨sub,_⟩,t⟩ := result_iff.mp z
  exact result_iff.mpr ⟨⟨sub,(u G g).sub i⟩,
    (compare_tests p l (u G g) a (Limit.Packing.sub o) y).mp t⟩

end
end CanonicalContinuum.Low
