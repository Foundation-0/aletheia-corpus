import Continuum.LowSelect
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations
def interpreted (lang : Language) (φ : Form (Fin 2)) : Form (Fin 2) :=
  .conj (rename (fun _ => 0) lang.inside)
    (.conj (rename (fun _ => 1) lang.inside) (lang.restrict φ))

theorem interpreted_iff {lang : Language} {φ : Form (Fin 2)}
    (k : Search.Code.Describes lang H (Long.bare D)) (x : X ∈ H) (a : A ∈ H) :
    Holds H (interpreted lang φ) ![X,A] ↔ X ∈ D ∧ A ∈ D ∧ Holds D φ ![X,A] := by
  have h : InModel H ![X,A] := by intro i; fin_cases i; exact x; exact a
  have u := Language.holds_restrict k φ _ h
  unfold Holds interpreted
  rw [Form.sat,Form.sat,sat_rename,sat_rename]
  exact and_congr (k.inside X x) (and_congr (k.inside A a) u)

theorem selection (lang : Language) :
    ∃ φ : Form (Fin 2), ∀ H D, Search.Code.Describes lang H (Long.bare D) → ModelsZF D →
      ∃ α : UniversalDet.Ord, 0 < α ∧ α.toZFSet ∈ D ∧ ∃ A,
        Defines H φ α.toZFSet A ∧ IsPayoff D α.toZFSet A ∧
          (Psi D ∨ Broken D α.toZFSet A) := by
  obtain ⟨f,e⟩ := select_code (0 : Fin 2) 1
  refine ⟨interpreted lang f,?_⟩
  intro H D k m
  obtain ⟨α,l,x,A,w,p,h⟩ := select_exists m
  refine ⟨α,l,x,A,⟨k.sub x,k.sub p.1,?_⟩,p,h⟩
  intro Y y B b
  rw [interpreted_iff k y b]
  have t (Y B : Z) (a : Y ∈ D) (s : B ∈ D) : Holds D f ![Y,B] ↔ Select D Y B :=
    e D m.trans (fun _ => False) ![Y,B] (by intro i; fin_cases i; exact a; exact s)
  constructor
  · rintro ⟨a,u,g⟩
    exact select_unique m a u x p.1 ((t _ _ a u).mp g) w
  rintro ⟨rfl,rfl⟩
  exact ⟨x,p.1,(t _ _ x p.1).mpr w⟩

end
end CanonicalContinuum.Low
