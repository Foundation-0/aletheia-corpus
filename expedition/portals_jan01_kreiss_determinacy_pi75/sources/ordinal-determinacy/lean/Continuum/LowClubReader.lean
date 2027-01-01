import Continuum.LowBuilt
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
open CanonicalContinuum.Algebras
variable {ξ θ χ : Form (Fin 2)}
def Positive (H C A : Z) :=
  ∃ w ∈ H, Seed.Omega w ∧ ∃ S ∈ H, ClubCode.Space H w C S ∧
    (∀ x ∈ A, x ∈ S) ∧ ClubCode.Contains H w C A

theorem positive_code (c a : ι) : Expressible (fun H v => Positive H (v c) (v a)) := by
  unfold Positive
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.conj
  · firstOrder
  apply ClubCode.contains_code

theorem positive (v : Window H M V α τ ε) (u : Canonical.Identity M V)
    (c : C ∈ rankIn M ε) (a : A ∈ rankIn M ε) :
    Positive H C A ↔ A ∈ club (rankIn M ε) C := by
  have b := v.sides
  have m := v.old.sub c
  have y := small_samples v.old v.lists.sub v.lists.plays c
  have e := u.samples _ m
  have q : Positive H C A ↔ A ⊆ CountableIn V C ∧ OnClub V C A := by
    constructor
    · rintro ⟨_,_,s,_,k,t,p,o⟩
      obtain rfl := Seed.omega_iff.mp s
      obtain rfl := (b.samples c k).mp t
      exact ⟨fun {_} => p _,(b.test_contains c y).mp o⟩
    rintro ⟨p,o⟩
    exact ⟨_,b.up b.inner.omega_mem,Seed.omega_iff.mpr rfl,_,b.up y,
      (b.samples c (b.up y)).mpr rfl,fun _ h => p h,(b.test_contains c y).mpr o⟩
  rw [q,e,club_iff,← Cross.same b.inner c, Cross.on_club b.inner c,and_iff_left a]
  exact and_congr_right (u.clubs _ m _ (v.old.sub a))

def ClubReader (ξ : Form (Fin 2)) :=
  ∀ H : Z, H.IsTransitive → ∀ C ∈ H, ∀ A ∈ H, Holds H ξ ![C,A] ↔ Positive H C A

theorem club_reader : ∃ ξ, ClubReader ξ := by
  obtain ⟨ξ,p⟩ := positive_code (0 : Fin 2) 1
  exact ⟨ξ,fun H b C c A a => p H b (fun _ => False) ![C,A]
    (by intro i; fin_cases i; exact c; exact a)⟩

theorem interprets_club (v : Window H M V α τ ε) (u : Canonical.Identity M V)
    (r : ClubReader ξ) (c : C ∈ rankIn M ε) :
    Interprets (rankIn M ε) H C (club (rankIn M ε) C) ξ :=
  fun _ a => (r _ v.sides.trans _ (v.sides.up c) _ (v.sides.up a)).trans (positive v u c a)

end
end CanonicalContinuum.Low
