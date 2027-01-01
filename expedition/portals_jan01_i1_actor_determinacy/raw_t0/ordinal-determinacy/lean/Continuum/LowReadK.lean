import Continuum.LowArchive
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
variable {ℓ ℓ₀ ℓ₁ : Language} {ξ θ : Form (Fin 2)}
local notation "RD" => rankIn M ε
local notation "RJ" => rankIn J ε
theorem Library.world (v : Library H M V J α τ ε ℓ₀ ℓ) (k : τ < ε) :
    Long.world RD RJ τ.toZFSet = rankIn (Long.world M J τ.toZFSet) ε := by
  have j := v.win
  have a := j.ordinal k
  have t := v.tiny a (isOrdinal_toZFSet _)
  have d := restrict_description v.old v.cut
  have e : ∀ x ∈ RD, x ∈ Long.world RD RJ τ.toZFSet ↔ x ∈ Long.world M J τ.toZFSet := by
    intro x h
    have b := (Long.inner_code ℓ₀ (0 : Fin 2) 1).transfer v.cut.2.2 j.old.base.trans
      j.old.outer.trans ![τ.toZFSet,x] (by intro i; fin_cases i; exact a; exact h)
    exact (Long.inner_iff («E₀» := Long.bare RJ) t d h).symm.trans (b.trans (Long.inner_iff («E₀» := Long.bare J) v.setup v.old (j.old.sub h)))
  ext x
  rw [rankIn_iff]
  constructor
  · intro h
    have y := (mem_sep.mp h).1
    exact ⟨(e _ y).mp h,(rankIn_iff.mp y).2⟩
  rintro ⟨h,l⟩
  exact (e _ (rankIn_iff.mpr ⟨(mem_sep.mp h).1,l⟩)).mpr h

def LanguageK (ℓ : Language) (ξ : Form (Fin 2)) (φ : Form (Fin 1)) (ℓ₁ : Language) :=
  ∀ H K : Z, H.IsTransitive → K ⊆ H → (∀ x, ReadK ℓ ξ φ H x ↔ x ∈ K) →
    Describes ℓ₁ H (Long.bare K)

theorem languageK (ℓ : Language) (ξ : Form (Fin 2)) (φ : Form (Fin 1)) :
    ∃ ℓ₁, LanguageK ℓ ξ φ ℓ₁ := by
  obtain ⟨q,t⟩ := readK_code ℓ ξ φ (0 : Fin 1)
  refine ⟨⟨q,.pred 0⟩,?_⟩
  intro H K h s e
  exact ⟨s,fun x k => (t H h (fun _ => False) (fun _ => x) (fun _ => k)).trans (e x),
    fun _ _ => Iff.rfl⟩

theorem describeK {φ : Form (Fin 1)} (v : Library H M V J α τ ε ℓ₀ ℓ) (k : τ < ε)
    (u : K = Long.world M J τ.toZFSet) (e : NamesRank ξ) (o : Long.Specifies φ H τ.toZFSet)
    (t : LanguageK ℓ ξ φ ℓ₁) : Describes ℓ₁ H (Long.bare (rankIn K ε)) := by
  rw [u,← v.world k]
  exact t _ _ v.win.sides.trans (fun _ h => v.win.sides.up (mem_sep.mp h).1)
    (fun _ => v.readK e k o)

end
end CanonicalContinuum.Low
