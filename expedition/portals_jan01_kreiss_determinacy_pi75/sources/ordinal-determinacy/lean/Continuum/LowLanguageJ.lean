import Continuum.LowReadJ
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
theorem rebuild_mem (d : ModelsZF D) (h : Rebuild χ D x) : x ∈ D := by
  obtain ⟨_,_,_,_,_,_,_,u,_,_,f,_,p⟩ := h
  exact in_rel d u f p

theorem rebuild_cut (m : Algebras.Same W M) (u : Reuse.Reflects M ε) (t : Recognizes W M θ) :
    Rebuild θ (rankIn M ε) x ↔ x ∈ rankIn (Berkeley.N W).carrier ε := by
  have q : ∀ x ∈ rankIn M ε, Rebuild θ (rankIn M ε) x ↔ x ∈ (Berkeley.N W).carrier := by
    intro x h
    exact ((rebuild_code (φ := θ) (0 : Fin 1)).transfer u.2.2 u.2.1.trans m.model.trans
      (fun _ => x) (fun _ => h)).trans (m.rebuild t)
  rw [rankIn_iff]
  constructor
  · intro h
    have b := rebuild_mem u.2.1 h
    exact ⟨(q _ b).mp h,(rankIn_iff.mp b).2⟩
  rintro ⟨k,l⟩
  exact (q _ (rankIn_iff.mpr ⟨m.sub k,l⟩)).mpr k

theorem restrict_description {ℓ : Language} (t : Describes ℓ M (Long.bare J))
    (u : Reuse.Reflects M ε) :
    Describes ℓ (rankIn M ε) (Long.bare (rankIn J ε)) := by
  refine ⟨fun _ h => rankIn_iff.mpr ⟨t.sub (rankIn_iff.mp h).1,(rankIn_iff.mp h).2⟩,?_,?_⟩
  · intro x h
    refine (finite_transfer u.2.2 ℓ.inside (v := fun _ => x) (fun _ => h)).trans ?_
    exact (t.inside x (rankIn_iff.mp h).1).trans
      (rankIn_iff.trans (and_iff_left (rankIn_iff.mp h).2)).symm
  intro x h
  exact (finite_transfer u.2.2 ℓ.flagged (v := fun _ => x) (fun _ => h)).trans
    (t.flagged x (rankIn_iff.mp h).1)

def LanguageJ (χ ξ : Form (Fin 2)) (ℓ : Language) :=
  ∀ H J : Z, H.IsTransitive → J ⊆ H → (∀ x, ReadJ χ ξ H x ↔ x ∈ J) →
    Describes ℓ H (Long.bare J)

theorem languageJ (χ ξ : Form (Fin 2)) : ∃ ℓ, LanguageJ χ ξ ℓ := by
  obtain ⟨q,t⟩ := readJ_code χ ξ (0 : Fin 1)
  refine ⟨⟨q,.pred 0⟩,?_⟩
  intro H J h s e
  exact ⟨s,fun x k => (t H h (fun _ => False) (fun _ => x) (fun _ => k)).trans (e x),
    fun _ _ => Iff.rfl⟩

theorem describeJ {ℓ : Language} (v : Window H M V α τ ε) (u : Canonical.Identity M V)
    (g : ClubReader ξ) (s : Recognizes W H χ) (t : Recognizes W M θ)
    (k : Families W (rankIn M ε)) (m : Algebras.Same W M) (r : Reuse.Reflects M ε)
    (l : LanguageJ χ ξ ℓ) :
    Describes ℓ H (Long.bare (rankIn (Berkeley.N W).carrier ε)) := by
  refine l _ _ v.sides.trans (fun _ h => v.sides.up
    (rankIn_iff.mpr ⟨m.sub (rankIn_iff.mp h).1,(rankIn_iff.mp h).2⟩)) ?_
  exact fun _ => (readJ_iff v u g s (cut_reader t r) k).trans (rebuild_cut m r t)

end
end CanonicalContinuum.Low
