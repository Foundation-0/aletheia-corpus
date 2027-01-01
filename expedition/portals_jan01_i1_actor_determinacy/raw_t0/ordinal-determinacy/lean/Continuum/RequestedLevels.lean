import Continuum.CustomIteration
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {φ : Form (Fin 1)} {S₁ : Stages.Series} {i₁ j₁ : UniversalDet.Ord}
open UniversalDet.Stages

/-- The three selectors are fixed formulas independent of the ground. -/
theorem selectors :
    ∃ f g h : Form (Fin 1), ∀ V, ModelsZF V → ∀ α β γ,
      Next V Ω₀ α → Next V α β → Next V β γ →
        Specifies f V α.toZFSet ∧ Specifies g V β.toZFSet ∧ Specifies h V γ.toZFSet := by
  obtain ⟨f,g,s⟩ := widths
  obtain ⟨h,t⟩ := succ_spec g
  exact ⟨f,g,h,fun V m _ _ _ a b c =>
    ⟨(s V m _ _ a b).1,(s V m _ _ a b).2,t V m _ _ (s V m _ _ a b).2 c⟩⟩

theorem requested_levels :
    ∃ f g h : Form (Fin 1),
      Family.Complete (iteration f) ∧ Family.Complete (iteration g) ∧
      Family.Complete (iteration h) ∧ ∀ K V, Basis K → (K : Set Z).Countable →
        ∀ α β γ, Next V Ω₀ α → Next V α β → Next V β γ →
          (ListsFrom K V α → (stages f K 0).γ = α ∧ (stages g K 0).γ = β) ∧
          (ListsFrom K V β → (stages f K 0).γ = α ∧ (stages h K 0).γ = γ) := by
  obtain ⟨f,g,h,t⟩ := selectors
  refine ⟨f,g,h,complete _,complete _,complete _,?_⟩
  intro K V k cnt α β γ a b c
  constructor
  · intro l
    obtain ⟨r,u,s,w⟩ := l.two_levels a b
    obtain ⟨δ,j⟩ := next_exists k.model s.mem
    obtain ⟨p,q,_⟩ := t K k.model _ _ _ r s j
    exact ⟨first_bound k cnt p u,first_bound k cnt q w⟩
  intro l
  obtain ⟨r,u,s,w⟩ := l.two_levels a c
  have i := ((l.successors a b c).2 (b.above l.outer.1 a.mem).le).1
  obtain ⟨p,_,q⟩ := t K k.model _ _ _ r i s
  exact ⟨first_bound k cnt p u,first_bound k cnt q w⟩
end
end CanonicalContinuum.Long
