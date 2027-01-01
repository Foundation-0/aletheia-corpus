import Erdos1183.WorldPhysical
import Erdos1183.WorldPassing

/-! Uniformity is local in the clock index. All word lengths use the
same fixed allowances and the same starting point of the hierarchy. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

def ReadyForTrials (A : Setup F) (C D : ℕ) :=
  ∀ H τ : ℕ, ∀ᶠ n in atTop,
    ∀ P : World, P.H = H → P.B = τ → AllTrials A P C D n

theorem uniform_mixed (h : ReadyForTrials A C (4*F.c+20)) : LocalEstimate A C := by
  intro H τ
  filter_upwards [h H τ,moments A H τ C,eventually_ge_atTop 5] with n g t hn
  intro P hH hτ N S ht _
  subst H τ
  exact price_of_trials (g P rfl rfl) t hn ht

theorem words_of_trials
    (h : ∀ (F : Profile 64) (A : Setup F) (C : ℕ), Calibrated A (4*F.c+20) C →
      ReadyForTrials A C (4*F.c+20)) :
    LinearWords := by
  obtain ⟨F⟩ := profile_exists 64
  obtain ⟨A,C,hc⟩ := calibrate F le_rfl (D := 4*F.c+20) le_rfl
  exact linear_words_of_price hc.legal (uniform_mixed (h F A C hc))

end
end Erdos1183.World
