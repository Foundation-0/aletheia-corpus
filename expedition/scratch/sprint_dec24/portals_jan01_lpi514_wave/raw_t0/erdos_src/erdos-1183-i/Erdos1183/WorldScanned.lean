import Erdos1183.WorldScan
import Erdos1183.WorldModel

/-! Sitewise comparison for fair-bit queries. No summation over
unobserved labels appears in the main term. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

theorem visible {r s : Record} (he : Record.view H r = Record.view H s) :
    test P i g U H I w r → test P i g U H I w s := by
  intro h x hx
  have hh := Record.view_iff.mp he x hx
  rcases h x hx with hv|⟨u,hu,hv⟩
  · exact Or.inl ((Record.Same.shift hh P _ _).symm.trans hv)
  exact Or.inr ⟨u,hu,(Record.Same.mask hh P _ _).symm.trans hv⟩

def event (P : World) (i g U : ℕ) (H I : Finset ℕ) (w : ℕ → Bool)
    (R : α → Record) := {a | test P i g U H I w (R a)}

theorem compare (z : P.Model S A B D U U R μ c) (hs : H ⊆ S) :
    μ.P (event P i g U H I w R) ≤
      Real.exp (c*H.card) * z.display.source.law.P (event P i g U H I w R) := by
  have hr : Sees (fun a => Record.view H (R a)) (ind (event P i g U H I w R)) := by
    intro x y he
    have hh : x ∈ event P i g U H I w R ↔ y ∈ event P i g U H I w R :=
      ⟨visible he,visible he.symm⟩
    by_cases hx : x ∈ event P i g U H I w R
    · rw [ind_of_mem hx,ind_of_mem (hh.mp hx)]
    rw [ind_of_notMem hx,ind_of_notMem (mt hh.mpr hx)]
  have hh := z.against.sites hs _ hr (ind_nn _)
  rwa [cut_univ] at hh

variable (h : Span P i g A B D) (hs : H ⊆ S)
    (hu : Set.InjOn (P.refined i) ↑H) (ht : ∀ u ∈ I, i ≤ u ∧ u < U)
include h hs hu

include ht in
theorem weighted (z : P.Model S A B D U U R μ c) :
    μ.P (event P i g U H I w R) ≤
      Real.exp (c*H.card) * ((1/2:ℝ)^H.card *
        z.display.source.law.E (multiplier R P i H I)) := by
  refine (compare z hs).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [Law.P,source_E,source_E,← Law.E_mul]
  apply Law.E_mono
  intro ξ
  rw [← Law.E_mul]
  apply Law.E_mono
  intro y
  have hb := read_bound (w := w) (z.display.decoded ξ y) z.display.valid h hs hu ht
  refine le_trans ?_ hb
  apply Law.E_mono
  intro f
  by_cases he : test P i g U H I w (R (z.display.source.decode ξ y f))
  · simp [ind,cut,event,he]
  simp [ind,cut,event,he]

theorem plain (z : P.Model S A B D U U R μ c) :
    μ.P {a | ∀ x ∈ H, (R a).shift P g U x = w x} ≤ Real.exp (c*H.card)*(1/2:ℝ)^H.card := by
  have hd := weighted (I := ∅) (w := w) h hs hu (by simp) z
  have he : multiplier R P i H ∅ = fun _ => 1 := by funext x; simp [multiplier]
  simpa [event,test,he] using hd

end Scan
end World
end
end Erdos1183
