import Erdos1183.CleanSeedOnly

/-! Conditional price of a failed early grid on an arbitrary
address support. The upper bound is uniform in the membership
criterion of the conditioning event. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

open Erdos1183.Tree.Dyadic
variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {B : ℕ} {F : Profile B} {A : Erdos1183.Tree.Compare.Clock.Setup F} {P : World} {S U : Finset ℕ}

theorem plot_union (A : Erdos1183.Tree.Compare.Clock.Setup F)
    (h : ∀ ω ∈ E, ¬ Plots A P i n (X ω)) (μ : Law Ω) :
    μ.P E ≤ μ.P {ω | ω ∈ E ∧ PanelFailure P i n A.light.A (X ω)} +
      μ.P {ω | ω ∈ E ∧ PanelFailure P i n A.heavy.A (X ω)} := by
  let bad := fun b : Bool =>
    {ω | ω ∈ E ∧ PanelFailure P i n (if b then A.light.A else A.heavy.A) (X ω)}
  refine le_trans (μ.union_bound univ bad ?_) (by rw [Fintype.sum_bool]; exact le_rfl)
  intro ω hω
  by_cases hl : PanelFailure P i n A.light.A (X ω)
  · exact ⟨true,mem_univ _,hω,hl⟩
  refine ⟨false,mem_univ _,hω,?_⟩
  change PanelFailure P i n A.heavy.A (X ω)
  by_contra hh
  apply h ω hω
  intro d hd
  exact ⟨not_not.mp (fun hx => hl ⟨d,hd,hx⟩),not_not.mp (fun hx => hh ⟨d,hd,hx⟩)⟩

theorem seed_price (h : SeedRoom A P.B D n) (hz : P.shift = 0)
    (hs : U ⊆ S) (hu : U.card ≤ n^(F.c+3)) (hx : ∀ ω ∈ E, X ω ⊆ U)
    (hp : ∀ a : FixedSeed P S (seedEpoch P.B (idx n)),
      μ.P {ω | ω ∈ E ∧ a.Y ⊆ X ω} ≤ a.price)
    (hb : ∀ ω ∈ E, ¬ Plots A P (idx n-C) n (X ω)) :
    μ.P E ≤ 1/(n:ℝ)^D := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h.large
  have hn' : 0 < (n:ℝ) := by linarith only [hn]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hn'
  rw [one_mul,mul_assoc,← pow_succ]
  refine le_trans (mul_le_mul_of_nonneg_right (plot_union A hb μ) (by positivity)) ?_
  rw [add_mul]
  exact (add_le_add (seed_one hz hs hp h h.light hu hx _)
    (seed_one hz hs hp h h.heavy hu hx _)).trans (by linarith only [hn])

end
end Erdos1183.Terminal.Run
