import Erdos1183.CleanBlend
import Erdos1183.CleanWitnessBook
import Erdos1183.CleanStagePrice

/-!
Perform the second conditioning of the supermask and the simultaneous
direct witness restrictions. The retained law still supports the
first-conditioned remote histories. The pruning test sees only
anchored shortage loads, with no previous witness moment.
-/
namespace Erdos1183.Near.Stage
open Finset Law Remote Schedule
open scoped Classical
noncomputable section

variable {Ω τ σ ι W K : Type*} {κ : ι → Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    [Fintype τ] [Fintype σ] [Fintype W] [DecidableEq W] [DecidableEq K]
    {μ : Law Ω} {S : Ω → Stage τ ι κ} {hits : Ω → τ → Finset W}
    {block : Ω → ι → Finset W} {r : σ → Restriction K} {J n : ℕ}
    {t : ℝ} {fee : W → ℝ}

def survived (μ : Law Ω) (S : Ω → Stage τ ι κ) (hits : Ω → τ → Finset W) (t : ℝ) :=
  {x | 0 < μ.mass x ∧ x ∈ cleared S hits t}

theorem survived_mass (h : ∀ w, μ.P (overflow S hits t w) ≤ fee w) :
    1 - ∑ w, fee w ≤ μ.P (survived μ S hits t) := by
  refine (cleared_mass h).trans_eq ?_
  apply sum_congr rfl
  intro x _
  rcases (μ.nonneg x).eq_or_lt with he|he
  · simp [← he]
  simp [ind,cut,survived,he]

variable [DecidableEq τ] [DecidableEq σ]

theorem direct (q : ∀ x, Pins (S x).law (witnessRate J) K)
    (w : Witnesses r J n) (hs : Levy.charge J ≤ 1/2)
    (size : ∀ x, 0 < μ.mass x → ∀ j, ((S x).scope j).Nonempty ∧
      Levy.charge J*((S x).scope j).card ≤ 1/2)
    (inc : ∀ x, 0 < μ.mass x → ∀ j, ∀ i ∈ (S x).scope j,
      ∃ k ∈ hits x j, k ∈ block x i)
    (width : ∀ x, 0 < μ.mass x → ∀ i, t*(block x i).card ≤ Levy.charge J/8)
    (tail : ∀ k, μ.P (overflow S hits t k) ≤ fee k)
    (total : ∑ k, fee k < 1) :
    ∃ ρ, Result μ (fun x => (S x).blend ((q x).stage r))
      (survived μ S hits t) (Levy.charge J) (1-∑ k, fee k) ρ := by
  refine extend (sub_pos.mpr total) (survived_mass tail) (Real.exp_pos _).le hs ?_
  intro x hx
  have hy : Load univ (S x).scope (S x).price (Levy.charge J/8) := by
    rw [show Levy.charge J/8 = (Levy.charge J/2)/4 by ring]
    apply lift_load (cleared_load hx.2) (inc x hx.1)
    intro i
    rw [show Levy.charge J/2/4 = Levy.charge J/8 by ring]
    exact width _ hx.1 _
  exact blend_within rfl (size _ hx.1) (w.scope (q x)) hy (w.load (q x))

end
end Erdos1183.Near.Stage
