module

public import AbcConjecture.Foundations.Heights.Transfer.Height
import AbcConjecture.Foundations.Heights.RealPlace.Construction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)

private theorem lam_sq_le_log {u : ℕ → ℕ} (h : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.sz fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.sz fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lam_sq_le, (Regime.Exp.tendsto_log h.2.1).1.eventually_const_lt (half_lt_self pos),
    Regime.tendsto_J.eventually_gt_atTop 0] with i hi hlog hJ
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJ] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [LimitPlaceIndex.u] at hlog
  linarith

theorem exists_infPlace (u : ℕ → ℕ) : ∃ v : S.LimPlace, (LimitPlaceIndex.inf u).IsAdmissiblePlace R → v.Laws ∧ InfLink u v := by
  by_cases h : (LimitPlaceIndex.inf u).IsAdmissiblePlace R
  · obtain ⟨P⟩ := S.d.nonempty_realPlace R.U R.hU u S.lam (S.lam_top.mono_left R.hU) (S.lam_sq_le_log h)
    obtain ⟨ι, hι, ctr, val⟩ := exists_embed P
    exact ⟨realPlace P ι, fun _ => ⟨realPlace_laws hι ctr val, realPlace_link hι val⟩⟩
  · let : Hadamard PUnit := { exists_mid := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul GroupSeq PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, auxiliaryFunction₃ := fun _ _ => 0 }, fun h' => absurd h' h⟩
end Setup

end AbcFoundations.Heights
