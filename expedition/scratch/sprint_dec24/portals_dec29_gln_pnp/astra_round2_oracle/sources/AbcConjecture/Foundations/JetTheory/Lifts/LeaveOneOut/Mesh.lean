module

public import AbcConjecture.Foundations.JetTheory.Lifts.CurveLattice
public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace AbcFoundations.JetTheory.LeaveOne
open HCone

variable {L : Type*} [RkLat L] {x z : Fil L} {R ϑ : ℝ} {r : ℕ}

theorem inRange_zero (hR : 0 ≤ R) : InRange (0 : Fil L) R :=
  ⟨Fil.const_step_of_le (neg_nonpos.2 hR), fun _ ha => Fil.const_step_of_lt (hR.trans_lt ha)⟩

theorem nrm_le_of_inRange (hL : mass L = 1) (hR : 0 ≤ R) (hx : InRange x R) : nrm x ≤ R := by
  have := Fil.nrm_sq_le_of_range hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem nrm_ind_le (hL : mass L = 1) (S : L) : nrm (Fil.ind S) ≤ 1 := by
  have := Fil.val_le_mass S
  rw [hL, ← Fil.nrm_ind_sq, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_inner_ind_le (hL : mass L = 1) (S : L) (x : Fil L) : |ip (Fil.ind S) x| ≤ nrm x :=
  (abs_coneInner_le _ _).trans (mul_le_of_le_one_left (nrm_nonneg x) (nrm_ind_le hL S))

theorem abs_mean_le (hL : mass L = 1) (x : Fil L) : |x.mean| ≤ nrm x := by
  simpa [Fil.ind_top, Fil.inner_const_left] using abs_inner_ind_le hL ⊤ x

theorem inner_eq_of_onMesh (hϑ : 0 < ϑ) (hz : OnMesh z ϑ (r * ϑ)) (u : Fil L) :
    ip z u = -(r * ϑ) * u.mean + ϑ * ∑ v : Fin (2 * r), ip (Fil.ind (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have pieces := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => Fil.intervalIntegrable_inner_ind_step z u _ _
  have piece : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, ip (Fil.ind (z.step a)) u =
      ϑ * ip (Fil.ind (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => ip (Fil.ind (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hϑ, div_le_iff₀ hϑ]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [Fil.inner_eq_layerCake_integral (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * ip (Fil.ind (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => piece k, pieces]
  congr 2 <;> push_cast <;> ring

theorem onMesh_round (hϑ : 0 < ϑ) (hz : InRange z R) (hr : R ≤ r * ϑ) : OnMesh (z.round ϑ 0 hϑ) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hϑ.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [Fil.round_step, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hϑ] at this
    rw [sub_zero]
    linarith

end AbcFoundations.JetTheory.LeaveOne
