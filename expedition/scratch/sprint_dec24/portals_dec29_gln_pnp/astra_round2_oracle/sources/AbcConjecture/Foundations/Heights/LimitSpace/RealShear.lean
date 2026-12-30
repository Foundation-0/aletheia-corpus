module

public import AbcConjecture.Foundations.Heights.LimitSpace.FormInvariance
import AbcConjecture.Foundations.Heights.RealPlaceMaps.Copies

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)
theorem step_of_sizes_inf (hn : 0 < R.n) {u : ℕ → ℕ} (h : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) {w w' : ℕ → ℝ}
    (hw : R.IsSize w) (hw' : R.IsSize w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimData.Step (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hne hZ hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [LimitPlaceIndex.mult, one_smul]
  refine dist_le_zero.1 (W.toLimData.cancel_K h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := Regime.fresh_config hZ.1 fun k : Fin m × Fin 2 => RealPlace.isSize_copySize hw hw' h2 k.2
  have conf : R.Config (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZ
  have conf' := RealPlace.config_add conf (Sum.inl_injective.ne hne) (by
    filter_upwards [h2, RealPlace.log_J_nonneg] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have fam := LimData.Fam.of_config conf
  have fam' := LimData.Fam.of_config conf'
  have clean := @W.height_K_eq' R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, RealPlace.ext m x, RealPlace.ext m x, RealPlace.copy σ y, RealPlace.copy σ y, fam', fam,
    clean _ _ conf' fun _ => trivial, clean _ _ conf fun _ => trivial, ?_, RealPlace.K_ext _ fam x,
    RealPlace.K_copy _ fam fam' y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [RealPlace.K_ext _ fam', Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [BoxCone.nrm_sq, RealPlace.inner_copy_copy₂ _ fam', ite_eq_left rfl]
  · exact (RealPlace.inner_copy_copy₂ _ fam' y l l').trans (ite_eq_right e)
  · refine RealPlace.move_comm W hn h (RealPlace.sizes_copy hne h1 h2 l) conf ?_ (fun j => ?_) fun j => ?_
    · simpa [RealPlace.ext, RealPlace.copy, y] using hx
    · simp [RealPlace.ext, RealPlace.copy, y]
    · simp [RealPlace.ext, RealPlace.copy, y]
theorem step_of_sizes (hn : 0 < R.n) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.IsSize w)
    (hw' : R.IsSize w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimData.Step 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.step_of_sizes_fin hn h hd hw hw' h1 h2
  | inf u => exact W.step_of_sizes_inf hn h hw hw' h1 h2
end LimitHeightInequalities

end AbcFoundations.Heights
