module

public import AbcConjecture.Foundations.Heights.LimitSpace.LowerBound
import AbcConjecture.Foundations.Heights.PlaceContraction.PlaceData

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

open LimData

private theorem sizes_fin {R : Regime} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.IsSize w) (hw' : R.IsSize w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.IsSize (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.IsSize (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJ := (Regime.tendsto_J (R := R)).eventually_ge_atTop 1
  have logs : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hJ.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨PlaceContraction.isSize_between hw hw' ?_, PlaceContraction.isSize_between hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logs, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logs, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJ, logs, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJ, hu, logs, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)
theorem nu_form_eq (hn : 0 < R.n) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → IntVariableSeq} {z} (hZ : R.Config Z z) {α γ : σ} (hne : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.IsSize fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := PlaceContraction.pairs_of_config hZ hne h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact PlaceContraction.contract_fin W hn h hZ hne hP hw
  | inf u => exact PlaceContraction.contract_inf W hn h hZ hne hP hw

private theorem chain_fin (hn : 0 < R.n) {u : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hd : 0 < (LimitPlaceIndex.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → IntVariableSeq} {v} (hV : R.Config V v) {α γ ξ : σ} (αγ : α ≠ γ) (αξ : α ≠ ξ)
    (ξγ : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) (same : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + cst u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, sizeXu, farX, farY⟩ := sizes_fin (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have sizeXu' : R.IsSize fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : Interlace (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [same] using hw
  have levels : ∀ l, lev (fun j => w (α, j)) l ≤ lev (fun j => w (ξ, j)) l := fun l => by simp only [same, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSeq) i ≠ 0 := by simp
  have conf₁ := PlaceContraction.config_shear hV αξ (χ := -1) (by simpa [hξ] using farX)
  have conf₂ := PlaceContraction.config_shear hV αγ (χ := cst u) (by simpa using farY)
  set V₁ := Function.update V α (V α + (-1 : IntegerSeq) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + cst u • V γ) with hV₂
  have size₁ : R.HasSize ((1 : IntegerSeq) • V α + (-1 : IntegerSeq) • V ξ) (v α) := by simpa [hV₁] using conf₁.hasSize α
  have size₂ : R.HasSize (V α + cst u • V γ) (v α) := by simpa [hV₂] using conf₂.hasSize α
  have fam := (Fam.of_config conf₁).shear ξγ (β := 1) (χ := cst u) (Regime.exp_const 1) one
    ⟨_, by simpa using (PlaceContraction.pairs_of_config (u := u) conf₁ ξγ h.1 hd hx sizeXu').size_fin ()⟩
  rw [one_smul] at fam
  set V₃ := Function.update V₁ ξ (V₁ ξ + cst u • V₁ γ) with hV₃
  have sum : (1 : IntegerSeq) • V₃ α + (1 : IntegerSeq) • V₃ ξ = V α + cst u • V γ := by
    simp [hV₃, hV₁, αξ, αξ.symm, αγ.symm]
  have last : Function.update V₃ α (V α + cst u • V γ) = Function.update V₂ ξ (V₂ ξ + cst u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, αξ.symm, αγ.symm, Function.update_comm αξ]
  have shear₁ := W.K_shear V α ξ 1 (-1) w αξ (Fam.of_config hV).1 hV.indepRes' (Regime.exp_const 1)
    (Regime.exp_const (-1)) one ⟨_, size₁⟩ levels
  have shear₂ := W.K_shear V₃ α ξ 1 1 w αξ fam.1 fam.2 (Regime.exp_const 1) (Regime.exp_const 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at shear₁
  rw [sum, last] at shear₂
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + cst u • V₂ γ)) w) :=
        (W.nu_form_eq hn h hd conf₂ ξγ hx sizeXu' w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [shear₂]
    _ = W.ν _ (W.K V₁ w) := W.nu_form_eq hn h hd conf₁ ξγ hx sizeXu' w hw'
    _ = W.ν _ (W.K V w) := by rw [shear₁]

theorem step_of_sizes_fin (hn : 0 < R.n) {u : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hd : 0 < (LimitPlaceIndex.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.IsSize w) (hw' : R.IsSize w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimData.Step (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hne hZ hα hγ _ hy
  subst hα hγ
  obtain ⟨sizeX, -, -, farY⟩ := sizes_fin (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toLimData.cancel_K h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := Regime.fresh_config hZ.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => sizeX
  have conf := hX (fun δ _ x => x δ) z hZ
  have conf' := PlaceContraction.config_shear conf (α := .inl α) (γ := .inl γ) (by simpa) (χ := cst u) (by simpa using farY)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + cst u • V (.inl γ)) with hV'
  have fam := Fam.of_config conf
  have fam' := Fam.of_config conf'
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have offA : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + cst u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, fam', fam, W.height_K_eq' hn h hd _ _ conf' fun _ => trivial,
    W.height_K_eq' hn h hd _ _ conf fun _ => trivial, ?_, W.K_sub V _ A fam.1 fam.2 offA, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.K_sub V' _ A fam'.1 fam'.2 offA, restrict]
    rfl
  · rw [W.toLimData.K_single fam' (.inr l) fun j => y (α, j), W.toLimData.K_single fam (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toLimData.K_single fam' (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [BoxCone.nrm_sq, W.toLimData.inner_cone_cone (Fam.of_config (conf'.hasSize (.inr l))), Fintype.sum_unique]
  · refine (W.toLimData.inner_cone_cone fam' _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (chain_fin W hn h hd conf (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end LimitHeightInequalities

end AbcFoundations.Heights
