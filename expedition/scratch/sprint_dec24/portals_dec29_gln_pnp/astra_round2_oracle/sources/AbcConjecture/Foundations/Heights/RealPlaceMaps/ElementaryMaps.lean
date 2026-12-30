module

public import AbcConjecture.Foundations.Heights.LimitSpace.FormInvariance

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.RealPlace
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : Regime} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → IntVariableSeq} {z : ρ → ℕ → ℝ}

theorem config_add_fun (h : R.Config V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.HasSize (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.Config (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (Regime.config_update_add_small h α f hf ⟨1, Regime.IsNegligible₂.mono' hs.below (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, Regime.tendsto_J.eventually_gt_atTop 0] with i hi hJ
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJ, ← Real.exp_log hJ, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem config_add (h : R.Config V z) {α γ : ρ} (hne : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.Config (update V α (V α + V γ)) z :=
  config_add_fun h α (fun _ x => x γ) (fun _ _ _ e => e γ hne.symm) (h.hasSize γ) hle

theorem K_add_var (W : LimData R) (h : LimData.Fam R V) {α γ : ρ} (hne : α ≠ γ)
    (hs : ∃ s, R.HasSize (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, lev (fun j => b (α, j)) l ≤ lev (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.K_shear V α γ 1 1 b hne h.1 h.2 (Regime.exp_const 1) (Regime.exp_const 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure Sizes (R : Regime) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  αp : α ≠ p
  αq : α ≠ q
  αγ : α ≠ γ
  pq : p ≠ q
  qγ : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem log_J_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (Regime.tendsto_J.eventually_ge_atTop 1).mono fun _ hJ => Real.log_nonneg hJ

theorem isSize_of_between {x y w : ℕ → ℝ} (hy : R.IsSize y) (hw : R.IsSize w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.IsSize x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem Sizes.isSize (s : Sizes R u z α p q γ) (h : R.Config V z) : R.IsSize fun i => z p i + Real.log (u i) := by
  refine isSize_of_between (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, log_J_nonneg] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem Sizes.far (s : Sizes R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, log_J_nonneg] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem Sizes.hasSize (s : Sizes R u z α p q γ) (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (h : R.Config V z) :
    R.HasSize (cst u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.pq, absurd e.symm s.pq, rfl]⟩
  have pairs : R.Pairs (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → IntVariableSeq) (z p) (z q) Empty.elim u :=
    { conf := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      xy := s.pair.mono fun _ h => h.1
      yu := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      sizeY := h.2.1 q
      size := s.isSize h }
  exact pairs.size_inf ()

theorem Sizes.config_form (s : Sizes R u z α p q γ) (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (h : R.Config V z) :
    R.Config (update V α (V α + (cst u • V p + V q))) z :=
  config_add_fun h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.αp.symm, e q s.αq.symm])
    (s.hasSize hu h) s.top

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem move_form (hn : 0 < R.n) (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (s : Sizes R u z α p q γ) (h : R.Config V z)
    (hpq : Interlace (fun j => w (p, j)) fun j => w (q, j)) (hαp : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (cst u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.config_form hu h
  have turn := W.nu_form_eq hn hu (hu.2.2 u rfl) h s.pq s.pair (s.isSize h) w hpq
  have back := W.nu_form_eq hn hu (hu.2.2 u rfl) h' s.pq s.pair (s.isSize h) w hpq
  have fam : LimData.Fam R (update V p (cst u • V p + V q)) := by
    have := (LimData.Fam.of_config h).shear s.pq (β := cst u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.hasSize hu h⟩
    simpa only [one_smul] using this
  have flat := K_add_var W.toLimData fam s.αp (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.αp] using h'.hasSize α⟩ fun l => by simp only [hαp, le_refl]
  simp only [LimitPlaceIndex.form, update_of_ne s.αp.symm, update_of_ne s.αq.symm] at turn back
  rw [update_self, update_of_ne s.αp, update_comm s.αp.symm] at flat
  rw [← back, flat, turn]

theorem move_comm (hn : 0 < R.n) (hu : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) (s : Sizes R u z α p q γ) (h : R.Config V z)
    (hpq : Interlace (fun j => w (p, j)) fun j => w (q, j)) (hαp : ∀ j, w (α, j) = w (p, j))
    (hqγ : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → IntVariableSeq}, R.Config V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    K_add_var W.toLimData (.of_config h') s.qγ
      ⟨_, by simpa only [update_self] using (config_add h' s.qγ s.low).hasSize q⟩ fun l => by simp only [hqγ, le_refl]
  have h' := config_add h s.αγ s.far
  rw [← move_form W hn hu s h' hpq hαp, ← low (s.config_form hu h'), ← low h,
    ← move_form W hn hu s (config_add h s.qγ s.low) hpq hαp]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.αp.symm, update_of_ne s.αq.symm, update_of_ne s.αγ.symm,
    update_of_ne s.αq, update_of_ne s.pq, update_comm s.αq]
  congr 1
  abel

end AbcFoundations.Heights.RealPlace
