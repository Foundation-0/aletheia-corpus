module

public import AbcConjecture.Foundations.Heights.GoodPrimes.FiberContact

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
namespace GoodPrimes
variable {R : Regime} {S : Setup R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def Gap (R : Regime) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem Gap.room {w w' : ℕ → ℝ} (h : Gap R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, Regime.tendsto_J.eventually_ge_atTop 1] with i hi hu hJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem Gap.add_log_le {w w' : ℕ → ℝ} (h : Gap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJ := Regime.tendsto_J (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJ.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.room one, hJ] with i hi hJ
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem Gap.hasSize (h : Gap R (z α) (z γ)) (hZ : R.Config Z z) (hne : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) : R.HasSize (Z α + cst P • Z γ) (z α) := by
  refine hZ.hasSize_add hne (h.room ?_)
  filter_upwards [hP, Regime.tendsto_J.eventually_ge_atTop 1] with i hi hJ
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prime_and_bounds_of_mem_window hi hJ).2.2.2

def err (S : Setup R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.clip a z₀) + √(2 * m / k)

theorem tendsto_err (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => err S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendsto_clip_atTop z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [err, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem generic_busemann_bound (hn : 0 < R.n) (hZ : R.Config Z z) (hne : α ≠ γ) (gap : Gap R (z α) (z γ))
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.Generic fun P =>
    nrm (S.K Z w) ^ 2 - 6 * err S (S.K Z w) (mass R.n S.κ (fun j => w (α, j)) - mass R.n S.κ fun j => w (γ, j)) k a *
      nrm (S.K Z w) ≤
    S.data.auxiliaryFunction₃ (.fin P) (S.K (Function.update Z α (Z α + cst P • Z γ)) w) (S.data.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.exists_fibData hZ hne gap.add_log_le w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, near₀⟩ := S.fiber_bounds hn F hZ hne pos inj hw 0 1 (Regime.exp_const 0)
    (Regime.exp_const 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZ.hasSize α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at near₀
  refine ((generic_contact F hk neg hy₀ (e₀.mono fun _ => And.left)).and Regime.generic_eventually_mem_window).mono
    fun P ⟨contact, win⟩ => ?_
  have hP := Regime.admissible_of_eventually_mem_window win
  have size := gap.hasSize hZ hne win
  obtain ⟨x, y, hy, e, -, -, near⟩ := S.fiber_bounds hn F hZ hne pos inj hw (cst P) 1 hP.2.1 (Regime.exp_const 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at near
  have fam := LimData.Fam.of_config hZ
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.data.busemann_ge_of_near hP (S.data.nrm_K_eq fam (fam.update_add hne ⟨_, size⟩) w) ?_ near₀ near
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.clip_nrm_le a _) ?_
  · rw [BoxCone.nrm_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.data.b_smul _ _ _ _ hP, BoxCone.nrm_smul, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (contact x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem generic_stepAt (hn : 0 < R.n) (hZ : R.Config Z z) (hne : α ≠ γ) (gap : Gap R (z α) (z γ)) :
    R.Generic fun P => S.data.StepAt (.fin P) (cst P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | Interlace (fun j => w (α, j)) fun j => w (γ, j)}
  have items := Regime.Generic.ball count fun w hw => Regime.Generic.all fun j : ℕ =>
    generic_busemann_bound (S := S) hn hZ hne gap (sub hw) (Nat.le_add_left 2 j) j
  refine (items.and Regime.generic_eventually_mem_window).mono fun P ⟨h, win⟩ => ?_
  have hP := Regime.admissible_of_eventually_mem_window win
  have size := gap.hasSize hZ hne win
  have fam := LimData.Fam.of_config hZ
  refine S.data.stepAt_of_dense hP fam hne ⟨_, size⟩ dense fun w hw => ?_
  refine S.data.nu_eq_of_le_busemann hP (S.data.nrm_K_eq fam (fam.update_add hne ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendsto_err (S.K Z w) _).const_mul 6).mul_const (nrm (S.K Z w))).const_sub (nrm (S.K Z w) ^ 2)

end GoodPrimes
end AbcFoundations.Heights
