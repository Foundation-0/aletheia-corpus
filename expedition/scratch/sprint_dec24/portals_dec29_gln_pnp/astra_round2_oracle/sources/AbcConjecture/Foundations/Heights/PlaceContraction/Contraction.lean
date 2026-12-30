module

public import AbcConjecture.Foundations.Heights.LimitSpace.LowerBound
public import AbcConjecture.Foundations.Heights.PlaceContraction.Variables

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.PlaceContraction

open LimData

variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → IntVariableSeq} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem nrm_K_eq (hZ : Fam R Z) (hF : Fam R F) (w : σ × Fin R.n → ℝ≥0) : nrm (W.K F w) = nrm (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BoxCone.nrm_sq, BoxCone.nrm_sq, W.toLimData.inner_cone_cone hZ, W.toLimData.inner_cone_cone hF]

omit [DecidableEq σ] in
theorem height_near (hn : 0 < R.n) (hF : ∀ δ, R.HasSize (F δ) (f δ)) (hi : R.IndepRes F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.sz (f δ)) (hu : R.JointlyUniformResidues F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * mass R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toLimData.z2 * dist x (W.K F w) ≤ W.D x := by
  have fam : Fam R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.limitSpace_lemma1 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have lip := BoxCone.lipschitz_cone_inner_sub_le_norm_mul_dist (W.toLimData.ζ 1 (F δ)) (W.K F w) x
  rw [W.toLimData.nrm_ζ (hF δ), NNReal.coe_one, one_mul, BoxCone.ip_comm, W.toLimData.inner_cone_zeta_eq_mass fam,
    BoxCone.ip_comm, dist_comm] at lip
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1

theorem contract {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) (hZ : R.Config Z z) (hne : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ zL, R.HasSize (𝔭.form (Z α) (Z γ)) zL)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w = s) (hn : nrm s = nrm (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (mass R.n W.κ (fun j => w (α, j)) - mass R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toLimData.nu_eq_of_le_busemann h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := nrm (W.K Z w) with hN
  have hN0 : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, near, gain⟩ := W.stepF Z z α γ w 𝔭 hne hZ hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have hη' : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at near
  have lip := W.toLimData.lipschitz_busemann_sub_le_dist_mul h x s (W.ν 𝔭 (W.K Z w))
  rw [W.ν_nrm 𝔭 _ h, ← hN] at lip
  have lip' := mul_le_mul_of_nonneg_left (lip.trans (mul_le_mul_of_nonneg_right near hN0)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left near hC]

theorem contract_of_datum (hn : 0 < R.n) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) (hZ : R.Config Z z)
    (hne : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (hsz : R.sz (z α) = R.sz (z γ)) (hdt : 𝔭.depth R ≤ R.sz (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) {zL : ℕ → ℝ} (hL : R.HasSize (𝔭.form (Z α) (Z γ)) zL)
    (hzL : R.sz zL = R.sz (z γ) + 𝔭.depth R) {Y : IntVariableSeq} {y : ℕ → ℝ} (hY : R.HasSize Y y) (hy : R.sz y = R.sz (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.form (Z α) (Z γ))) (hi : R.IndepRes F)
    (hu : R.JointlyUniformResidues F (Function.update (Function.update (fun δ => R.sz (z δ)) γ (R.sz (z γ) - 𝔭.depth R)) α
      (R.sz (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.sz (z δ)) γ (R.sz (z γ) - 𝔭.depth R)) α
    (R.sz (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α zL
  have data : ∀ δ, R.HasSize (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.sz (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hzL.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hne.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hZ.hasSize δ, (hZ.2.1 δ).sz_nonneg.1, le_rfl⟩
  have fam : Fam R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toLimData.z2 :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine contract W h hd hZ hne hz hw ⟨_, hL⟩ hK (nrm_K_eq W (Fam.of_config hZ) fam w) hC fun x => ?_
  have low := height_near W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, sum_update_mul hne (fun δ => R.sz (z δ)) _ _ hsz, ← W.height_K_eq hn hZ, ← ht] at low

end AbcFoundations.Heights.PlaceContraction
