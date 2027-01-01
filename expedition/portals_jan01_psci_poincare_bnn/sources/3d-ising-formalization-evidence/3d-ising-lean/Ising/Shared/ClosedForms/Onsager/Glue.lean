import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Glue for the Onsager-type routes: substitutions into the pressure series

Series identities shared by the three routes of the Onsager-type argument.

* `onsager_gl_subst_pressure`: substituting `t_d ↦ a_d` (with `a_d(0) = 0`) into the pressure
  series gives `ln 2 - ½ Σ_d ln(1 - a_d²) + f(a_0², a_1², a_2²)`, where `f = htFreeEnergy`.
* `onsager_gl_sq_equalTransverse`: `F(t_0², t_1²) = f(t_0², t_1², t_1²)` for the
  equal-transverse germ `F`.
* `onsager_gl_sq_rayFin`, `onsager_gl_rename_rayFin`: the ray series `G(q) = F(q, c q)` as a
  series in one variable `t_0`, and `G(t_0²) = f(t_0², c² t_0², c² t_0²)`;
  `onsager_gl_exists_transcendental_sq` supplies `c` with `c²` transcendental.
* `onsager_gl_sq_isoFin`, `onsager_gl_rename_isoFin`: the same for the isotropic series
  `p(q) = f(q, q, q)`.
-/

open scoped PowerSeries

namespace Ising3D

open MvPowerSeries

/-- Substituting into a series after extending its coefficients from `ℚ` to `ℂ` is the same as
substituting into the rational series. -/
theorem onsager_gl_subst_map {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    (f : MvPowerSeries σ ℚ) : subst a (map (algebraMap ℚ ℂ) f) = subst a f := by
  rw [map_algebraMap_eq_subst_X, subst_comp_subst_apply HasSubst.X ha]
  congr 1
  funext s
  exact subst_X ha s

/-- Substituting `a` into a renamed series `f(t_{g 0}, t_{g 1}, …)` substitutes `a ∘ g` into
`f`. -/
theorem onsager_gl_subst_rename {σ σ' τ : Type*} (g : σ → σ') [Filter.TendstoCofinite g]
    {a : σ' → MvPowerSeries τ ℂ} (ha : HasSubst a) (f : MvPowerSeries σ ℚ) :
    subst a (rename g f) = subst (a ∘ g) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp g) ha]
  congr 1
  funext s
  exact subst_X ha (g s)

/-- A substitution commutes with the logarithm: `(log(1 + g))(a) = log(1 + g(a))` when
`g(0) = 0`. -/
theorem onsager_gl_subst_logSubst {σ τ : Type*} {a : σ → MvPowerSeries τ ℂ} (ha : HasSubst a)
    {g : MvPowerSeries σ ℂ} (hg : constantCoeff g = 0) :
    subst a ((PowerSeries.log ℂ).subst g) = (PowerSeries.log ℂ).subst (subst a g) := by
  have hg' : HasSubst (fun _ : Unit ↦ g) := hasSubst_of_constantCoeff_zero fun _ ↦ hg
  rw [PowerSeries.subst, PowerSeries.subst, subst_comp_subst_apply hg' ha]

/-- **Substitution into the pressure series.** For `a_d` without constant term,
`ψ(a_0, a_1, a_2) = ln 2 - ½ Σ_d ln(1 - a_d²) + f(a_0², a_1², a_2²)`. -/
theorem onsager_gl_subst_pressure {n : ℕ} {a : Fin 3 → MvPowerSeries (Fin n) ℂ}
    (ha : ∀ d, constantCoeff (a d) = 0) :
    subst a onsager_pressureSeries =
      C (Real.log 2 : ℂ) - (1 / 2 : ℂ) • ∑ d : Fin 3, (PowerSeries.log ℂ).subst (-(a d) ^ 2) +
        subst (fun i ↦ a i ^ 2) htFreeEnergy := by
  have hA : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have hA2 : HasSubst (fun i ↦ a i ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp [ha i]
  have hsq : HasSubst (fun i : Fin 3 ↦ (X i : MvPowerSeries (Fin 3) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hsum : ∀ f : Fin 3 → MvPowerSeries (Fin 3) ℂ,
      subst a (∑ d, f d) = ∑ d, subst a (f d) := fun f ↦ by
    simp only [← substAlgHom_apply hA, map_sum]
  have hlog : ∀ d : Fin 3, subst a ((PowerSeries.log ℂ).subst (-(X d) ^ 2 :
      MvPowerSeries (Fin 3) ℂ)) = (PowerSeries.log ℂ).subst (-(a d) ^ 2) := fun d ↦ by
    rw [onsager_gl_subst_logSubst hA (by simp)]
    congr 1
    simp only [← substAlgHom_apply hA, map_neg, map_pow, substAlgHom_X]
  have hf : subst a (onsager_sq (map (algebraMap ℚ ℂ) htFreeEnergy)) =
      subst (fun i ↦ a i ^ 2) htFreeEnergy := by
    rw [onsager_sq, subst_comp_subst_apply hsq hA, ← onsager_gl_subst_map hA2]
    congr 1
    funext i
    rw [subst_pow hA, subst_X hA]
  rw [onsager_pressureSeries, subst_add hA, subst_sub hA, subst_C, subst_smul hA, hsum, hf]
  simp only [hlog]

/-- The squared equal-transverse germ: `F(t_0², t_1²) = f(t_0², t_1², t_1²)`. -/
theorem onsager_gl_sq_equalTransverse :
    onsager_sq (map (algebraMap ℚ ℂ) equalTransverse) =
      subst (fun i ↦ (X (![0, 1, 1] i) : MvPowerSeries (Fin 2) ℂ) ^ 2) htFreeEnergy := by
  have hsq : HasSubst (fun i : Fin 2 ↦ (X i : MvPowerSeries (Fin 2) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [onsager_sq, onsager_gl_subst_map hsq, equalTransverse, onsager_gl_subst_rename _ hsq]
  rfl

/-! ## The ray `t_1 = t_2 = c t_0` -/

/-- There is a complex number `c` with `c²` transcendental over `ℚ`: take `c` the Liouville
number `Σ_k 2^{-k!}` (a real transcendental number; its square is transcendental too). -/
theorem onsager_gl_exists_transcendental_sq : ∃ c : ℂ, Transcendental ℚ (c ^ 2) := by
  have hL : Transcendental ℤ (algebraMap ℝ ℂ (liouvilleNumber 2)) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr
      (transcendental_liouvilleNumber le_rfl)
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hQ : Transcendental ℚ (algebraMap ℝ ℂ (liouvilleNumber 2)) := fun H ↦
    hL (IsAlgebraic.restrictScalars (R := ℤ) H)
  exact ⟨_, hQ.pow two_pos⟩

/-- The ray series `G(q) = F(q, c₀ q)` of the equal-transverse germ, as a series in the single
variable `t_0` of `Fin 1`. -/
noncomputable def onsager_gl_rayFin (c₀ : ℂ) : MvPowerSeries (Fin 1) ℂ :=
  subst (![X 0, C c₀ * X 0] : Fin 2 → MvPowerSeries (Fin 1) ℂ) equalTransverse

/-- Renaming the single variable of `Fin 1` to that of `ℂ⟦X⟧` turns the `Fin 1` ray series into
`raySeries c₀`. -/
theorem onsager_gl_rename_rayFin (c₀ : ℂ) :
    rename (fun _ : Fin 1 ↦ ()) (onsager_gl_rayFin c₀) = raySeries c₀ := by
  have hb : HasSubst (![X 0, C c₀ * X 0] : Fin 2 → MvPowerSeries (Fin 1) ℂ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [rename_eq_subst, onsager_gl_rayFin, subst_comp_subst_apply hb (HasSubst.X_comp _),
    raySeries]
  congr 1
  funext s
  rw [← rename_eq_subst]
  fin_cases s
  · simp; rfl
  · simp; rfl

/-- The squared ray series: `G(t_0²) = f(t_0², c² t_0², c² t_0²)` for `G(q) = F(q, c² q)`. -/
theorem onsager_gl_sq_rayFin (c : ℂ) :
    onsager_sq (onsager_gl_rayFin (c ^ 2)) =
      subst (fun i ↦ (![1, c, c] i • (X 0 : MvPowerSeries (Fin 1) ℂ)) ^ 2) htFreeEnergy := by
  have hb : HasSubst (![X 0, C (c ^ 2) * X 0] : Fin 2 → MvPowerSeries (Fin 1) ℂ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  have hsq : HasSubst (fun i : Fin 1 ↦ (X i : MvPowerSeries (Fin 1) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hb' : (fun s ↦ subst (fun i : Fin 1 ↦ (X i : MvPowerSeries (Fin 1) ℂ) ^ 2)
      ((![X 0, C (c ^ 2) * X 0] : Fin 2 → MvPowerSeries (Fin 1) ℂ) s)) =
      ![X 0 ^ 2, C (c ^ 2) * X 0 ^ 2] := by
    funext s
    fin_cases s
    · simp [subst_X hsq]
    · simp [subst_mul hsq, subst_X hsq, subst_pow hsq]
  have hb2 : HasSubst (![X 0 ^ 2, C (c ^ 2) * X 0 ^ 2] : Fin 2 → MvPowerSeries (Fin 1) ℂ) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [onsager_sq, onsager_gl_rayFin, subst_comp_subst_apply hb hsq, hb', equalTransverse,
    onsager_gl_subst_rename _ hb2]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [smul_eq_C_mul, mul_pow]
  · simp [smul_eq_C_mul, mul_pow]

/-! ## The isotropic diagonal `t_0 = t_1 = t_2` -/

/-- The isotropic series `p(q) = f(q, q, q)` as a series in the single variable `t_0` of
`Fin 1`, with complex coefficients. -/
noncomputable def onsager_gl_isoFin : MvPowerSeries (Fin 1) ℂ :=
  map (algebraMap ℚ ℂ) (rename (fun _ : Fin 3 ↦ (0 : Fin 1)) htFreeEnergy)

/-- Renaming the single variable of `Fin 1` to that of `ℂ⟦X⟧` turns the `Fin 1` isotropic series
into the complexification of `isotropicSeries`. -/
theorem onsager_gl_rename_isoFin :
    rename (fun _ : Fin 1 ↦ ()) onsager_gl_isoFin =
      PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries := by
  rw [onsager_gl_isoFin, rename_map, rename_rename]
  rfl

/-- The squared isotropic series: `p(t_0²) = f(t_0², t_0², t_0²)`. -/
theorem onsager_gl_sq_isoFin :
    onsager_sq onsager_gl_isoFin =
      subst (fun _ : Fin 3 ↦ (X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) htFreeEnergy := by
  have hsq : HasSubst (fun i : Fin 1 ↦ (X i : MvPowerSeries (Fin 1) ℂ) ^ 2) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp
  rw [onsager_sq, onsager_gl_isoFin, onsager_gl_subst_map hsq, onsager_gl_subst_rename _ hsq]
  rfl

end Ising3D
