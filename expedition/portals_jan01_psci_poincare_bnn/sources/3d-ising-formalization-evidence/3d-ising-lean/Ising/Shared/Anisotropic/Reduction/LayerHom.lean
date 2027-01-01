import Ising.Shared.Anisotropic.DifferentialEquations.Layers
import Ising.Shared.Anisotropic.Reduction.Reduce

/-!
# Spreading out: a two-variable series as a series in `u` with coefficients in `A⟦q⟧`

`spread_layerHom G = Σ_n (uLayer n G) uⁿ` is an injective ring homomorphism
`A⟦q, u⟧ → A⟦q⟧⟦u⟧`. It sends `q` to the constant `q`, `u` to the variable, and intertwines
`δ = u ∂_u` with the Euler derivative `θ` of the outer variable. Used for statement C27, where
the equal-transverse germ is specialised in `q`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {A : Type*} [CommRing A]

/-- The layers of `1`. -/
theorem spread_uLayer_one (n : ℕ) :
    uLayer n (1 : MvPowerSeries (Fin 2) A) = if n = 0 then 1 else 0 := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_one]
  have hiff : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) = 0 ↔ a = 0 ∧ n = 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> rfl
  by_cases hn : n = 0
  · subst hn
    simp only [hiff, and_true, ite_true, PowerSeries.coeff_one]
  · simp [hiff, hn]

/-- The layers of the variable `q`. -/
theorem spread_uLayer_X_zero (n : ℕ) :
    uLayer n (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) =
      if n = 0 then PowerSeries.X else 0 := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_X]
  have hiff : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) = Finsupp.single 0 1 ↔
      a = 1 ∧ n = 0 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp
  by_cases hn : n = 0
  · subst hn
    simp only [hiff, and_true, ite_true, PowerSeries.coeff_X]
  · simp [hiff, hn]

/-- The layers of the variable `u`. -/
theorem spread_uLayer_X_one (n : ℕ) :
    uLayer n (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) = if n = 1 then 1 else 0 := by
  classical
  ext a
  rw [coeff_uLayer, MvPowerSeries.coeff_X]
  have hiff : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) = Finsupp.single 1 1 ↔
      a = 0 ∧ n = 1 := by
    constructor
    · intro h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩
      ext i
      fin_cases i <;> simp
  by_cases hn : n = 1
  · subst hn
    simp only [hiff, and_true, ite_true, PowerSeries.coeff_one]
  · simp [hiff, hn]

/-- `G ↦ Σ_n (uLayer n G) uⁿ`: a two-variable series as a power series in `u` whose coefficients
are power series in `q`. -/
def spread_layerHom : MvPowerSeries (Fin 2) A →+* PowerSeries (PowerSeries A) where
  toFun G := PowerSeries.mk fun n ↦ uLayer n G
  map_one' := by
    ext n : 1
    rw [PowerSeries.coeff_mk, spread_uLayer_one, PowerSeries.coeff_one]
  map_mul' G H := by
    ext n : 1
    rw [PowerSeries.coeff_mk, uLayer_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
  map_zero' := by
    ext n : 1
    simp
  map_add' G H := by
    ext n : 1
    simp

/-- The coefficients of `spread_layerHom G` are the layers of `G`. -/
theorem spread_coeff_layerHom (n : ℕ) (G : MvPowerSeries (Fin 2) A) :
    PowerSeries.coeff n (spread_layerHom G) = uLayer n G :=
  PowerSeries.coeff_mk n fun n ↦ uLayer n G

/-- `spread_layerHom` is injective. -/
theorem spread_layerHom_injective :
    Function.Injective (spread_layerHom : MvPowerSeries (Fin 2) A → _) := by
  intro G H h
  refine uLayer_ext fun n ↦ ?_
  rw [← spread_coeff_layerHom, ← spread_coeff_layerHom, h]

/-- `spread_layerHom` sends `q` to the constant series `q`. -/
theorem spread_layerHom_X_zero :
    spread_layerHom (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) =
      PowerSeries.C (PowerSeries.X : A⟦X⟧) := by
  ext n : 1
  rw [spread_coeff_layerHom, spread_uLayer_X_zero, PowerSeries.coeff_C]

/-- `spread_layerHom` sends `u` to the variable. -/
theorem spread_layerHom_X_one :
    spread_layerHom (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) A) = PowerSeries.X := by
  ext n : 1
  rw [spread_coeff_layerHom, spread_uLayer_X_one, PowerSeries.coeff_X]

/-- `spread_layerHom` turns the jets `δ^k G` into the Euler jets of the outer variable. -/
theorem spread_layerHom_mixedJet (k : ℕ) (G : MvPowerSeries (Fin 2) A) :
    spread_layerHom (spread_mixedJet G k 0) = spread_iterTheta k (spread_layerHom G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spread_mixedJet_succ_left, spread_iterTheta_succ, ← ih]
    ext n : 1
    rw [spread_coeff_layerHom, uLayer_X_mul_pderiv_one, spread_coeff_X_mul_derivative,
      spread_coeff_layerHom]

/-- The image of the equal-transverse germ is `Σ_n T_n uⁿ`. -/
theorem spread_layerHom_equalTransverse :
    spread_layerHom equalTransverse = PowerSeries.mk transverseCoeff :=
  rfl

end

end Ising3D
