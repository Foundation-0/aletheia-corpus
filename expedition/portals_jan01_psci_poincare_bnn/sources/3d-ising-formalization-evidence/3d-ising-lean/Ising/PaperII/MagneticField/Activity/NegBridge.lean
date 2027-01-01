import Ising.PaperII.MagneticField.Activity.GeomMain
import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Moments.Tori.Main

/-!
# Stage ExAO, second run: the density `ρ` against the moment polynomials `q_n`; the cube droplet

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* tex 801-805: "`ρ_L(y, ζ) = (ζ/N) ∂_ζ log Q_L^mag(y, ζ)` is the down-spin density, and its
  stabilized coefficients are the negatives of the integer inverse power sums". The first run
  of the stage defined `exAO_rho : MvPowerSeries (Fin 2) ℤ` (variables `0 = y`, `1 = ζ`) from
  the library's formal reduced pressure. Here:
  * `exAO_coeff_rho_q`: `[y^r ζ^n] ρ = -[y^r] q_n`, i.e. `[ζ^n] ρ = -q_n(y)` with
    `q_n = exAE_q n` (the bridge left open by the first run);
  * `exAO_rhoY : (ℤ[y])⟦ζ⟧`, the same density regarded as a power series in `ζ` whose
    coefficients are integer polynomials in `y` (`exAO_rhoY_coeff_coeff`), with
    `[ζ^n] ρ = -q_n` as an identity of polynomials (`exAO_rhoY_coeff`);
  * `exAO_rho_torus`: the coefficients of `exAO_rho` are the stabilised coefficients of the
    torus density `exAH_rhoL L` of stage ExAH (the paper's own definition of `ρ`), for every
    torus side `L ≥ 2n`.
* tex 870 (inventory J80): "A cube of side `ℓ` has boundary size `6ℓ²` and volume `ℓ³`":
  `exAO_cube_droplet`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### `[ζ^n] ρ = -q_n` -/

/-- **`[ζ^n] ρ = -q_n(y)`, coefficientwise** (paper tex 805; the bridge between the density
`exAO_rho` of the first run and the moment polynomials `exAE_q` of stage ExAE): for all
`r, n`, `[y^r ζ^n] ρ = -[y^r] q_n`. -/
theorem exAO_coeff_rho_q (r n : ℕ) :
    MvPowerSeries.coeff (lowT_mono r n) exAO_rho = -(exAE_q n).coeff r := by
  have h : ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) =
      ((-(exAE_q n).coeff r : ℤ) : ℚ) := by
    have hq := exAE_cl_q_coeff n r
    rw [coeff_map, eq_intCast] at hq
    rw [exAO_coeff_rho_mono, Int.cast_neg, hq]
    ring
  exact_mod_cast h

/-- The density `ρ(y, ζ)` as a power series in `ζ` with coefficients in `ℤ[y]`: the
coefficient of `ζ^n` is the polynomial `Σ_{r ≤ 3n} [y^r ζ^n] ρ · y^r` (the coefficients of
`exAO_rho` with `r > 3n` vanish, `exAO_coeff_rho_eq_zero`). -/
noncomputable def exAO_rhoY : PowerSeries ℤ[X] :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.range (3 * n + 1),
    monomial r (MvPowerSeries.coeff (lowT_mono r n) exAO_rho)

/-- The coefficients of `exAO_rhoY` are those of `exAO_rho`: `[y^r] [ζ^n] ρ = [y^r ζ^n] ρ` for
all `r, n`. -/
theorem exAO_rhoY_coeff_coeff (r n : ℕ) :
    (PowerSeries.coeff n exAO_rhoY).coeff r =
      MvPowerSeries.coeff (lowT_mono r n) exAO_rho := by
  rw [exAO_rhoY, PowerSeries.coeff_mk, finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.range (3 * n + 1)) r]
  by_cases hr : r ∈ Finset.range (3 * n + 1)
  · simp only [hr, ↓reduceIte]
  · simp only [hr, ↓reduceIte]
    rw [Finset.mem_range] at hr
    exact (exAO_coeff_rho_eq_zero r n (Or.inr (Or.inr (by omega)))).symm

/-- **`[ζ^n] ρ = -q_n`** as an identity in `ℤ[y]` (paper tex 805: the stabilized coefficients
of the density "are the negatives of the integer inverse power sums"). -/
theorem exAO_rhoY_coeff (n : ℕ) : PowerSeries.coeff n exAO_rhoY = -exAE_q n := by
  ext r
  rw [exAO_rhoY_coeff_coeff, exAO_coeff_rho_q, coeff_neg]

/-- `q_0 = 0` (the convention of `exAE_q` at the unused index `0`). -/
theorem exAO_q_zero : exAE_q 0 = 0 := by
  have h := exAO_rhoY_coeff 0
  have h0 : PowerSeries.coeff 0 exAO_rhoY = 0 := by
    ext r
    rw [exAO_rhoY_coeff_coeff, exAO_coeff_rho_eq_zero r 0 (Or.inl rfl), coeff_zero]
  rw [h0] at h
  exact neg_eq_zero.1 h.symm

/-- **The density of the library is the stabilised torus density of the paper** (tex 801-805
and stage ExAH): for `n ≥ 1` and every torus side `L ≥ 2n`, the coefficient of `ζ^n` of
`ρ_L = (ζ/N) ∂_ζ log Q_L^mag` (`exAH_rhoL L`, coefficients in `ℚ[y]`) is the image of the
coefficient of `ζ^n` of `exAO_rhoY`; coefficientwise, `[y^r] [ζ^n] ρ_L = [y^r ζ^n] ρ`. -/
theorem exAO_rho_torus (n L : ℕ) [NeZero L] (hn : 1 ≤ n) (hL : 2 * n ≤ L) :
    PowerSeries.coeff n (exAH_rhoL L) =
        (PowerSeries.coeff n exAO_rhoY).map (Int.castRingHom ℚ) ∧
      ∀ r : ℕ, (PowerSeries.coeff n (exAH_rhoL L)).coeff r =
        ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) := by
  have h1 : PowerSeries.coeff n (exAH_rhoL L) =
      (PowerSeries.coeff n exAO_rhoY).map (Int.castRingHom ℚ) := by
    rw [(exAH_rho_stab n L hn hL).1, exAO_rhoY_coeff, Polynomial.map_neg]
  refine ⟨h1, fun r ↦ ?_⟩
  rw [h1, coeff_map, exAO_rhoY_coeff_coeff, eq_intCast]

/-! ### The cube droplet -/

/-- **Inventory J80** (paper tex 870): "A cube of side `ℓ` has boundary size `6ℓ²` and volume
`ℓ³`." The cube is `lowT_cube ℓ = [0, ℓ)³`, the boundary size is the cut size `exAO_cut` (the
number of nearest-neighbour bonds between the cube and its complement). -/
theorem exAO_cube_droplet (l : ℕ) :
    exAO_cut (lowT_cube l) = 6 * l ^ 2 ∧ (lowT_cube l).card = l ^ 3 :=
  ⟨exAO_cut_cube l, isoFld_cube_card l⟩

end Ising3D
