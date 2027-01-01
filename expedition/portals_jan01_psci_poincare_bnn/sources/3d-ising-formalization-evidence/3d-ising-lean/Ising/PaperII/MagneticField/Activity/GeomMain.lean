import Ising.PaperII.MagneticField.Activity.GeomNotAuto

/-!
# Stage ExAO, geometry and support: entry points

Entry points for the geometry and support part of stage ExAO of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 4116-4128), one
per inventory entry; everything is fully proved from the library.

* `exAO_geom_J130` (tex 4116-4120, field:droplet): the droplet inequality
  `b(S) ≥ 2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}`, the projection inequality `s² ≤ P_1 P_2 P_3`, two
  cut edges in each occupied coordinate fibre, and the equality case (translates of cubes).
* `exAO_geom_J131a` (tex 4122-4125, field:exposed, first clause): the support law
  `c_{m,n} = 0` if `m < 6 n^{2/3}`.
* `exAO_geom_J131b` (tex 4124-4126, field:exposed, second clause, PARITY ONLY by the
  orchestrator's decision on the data gate D3): `c_{6ℓ², ℓ³} ≡ ℓ (mod 2)`.
* `exAO_geom_J132` (tex 4128): the nonzero parity support of the density array has finite
  fibres and unbounded ratio, so the array is not jointly 2-automatic modulo two, nor modulo
  `2^p` for any `p ≥ 1`.

Definitions (files `ExAOGeomDefs.lean`, `ExAOGeomDensity.lean`): `exAO_cut`, `exAO_cutSet`,
`exAO_proj`, `exAO_P` (cut size and projections of a finite set of sites), `exAO_rho` (the
density `ρ(y, ζ)` with integer coefficients, variable `0 = y`, variable `1 = ζ`) and `exAO_c`
(`c_{m,n} = [w^m ζ^n] ρ(w², ζ)`). Bridges to the library: `exAO_cut_eq`, `exAO_cut_eq_sum`,
`exAO_P_zero`, `exAO_P_one`, `exAO_P_two`, `exAO_coeff_rho_mono`, `exAO_coeff_rho_eulerMu`,
`exAO_coeff_rho_fieldCoeff`, `exAO_c_two_mul_cast`, `exAO_c_odd`.

The plan's locked names are `exAO_droplet` (`ExAOGeomDroplet.lean`), `exAO_exposed`
(`ExAOGeomParity.lean`) and `exAO_density_not_auto` (`ExAOGeomNotAuto.lean`). The rest of the
stage (J80, J81, J129, J133, J134, J135) belongs to a later run, whose leaf is `ExAOMain.lean`.
-/

set_option autoImplicit false

namespace Ising3D

/-- Inventory J130 (paper tex 4116-4120, (field:droplet)): "A finite nonempty spin set
`S ⊂ ℤ³` of size `s` has at least two cut edges in each occupied coordinate fiber. If its three
pairwise coordinate projections have sizes `P_1, P_2, P_3`, then its cut size `b(S)` satisfies
`b(S) ≥ 2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}`. Here `s² ≤ P_1 P_2 P_3` is the discrete projection
inequality. [...] equality in (field:droplet) holds exactly for cubes of integer side length,
up to translation."

Here `b(S) = exAO_cut S` is the number of nearest-neighbour bonds with exactly one end in `S`,
`P_{i+1} = exAO_P i S` is the size of the projection along the direction `i`, and a cube of
side `ℓ ≥ 1` up to translation is `(lowT_cube ℓ).image (· + a)`, `lowT_cube ℓ = [0, ℓ)³`.
The clauses: (1) two cut edges of direction `i` on the coordinate line through any `v ∈ S`;
(2) `b(S) ≥ 2 (P_1 + P_2 + P_3)`; (3), (4) `2 (P_1 + P_2 + P_3) ≥ 6 s^{2/3}` in integer and in
real form; (5) `s² ≤ P_1 P_2 P_3`; (6), (7) the equality case, in integer form
`b(S)³ = 216 s²` and in real form `b(S) = 6 s^{2/3}`. -/
theorem exAO_geom_J130 (S : Finset Site) (hS : S.Nonempty) :
    (∀ (i : Fin 3) (v : Site), v ∈ S → 2 ≤ {b ∈ exAO_cutSet S |
      b.2 = i ∧ Function.update b.1 i 0 = Function.update v i 0}.ncard) ∧
    2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S) ≤ exAO_cut S ∧
    216 * S.card ^ 2 ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) ^ 3 ∧
    6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S : ℕ) : ℝ) ∧
    S.card ^ 2 ≤ exAO_P 0 S * exAO_P 1 S * exAO_P 2 S ∧
    (exAO_cut S ^ 3 = 216 * S.card ^ 2 ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) ∧
    ((exAO_cut S : ℝ) = 6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := exAO_droplet S hS
  obtain ⟨-, r2, r3⟩ := exAO_droplet_real S hS
  exact ⟨fun i v hv ↦ exAO_fibre_two_cut S i v hv, h1, h2, r2, h3, h5, r3⟩

/-- Inventory J131a (paper tex 4122-4125, (field:exposed), first clause): "`c_{m,n} = 0` if
`m < 6 n^{2/3}`", for the coefficients `c_{m,n} = [w^m ζ^n] ρ(w², ζ)` of the low-temperature
density; in the paper's real form and in the integer form `m³ < 216 n²`. -/
theorem exAO_geom_J131a (m n : ℕ) :
    ((m : ℝ) < 6 * (n : ℝ) ^ ((2 : ℝ) / 3) → exAO_c m n = 0) ∧
      (m ^ 3 < 216 * n ^ 2 → exAO_c m n = 0) :=
  ⟨exAO_support_real m n, exAO_support m n⟩

/-- Inventory J131b (paper tex 4124-4126, (field:exposed), second clause), PARITY CLAUSE ONLY
(orchestrator's decision on the data gate D3; the paper states an exact value, which is not
stated here): for every `ℓ ≥ 1` the density coefficient `c_{6ℓ², ℓ³}` is congruent to `ℓ`
modulo `2`. -/
theorem exAO_geom_J131b (l : ℕ) (hl : 1 ≤ l) :
    ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) = (l : ZMod 2) :=
  exAO_exposed_parity l hl

/-- Inventory J132 (paper tex 4128): "By (field:exposed), the nonzero parity support has
finite fibers, but for odd `ℓ` contains `(6ℓ², ℓ³)`, with unbounded ratio. Thus the density
array in `(w, ζ)` is not jointly 2-automatic modulo two, and reduction modulo two excludes it
at every higher binary precision." The array is `(m, n) ↦ c_{m,n}` (index `0` is the power of
`w`, index `1` the power of `ζ`), and joint 2-automaticity is the finiteness of the binary
kernel (`cubAL_IsAuto`). The generic pumping lemma of the same paragraph is
`exAD_main_J132`. -/
theorem exAO_geom_J132 :
    (∀ m : ℕ, {n : ℕ | ((exAO_c m n : ℤ) : ZMod 2) ≠ 0}.Finite) ∧
    (∀ l : ℕ, Odd l → ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) ≠ 0) ∧
    (∀ C : ℕ, ∃ m n : ℕ, ((exAO_c m n : ℤ) : ZMod 2) ≠ 0 ∧ C * (m + 1) < n) ∧
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2)) ∧
    ∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod (2 ^ p))) := by
  refine ⟨exAO_parity_fibre_finite, fun l hl ↦ ?_, fun C ↦ ?_, exAO_density_not_auto_two,
    exAO_density_not_auto⟩
  · rw [exAO_exposed_odd l hl]
    exact one_ne_zero
  · obtain ⟨z, hz, hlt⟩ := exAO_parity_unbounded C
    exact ⟨z 0, z 1, hz, hlt⟩

end Ising3D
