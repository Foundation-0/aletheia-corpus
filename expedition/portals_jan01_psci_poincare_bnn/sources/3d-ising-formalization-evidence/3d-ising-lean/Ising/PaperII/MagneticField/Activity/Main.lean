import Ising.PaperII.MagneticField.Activity.GeomMain
import Ising.PaperII.MagneticField.Activity.NegMain
import Ising.PaperII.MagneticField.Activity.Rational

/-!
# Stage ExAO: droplets and the affine-coordinate criterion — entry points of the stage

Entry points of stage ExAO of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 870-878 and
4101-4141), one per inventory entry of the WHOLE stage; everything is fully proved from the
library, there is no open statement. The stage was done in three runs: geometry and support
(`ExAOGeom*.lean`, leaf `ExAOGeomMain`), density-back and the negative half (`ExAONeg*.lean`,
leaf `ExAONegMain`), and this run (`ExAOFull`, `ExAORatDefs`, `ExAORatBound`, `ExAOEval`,
`ExAOPull`, `ExAOMachine`, `ExAORational`), which uses stages ExAN and ExAG.

* `exAO_main_J80` (tex 870): the cube droplet; unscaled activities have no joint finite
  binary kernel, even-scaled affine coordinates have one;
* **`exAO_main_J81`** (tex 872-878, Theorem field:affine-dichotomy): (a) the criterion
  `exAO_affine_dichotomy`, (b) the specialisations `exAO_specialization`;
* `exAO_main_J128` (tex 4103): the scaled array is automatic, the unscaled one is not;
* `exAO_main_J129` (tex 4106-4111): the rational-activity statement
  (`exAO_rational_activity`), with the explicit one-input residue system `exAO_ISys`;
* `exAO_main_J130` (tex 4116-4120): the droplet inequality and its equality case;
* `exAO_main_J131a`, `exAO_main_J131b` (tex 4122-4126): the support law, and the PARITY of
  the exposed coefficients (the exact value is not stated: orchestrator's decision on the
  data gate D3);
* `exAO_main_J132` (tex 4128): the density array is not jointly 2-automatic;
* `exAO_main_J133` (tex 4130-4137): the density-back formula and the negative half;
* `exAO_main_J134` (tex 4139): the positive half for `c` even and `a` odd;
* `exAO_main_J135` (tex 4141): the positive half for even `a`, the specialisations and the
  periodic multiplier;
* `exAO_main_bridge` (tex 801-805): `[ζ^n] ρ = -q_n` and the torus density.

The entries J130-J133 and the bridge are re-exports of the leaves of the first two runs
(`exAO_geom_J*`, `exAO_neg_*`), with identical statements.

Conventions: arrays are functions `(Fin 2 → ℕ) → ZMod (2^p)` (index `0` is the first paper
index), sequences are arrays on `ℕ^1` (`cubAL_ofSeq`), "jointly 2-automatic" is
`cubAL_IsAuto` (finite binary kernel), explicit systems are `cubAL_StateSys` with
`cubAL_Gen` and `cubAL_PadInv`. The row `n = 0`, which the paper does not use, is zero by the
convention `exAE_B 0 = 0`. Nothing is evaluated and no system is instantiated at a concrete
`p`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- Inventory J80 (paper tex 870): "A cube of side `ℓ` has boundary size `6ℓ²` and volume
`ℓ³`. These two different scalings are incompatible with a joint finite binary kernel in the
original unscaled thermal and field activities. In contrast, in an even-scaled affine
temperature coordinate, the arithmetic moment coefficients do [have] such a description."
(1) the cube `[0, ℓ)³` has cut size `6ℓ²` and `ℓ³` sites; (2) the density array
`(m, n) ↦ c_{m,n} mod 2^p` in the activities `(w, ζ)` has no finite binary kernel, `p ≥ 1`;
(3) nor has the unscaled moment array `(n, k) ↦ [y^k] B_n mod 2^p`; (4) for every integer `a`
and every EVEN `c` the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` has one, for every `p`. -/
theorem exAO_main_J80 :
    (∀ l : ℕ, exAO_cut (lowT_cube l) = 6 * l ^ 2 ∧ (lowT_cube l).card = l ^ 3) ∧
    (∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        (((exAE_B (nj 0)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ a c : ℤ, Even c → ∀ p : ℕ,
      cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :=
  ⟨exAO_cube_droplet, exAO_density_not_auto, exAO_B_not_auto,
    fun a c hc p ↦ exAO_affine_auto a c hc p⟩

/-- Inventory J81, **Theorem field:affine-dichotomy** (paper tex 872-878): "For fixed integers
`a, c` and `p ≥ 1`, the array `(n, j) ↦ [X^j] B_n(a + cX) (mod 2^p)` is jointly 2-automatic if
and only if `c` is even. Here `X` is a formal coordinate, and `c = 0` is included. In
particular, every fixed 2-adic specialization `n ↦ B_n(t) mod 2^p` is automatic, given
`t mod 2^p`."
(1) the criterion (a), `exAO_affine_dichotomy`; (2) the same criterion for the rows `n ≥ 1`
only (no statement about the unused index `0`); (3) the specialisations (b),
`exAO_specialization`: for every integer `t` and every `p` the sequence `n ↦ B_n(t) mod 2^p`
is automatic; (4) "given `t mod 2^p`": the sequence depends on the residue of `t` only;
(5) the statement (b) for every 2-adic integer `t ∈ ℤ_2`, with Mathlib's reduction
`PadicInt.toZModPow p : ℤ_2 → ℤ/2^p`. -/
theorem exAO_main_J81 :
    (∀ (a c : ℤ) (p : ℕ), 1 ≤ p →
      (cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
        Even c)) ∧
    (∀ (a c : ℤ) (p : ℕ), 1 ≤ p →
      (cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
        Even c)) ∧
    (∀ (t : ℤ) (p : ℕ),
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ (t s : ℤ) (p : ℕ), ((t : ℤ) : ZMod (2 ^ p)) = ((s : ℤ) : ZMod (2 ^ p)) → ∀ n : ℕ,
      ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) = ((aeval s (exAE_B n) : ℤ) : ZMod (2 ^ p))) ∧
    (∀ (t : PadicInt 2) (p : ℕ),
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ PadicInt.toZModPow p (aeval t (exAE_B n)))) :=
  ⟨exAO_affine_dichotomy, exAO_affine_dichotomy_succ, exAO_specialization,
    fun t s p h n ↦ exAO_specialization_congr t s p h n, exAO_specialization_padic⟩

/-- Inventory J128 (paper tex 4103): "The scaled moment array in theorem field:transform is
automatic, whereas the corresponding unscaled array is not. The distinction has a geometric
origin in the low-temperature droplet expansion. The precise characterization is theorem
field:affine-dichotomy." With `B_n(y) = Σ_j β_{n,j} (1 - y)^j` and
`b*_{n,j} = [X^j] B_n(1 - 4X)`: (1) `b*_{n,j} = 4^j β_{n,j}`; (2) for every `p` the scaled
array `(n, j) ↦ b*_{n,j} mod 2^p` is produced by the explicit finite system `exAN_bstarSys p`
of Theorem field:transform (d), and (3) it is jointly 2-automatic; (4) for every `p ≥ 1` the
unscaled array `(n, j) ↦ β_{n,j} mod 2^p` is not jointly 2-automatic. (The two arrays are the
affine coordinates `(a, c) = (1, -4)` and `(1, -1)` of the criterion.) -/
theorem exAO_main_J128 :
    (∀ n j : ℕ, exAJ_bstar n j = 4 ^ j * exAJ_beta n j) ∧
    (∀ p : ℕ, cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p)
      (fun nj : Fin 2 → ℕ ↦ ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ p : ℕ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((4 ^ nj 1 * exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ p : ℕ, 1 ≤ p → ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((exAJ_beta (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)))) :=
  ⟨exAJ_bstar_eq, fun p ↦ (exAO_scaled_isAuto p).1, exAO_scaled_beta_isAuto,
    exAO_beta_not_auto⟩

/-- Inventory J129 (paper tex 4106-4111, corrected text): "For a rational physical activity
`y = a/b ∈ (0,1)` with `b > 0` odd, this gives a direct one-input residue machine for the
integer `I_n = b^{2n} B_n(a/b)`. Since `0 ≤ M_n ≤ 1`, `0 ≤ I_n ≤ ½ (4b³/(b-a))^n`,
`M_n = 2 (b-a)^n I_n/(4^n b^{3n})`. Exact reconstruction therefore requires precision linear
in `n` for fixed `a, b`. [...] At `K = 0` (`y = 1`) all positive moments vanish."
For integers `0 < a < b` with `b` odd and `I_n = exAO_I a b n`:
(1) `I_n` is the integer `b^{2n} B_n(a/b)`; (2) `0 ≤ I_n ≤ ½ (4b³/(b-a))^n` for `n ≥ 1`;
(3) `a/b = e^{-4K}` for some `K > 0`; (4) `M_n(K) = 2 (b-a)^n I_n/(4^n b^{3n})` whenever
`e^{-4K} = a/b`, `n ≥ 1`; (5) the explicit one-input residue system `exAO_ISys a b p` (state
set `exAO_IState p`, depending on `p` only; at most `exAO_IBound p` states; padding
invariant) produces `n ↦ I_n mod 2^p`, which is therefore 2-automatic; (6) the multiplier
`b^{2n}` is periodic modulo `2^p`; (7) `I_n ≡ b^{2n} B_n(t) (mod 2^p)` with `t` the residue of
`a/b` modulo `2^p` (`b t ≡ a`); (8) a precision linear in `n` reconstructs `I_n` exactly;
(9) at `K = 0` all moments `M_n`, `n ≥ 1`, vanish. (The last sentence of the paragraph, on
the failure for odd `c`, is a comment and is not formalised.) -/
theorem exAO_main_J129 (a b : ℤ) (ha : 0 < a) (hab : a < b) (hb : Odd b) :
    (∀ n : ℕ, ((exAO_I a b n : ℤ) : ℚ) =
      (b : ℚ) ^ (2 * n) * aeval ((a : ℚ) / (b : ℚ)) (exAE_B n)) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAO_I a b n ∧
      (exAO_I a b n : ℝ) ≤ 1 / 2 * (4 * (b : ℝ) ^ 3 / ((b : ℝ) - (a : ℝ))) ^ n) ∧
    (∃ K : ℝ, 0 < K ∧ Real.exp (-4 * K) = (a : ℝ) / (b : ℝ)) ∧
    (∀ K : ℝ, Real.exp (-4 * K) = (a : ℝ) / (b : ℝ) → ∀ n : ℕ, 1 ≤ n →
      exAE_M n K =
        2 * ((b : ℝ) - (a : ℝ)) ^ n * (exAO_I a b n : ℝ) / (4 ^ n * (b : ℝ) ^ (3 * n))) ∧
    (∀ p : ℕ,
      cubAL_Gen (exAO_ISys a b p) (exAO_IInit p)
        (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
      cubAL_PadInv (exAO_ISys a b p) ∧ Nat.card (exAO_IState p) ≤ exAO_IBound p ∧
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
      (cubAL_kernel (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p)))).ncard ≤
        exAO_IBound p) ∧
    (∀ p n : ℕ,
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n + 2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) ∧
    (∀ p : ℕ, ((b : ℤ) : ZMod (2 ^ p)) * ((exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) =
        ((a : ℤ) : ZMod (2 ^ p)) ∧
      ∀ n : ℕ, ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) *
        ((aeval (exAO_tRep a b p) (exAE_B n) : ℤ) : ZMod (2 ^ p))) ∧
    ((∃ c : ℕ, 4 * b ^ 3 ≤ 2 ^ c * (b - a)) ∧
      ∀ c : ℕ, 4 * b ^ 3 ≤ 2 ^ c * (b - a) → ∀ n : ℕ, 1 ≤ n →
        exAO_I a b n = ((((exAO_I a b n : ℤ) : ZMod (2 ^ (c * n))).val : ℕ) : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → exAE_M n 0 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exAO_rational_activity a b ha hab hb
  exact ⟨h1, h2, h3, h4, h5, h6, fun p ↦ exAO_rational_factor a b hb p,
    exAO_rational_precision a b ha hab, exAG_M_zero_coupling⟩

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
theorem exAO_main_J130 (S : Finset Site) (hS : S.Nonempty) :
    (∀ (i : Fin 3) (v : Site), v ∈ S → 2 ≤ {b ∈ exAO_cutSet S |
      b.2 = i ∧ Function.update b.1 i 0 = Function.update v i 0}.ncard) ∧
    2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S) ≤ exAO_cut S ∧
    216 * S.card ^ 2 ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S)) ^ 3 ∧
    6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 * (exAO_P 0 S + exAO_P 1 S + exAO_P 2 S : ℕ) : ℝ) ∧
    S.card ^ 2 ≤ exAO_P 0 S * exAO_P 1 S * exAO_P 2 S ∧
    (exAO_cut S ^ 3 = 216 * S.card ^ 2 ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) ∧
    ((exAO_cut S : ℝ) = 6 * (S.card : ℝ) ^ ((2 : ℝ) / 3) ↔
      ∃ (l : ℕ) (a : Site), 1 ≤ l ∧ S = (lowT_cube l).image (· + a)) :=
  exAO_geom_J130 S hS

/-- Inventory J131a (paper tex 4122-4125, (field:exposed), first clause): "`c_{m,n} = 0` if
`m < 6 n^{2/3}`", for the coefficients `c_{m,n} = [w^m ζ^n] ρ(w², ζ)` of the low-temperature
density; in the paper's real form and in the integer form `m³ < 216 n²`. -/
theorem exAO_main_J131a (m n : ℕ) :
    ((m : ℝ) < 6 * (n : ℝ) ^ ((2 : ℝ) / 3) → exAO_c m n = 0) ∧
      (m ^ 3 < 216 * n ^ 2 → exAO_c m n = 0) :=
  exAO_geom_J131a m n

/-- Inventory J131b (paper tex 4124-4126, (field:exposed), second clause), PARITY CLAUSE ONLY
(orchestrator's decision on the data gate D3; the paper states an exact value, which is not
stated here): for every `ℓ ≥ 1` the density coefficient `c_{6ℓ², ℓ³}` is congruent to `ℓ`
modulo `2`. -/
theorem exAO_main_J131b (l : ℕ) (hl : 1 ≤ l) :
    ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) = (l : ZMod 2) :=
  exAO_geom_J131b l hl

/-- Inventory J132 (paper tex 4128): "By (field:exposed), the nonzero parity support has
finite fibers, but for odd `ℓ` contains `(6ℓ², ℓ³)`, with unbounded ratio. Thus the density
array in `(w, ζ)` is not jointly 2-automatic modulo two, and reduction modulo two excludes it
at every higher binary precision." The array is `(m, n) ↦ c_{m,n}` (index `0` is the power of
`w`, index `1` the power of `ζ`), and joint 2-automaticity is the finiteness of the binary
kernel (`cubAL_IsAuto`). The generic pumping lemma of the same paragraph is
`exAD_main_J132`. -/
theorem exAO_main_J132 :
    (∀ m : ℕ, {n : ℕ | ((exAO_c m n : ℤ) : ZMod 2) ≠ 0}.Finite) ∧
    (∀ l : ℕ, Odd l → ((exAO_c (6 * l ^ 2) (l ^ 3) : ℤ) : ZMod 2) ≠ 0) ∧
    (∀ C : ℕ, ∃ m n : ℕ, ((exAO_c m n : ℤ) : ZMod 2) ≠ 0 ∧ C * (m + 1) < n) ∧
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2)) ∧
    ∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_geom_J132

/-- Inventory J133 (paper tex 4130-4137, (field:density-back)): "Solving (field:D-transform)
using (field:B-polynomial) gives the exact formal identity
`ρ(y, ζ) = ζ/(1+ζ) - ((1-ζ)/(1+ζ)) Σ_{n ≥ 1} B_n(y) ((1-y) ζ/(1+ζ)²)^n`. If the unscaled
coefficient array of `B_n` were automatic modulo two, so would be the coefficient array of
(field:density-back) after `y = w²`. [...] For odd `c`, the affine map `y = a + cX` is
invertible modulo two [...]. This proves the negative half for all `p`."
(1) the identity in `(ℤ[y])⟦ζ⟧` for `exAO_rhoY` (plan name `exAO_density_back`); (2) the
coefficients of `exAO_rhoY` are those of the density `exAO_rho`; (3) the division-free form
`(1 + ζ) ρ = ζ - (1 - ζ) Σ_n C_n ξ(ζ)^n`; (4) automaticity modulo two of the unscaled array
`(n, k) ↦ [y^k] B_n` would give automaticity of the density array `(m, N) ↦ c_{m,N}`;
(5) for odd `c`, automaticity modulo two of `(n, j) ↦ [X^j] B_n(a + cX)` would give that of
the unscaled array; (6) the negative half for every `p ≥ 1`. -/
theorem exAO_main_J133 :
    (exAO_rhoY = PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 -
      (1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else exAE_B n).subst
          (PowerSeries.C (1 - X : ℤ[X]) *
            (PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1))) ∧
    (∀ r n : ℕ, (PowerSeries.coeff n exAO_rhoY).coeff r =
      MvPowerSeries.coeff (lowT_mono r n) exAO_rho) ∧
    ((1 + PowerSeries.X) * exAO_rhoY =
      PowerSeries.X - (1 - PowerSeries.X) * exAO_Cser.subst (exAO_xi ℤ[X])) ∧
    (cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2)) →
      cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2))) ∧
    (∀ a c : ℤ, Odd c →
      cubAL_IsAuto (fun z : Fin 2 → ℕ ↦
        ((((exAE_B (z 0)).comp (C a + C c * X)).coeff (z 1) : ℤ) : ZMod 2)) →
      cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2))) ∧
    (∀ a c : ℤ, Odd c → ∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :=
  exAO_neg_J133

/-- Inventory J134 (paper tex 4139): "For the positive half, let `c` be even. If `a` is odd,
expand in the `(1-y)` basis. For fixed `j` the sequence `n ↦ β_{n,j} mod 2^p` is automatic
by theorem field:transform at precision `p + 2j` followed by the fixed exact division by
`4^j`. Since `1 - a - cX` is even coefficientwise, only `j < p` survive after the affine
substitution. The resulting fixed finite sum of automatic sequences times fixed polynomials is
jointly automatic."
(1) the `(1-y)` basis: `B_n(y) = Σ_{j ≤ 2n} β_{n,j} (1-y)^j` for `n ≥ 1`, with
`β_{n,j} = exAJ_beta n j = [X^j] B_n(1 - X)`; (2) Theorem field:transform (d) at every
precision `q`: the array `(n, j) ↦ b*_{n,j} mod 2^q` (`exAN_bstarArr q`) is jointly
2-automatic; (3) the exact division: `b*_{n,j} = 4^j β_{n,j}`, and the residue of `β_{n,j}`
modulo `2^p` is the residue of `b*_{n,j}` modulo `2^{p+2j}` divided by `4^j`; (4) for all
`p, j` the sequence `n ↦ β_{n,j} mod 2^p` is automatic; (5) for odd `a` and even `c` only
`j < p` survive: `[X^i] B_n(a + cX) ≡ Σ_{j<p} β_{n,j} [X^i] (1 - a - cX)^j (mod 2^p)`; (6) for
odd `a`, even `c` and every `p`, the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly
2-automatic. -/
theorem exAO_main_J134 :
    (∀ n : ℕ, 1 ≤ n →
      exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_beta n j) * (1 - X) ^ j) ∧
    (∀ q : ℕ, cubAL_IsAuto (exAN_bstarArr q)) ∧
    (∀ p n j : ℕ, exAJ_bstar n j = 4 ^ j * exAJ_beta n j ∧
      ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) =
        (((exAN_bstarArr (p + 2 * j) ![n, j]).val / 4 ^ j : ℕ) : ZMod (2 ^ p))) ∧
    (∀ p j : ℕ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ a c : ℤ, Odd a → Even c → ∀ p n i : ℕ,
      ((((exAE_B n).comp (C a + C c * X)).coeff i : ℤ) : ZMod (2 ^ p)) =
        ∑ j ∈ Finset.range p, ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) *
          ((((C (1 - a) + C (-c) * X : ℤ[X]) ^ j).coeff i : ℤ) : ZMod (2 ^ p))) ∧
    (∀ a c : ℤ, Odd a → Even c → ∀ p : ℕ,
      cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :=
  ⟨exAJ_B_expansion, fun q ↦ (exAN_bstar_auto q).2.2.2.1, exAO_beta_div, exAO_beta_isAuto,
    fun a c ha hc p n i ↦ exAO_affine_beta_expansion a c ha hc p n i,
    fun a c ha hc p ↦ exAO_affine_auto_odd a c ha hc p⟩

/-- Inventory J135 (paper tex 4141), the positive half for even `a`, step by step, and the
last two sentences of the proof:
(1) "`[y^r] ρ(y, ζ)` is a polynomial in `ζ`, by (field:exposed) with `m = 2r`":
`[y^r ζ^n] ρ = 0` if `r³ < 27 n²`;
(2) `[y^r] D_n = [y^r] C_n` is the `ξ^n`-coefficient of a rational function of the Catalan
series, explicitly `[r = 0] ½ binom(2n, n) + Σ_{m=1}^{r³} binom(2n, n+m) [y^r] q_m`;
(3) "`n ↦ [y^r] D_n(y)` is automatic";
(4) "Division by `(1-y)^n` through degree `r` uses only the finitely many lower `y`-degrees
and the coefficients `binom(n+i-1, i)`, `0 ≤ i ≤ r`";
(5) "`n ↦ [y^r] B_n(y)` is automatic at fixed `r`";
(6) "Substitution of the even polynomial `a + cX` kills all `r ≥ p` modulo `2^p`";
(7) the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly automatic for even `a, c`;
(8) "A fixed 2-adic integer is specified modulo `2^p` by an ordinary integer, so the
specialization assertion follows from the same theorem with `c = 0`": for EVERY integer `t`
(even or odd) the sequence `n ↦ B_n(t) mod 2^p` is automatic, and (9) it depends on
`t mod 2^p` only;
(10) "the multiplier `b^{2n}` is periodic with period dividing a power of two" (odd `b`). -/
theorem exAO_main_J135 :
    (∀ r n : ℕ, r ^ 3 < 27 * n ^ 2 → MvPowerSeries.coeff (lowT_mono r n) exAO_rho = 0) ∧
    (∀ n r : ℕ, (exAE_C n).coeff r = (if r = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 (r ^ 3), (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff r) ∧
    (∀ p r : ℕ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ (((exAE_C n).coeff r : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ n r : ℕ, 1 ≤ n → (exAE_B n).coeff r =
      ∑ i ∈ Finset.range (r + 1), (Nat.choose (n + i - 1) i : ℤ) * (exAE_C n).coeff (r - i)) ∧
    (∀ p r : ℕ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ (((exAE_B n).coeff r : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ (P : ℤ[X]) (a c : ℤ), Even a → Even c → ∀ p j : ℕ,
      (((P.comp (C a + C c * X)).coeff j : ℤ) : ZMod (2 ^ p)) =
        ∑ r ∈ Finset.range p, ((P.coeff r : ℤ) : ZMod (2 ^ p)) *
          ((((C a + C c * X : ℤ[X]) ^ r).coeff j : ℤ) : ZMod (2 ^ p))) ∧
    (∀ a c : ℤ, Even a → Even c → ∀ p : ℕ,
      cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ (t : ℤ) (p : ℕ),
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ (t s : ℤ) (p : ℕ), ((t : ℤ) : ZMod (2 ^ p)) = ((s : ℤ) : ZMod (2 ^ p)) → ∀ n : ℕ,
      ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) = ((aeval s (exAE_B n) : ℤ) : ZMod (2 ^ p))) ∧
    (∀ b : ℤ, Odd b → ∀ p n : ℕ,
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n + 2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := exAO_neg_J135
  exact ⟨h1, h2, h3, h4, h5, h6, h7, exAO_specialization,
    fun t s p h n ↦ exAO_specialization_congr t s p h n, h9⟩

/-- **`[ζ^n] ρ = -q_n`** (paper tex 801-805; the bridge left by the first run): (1) for all
`r, n`, `[y^r ζ^n] ρ = -[y^r] q_n`; (2) the coefficient of `ζ^n` of `exAO_rhoY` (the density as
a series in `ζ` over `ℤ[y]`) is `-q_n`, and its coefficients are those of `exAO_rho`; (3) for
`n ≥ 1` and every torus side `L ≥ 2n`, the coefficient of `ζ^n` of the torus density
`ρ_L = (ζ/N) ∂_ζ log Q_L^mag` (`exAH_rhoL L`, the paper's definition) is that of `ρ`. -/
theorem exAO_main_bridge :
    (∀ r n : ℕ, MvPowerSeries.coeff (lowT_mono r n) exAO_rho = -(exAE_q n).coeff r) ∧
    (∀ n : ℕ, PowerSeries.coeff n exAO_rhoY = -exAE_q n) ∧
    (∀ r n : ℕ, (PowerSeries.coeff n exAO_rhoY).coeff r =
      MvPowerSeries.coeff (lowT_mono r n) exAO_rho) ∧
    (∀ (n L : ℕ) [NeZero L], 1 ≤ n → 2 * n ≤ L → ∀ r : ℕ,
      (PowerSeries.coeff n (exAH_rhoL L)).coeff r =
        ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ)) :=
  exAO_neg_bridge

end Ising3D
