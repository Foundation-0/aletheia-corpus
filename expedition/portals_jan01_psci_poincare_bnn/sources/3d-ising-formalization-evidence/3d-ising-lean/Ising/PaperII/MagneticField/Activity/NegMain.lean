import Ising.PaperII.MagneticField.Activity.NegEven

/-!
# Stage ExAO, second run: entry points

Entry points of the second run of stage ExAO of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 870-878 and
4130-4141), one per inventory entry; everything is fully proved from the library.

* `exAO_neg_bridge` (tex 801-805): `[ζ^n] ρ = -q_n`, and the density of the library is the
  stabilised torus density of the paper;
* `exAO_neg_J80` (tex 870): the cube droplet of side `ℓ` has boundary `6ℓ²` and volume `ℓ³`;
  the unscaled arrays have no finite joint binary kernel; even affine coordinates have one;
* `exAO_neg_J133` (tex 4130-4137, (field:density-back)): the density-back formula and the
  transport of automaticity that proves the negative half;
* `exAO_neg_J81a_odd` (tex 872-878, Theorem field:affine-dichotomy (a), "only if"): for odd
  `c` the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is not jointly 2-automatic;
* `exAO_neg_J135` (tex 4141): the positive half for even `a`, step by step;
* `exAO_neg_J81a_even` (Theorem field:affine-dichotomy (a) for even `a`, both directions);
* `exAO_neg_J81a_succ`: the same two statements for the rows `n ≥ 1` only;
* `exAO_neg_J81b_even` (Theorem field:affine-dichotomy (b) for even `t`);
* `exAO_neg_J128_unscaled` (tex 4103, second half): the unscaled array `β_{n,j}` is not
  automatic;
* `exAO_neg_J81_of_beta`: Theorem field:affine-dichotomy (a) and (b) in full, CONDITIONAL on
  the one statement left to the third run of the stage: for fixed `j`, the sequence
  `n ↦ β_{n,j} mod 2^p` is automatic (`β_{n,j} = [X^j] B_n(1 - X)`; tex 4139, inventory J134).

Not in this run (they need stages ExAN or ExAG): J134 (the hypothesis above), hence the
unconditional `exAO_affine_dichotomy` and `exAO_specialization` for odd `a`, `t`; J129; the
first half of J128. The entries are named `exAO_neg_*` so that the stage leaf `ExAOMain.lean`
of the third run can use `exAO_main_*` without a clash.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- **`[ζ^n] ρ = -q_n`** (paper tex 801-805; the bridge left by the first run): (1) for all
`r, n`, `[y^r ζ^n] ρ = -[y^r] q_n`; (2) the coefficient of `ζ^n` of `exAO_rhoY` (the density as
a series in `ζ` over `ℤ[y]`) is `-q_n`, and its coefficients are those of `exAO_rho`; (3) for
`n ≥ 1` and every torus side `L ≥ 2n`, the coefficient of `ζ^n` of the torus density
`ρ_L = (ζ/N) ∂_ζ log Q_L^mag` (`exAH_rhoL L`, the paper's definition) is that of `ρ`. -/
theorem exAO_neg_bridge :
    (∀ r n : ℕ, MvPowerSeries.coeff (lowT_mono r n) exAO_rho = -(exAE_q n).coeff r) ∧
    (∀ n : ℕ, PowerSeries.coeff n exAO_rhoY = -exAE_q n) ∧
    (∀ r n : ℕ, (PowerSeries.coeff n exAO_rhoY).coeff r =
      MvPowerSeries.coeff (lowT_mono r n) exAO_rho) ∧
    (∀ (n L : ℕ) [NeZero L], 1 ≤ n → 2 * n ≤ L → ∀ r : ℕ,
      (PowerSeries.coeff n (exAH_rhoL L)).coeff r =
        ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ)) :=
  ⟨exAO_coeff_rho_q, exAO_rhoY_coeff, exAO_rhoY_coeff_coeff,
    fun n L _ hn hL ↦ (exAO_rho_torus n L hn hL).2⟩

/-- Inventory J80 (paper tex 870): "A cube of side `ℓ` has boundary size `6ℓ²` and volume `ℓ³`.
These two different scalings are incompatible with a joint finite binary kernel in the
original unscaled thermal and field activities." In contrast (the paper continues), in an
even-scaled affine temperature coordinate the arithmetic moment coefficients do have such a
description.
(1) the cube `[0, ℓ)³` has cut size `6ℓ²` and `ℓ³` sites; (2) the density array
`(m, n) ↦ c_{m,n} mod 2^p` in the activities `(w, ζ)` has no finite binary kernel, `p ≥ 1`
(first run, J132); (3) nor has the unscaled moment array `(n, k) ↦ [y^k] B_n mod 2^p`;
(4) for even `a` and even `c` the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` has one. (The
even-scaled coordinates with odd `a` belong to the third run, see `exAO_neg_J81_of_beta`.) -/
theorem exAO_neg_J80 :
    (∀ l : ℕ, exAO_cut (lowT_cube l) = 6 * l ^ 2 ∧ (lowT_cube l).card = l ^ 3) ∧
    (∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        (((exAE_B (nj 0)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ a c : ℤ, Even a → Even c → ∀ p : ℕ,
      cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :=
  ⟨exAO_cube_droplet, exAO_density_not_auto, exAO_B_not_auto,
    fun a c ha hc p ↦ exAO_affine_auto_even a c ha hc p⟩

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
theorem exAO_neg_J133 :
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
  ⟨exAO_density_back, exAO_rhoY_coeff_coeff, exAO_density_back_mul,
    fun h ↦ exAO_density_auto_of_rho (exAO_rho_auto_of_C (exAO_C_auto_of_B h)),
    exAO_B_auto_of_affine, exAO_affine_not_auto⟩

/-- Inventory J81 (a), direction "only if" (paper tex 872-878, Theorem field:affine-dichotomy:
"For fixed integers `a, c` and `p ≥ 1`, the array `(n, j) ↦ [X^j] B_n(a + cX) (mod 2^p)` is
jointly 2-automatic if and only if `c` is even"): for odd `c`, every integer `a` and every
`p ≥ 1` the array has an infinite binary kernel. -/
theorem exAO_neg_J81a_odd (a c : ℤ) (hc : Odd c) (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_affine_not_auto a c hc p hp

/-- Inventory J81 (a) for even `a` (paper tex 872-878, Theorem field:affine-dichotomy): for
every EVEN integer `a`, every integer `c` (`c = 0` included) and every `p ≥ 1`, the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic if and only if `c` is even. -/
theorem exAO_neg_J81a_even (a c : ℤ) (ha : Even a) (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c :=
  exAO_affine_dichotomy_even a c ha p hp

/-- Inventory J81 (a) on the paper's range `n ≥ 1` (the array of rows `B_1, B_2, …`, written
`(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p`; no statement about the unused index `0` is involved):
(1) for odd `c`, every `a` and every `p ≥ 1` it is not jointly 2-automatic; (2) for even `a`,
every `c` and every `p ≥ 1` it is jointly 2-automatic if and only if `c` is even. -/
theorem exAO_neg_J81a_succ :
    (∀ a c : ℤ, Odd c → ∀ p : ℕ, 1 ≤ p →
      ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ a c : ℤ, Even a → ∀ p : ℕ, 1 ≤ p →
      (cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
        Even c)) :=
  ⟨exAO_affine_not_auto_succ, fun a c ha p hp ↦ exAO_affine_dichotomy_even_succ a c ha p hp⟩

/-- Inventory J81 (b) for even `t` (paper tex 872-878: "In particular, every fixed 2-adic
specialization `n ↦ B_n(t) mod 2^p` is automatic, given `t mod 2^p`"): for every EVEN integer
`t` and every `p`, the sequence `n ↦ B_n(t) mod 2^p` is automatic. -/
theorem exAO_neg_J81b_even (t : ℤ) (ht : Even t) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) :=
  exAO_specialization_even t ht p

/-- Inventory J135 (paper tex 4141), the positive half for even `a`, step by step:
(1) "`[y^r] ρ(y, ζ)` is a polynomial in `ζ`, by (field:exposed) with `m = 2r`":
`[y^r ζ^n] ρ = 0` if `r³ < 27 n²`;
(2) `[y^r] D_n = [y^r] C_n` is the `ξ^n`-coefficient of a rational function of the Catalan
series, explicitly `[r = 0] ½ binom(2n, n) + Σ_{m=1}^{r³} binom(2n, n+m) [y^r] q_m`
(`binom(2n, n+m) = [ξ^n] (1+ζ) ζ^m/(1-ζ)`, stage ExAA);
(3) "`n ↦ [y^r] D_n(y)` is automatic";
(4) "Division by `(1-y)^n` through degree `r` uses only the finitely many lower `y`-degrees
and the coefficients `binom(n+i-1, i)`, `0 ≤ i ≤ r`";
(5) "`n ↦ [y^r] B_n(y)` is automatic at fixed `r`";
(6) "Substitution of the even polynomial `a + cX` kills all `r ≥ p` modulo `2^p`";
(7) the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly automatic for even `a, c`;
(8) "the specialization assertion follows from the same theorem with `c = 0`" (even `t`);
(9) "the multiplier `b^{2n}` is periodic with period dividing a power of two" (odd `b`). -/
theorem exAO_neg_J135 :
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
    (∀ t : ℤ, Even t → ∀ p : ℕ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ b : ℤ, Odd b → ∀ p n : ℕ,
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n + 2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) :=
  ⟨fun r n h ↦ exAO_coeff_rho_eq_zero r n (Or.inr (Or.inl h)), exAO_C_coeff,
    exAO_C_coeff_isAuto, exAO_B_coeff, exAO_B_coeff_isAuto,
    fun P a c ha hc p j ↦ exAO_even_comp_coeff P a c ha hc p j,
    fun a c ha hc p ↦ exAO_affine_auto_even a c ha hc p,
    fun t ht p ↦ exAO_specialization_even t ht p,
    fun b hb p n ↦ exAO_odd_sq_pow_periodic b hb p n⟩

/-- Inventory J128, second half (paper tex 4103: "The scaled moment array in theorem
field:transform is automatic, whereas the corresponding unscaled array is not"): with
`B_n(y) = Σ_j β_{n,j} (1-y)^j`, the unscaled array `(n, j) ↦ β_{n,j} = [X^j] B_n(1 - X)` is
not jointly 2-automatic modulo `2^p` for any `p ≥ 1`. (The first half, the automaticity of
`b*_{n,j} = 4^j β_{n,j}`, is Theorem field:transform (d), stage ExAN.) -/
theorem exAO_neg_J128_unscaled (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (1 - X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_beta_not_auto p hp

/-- **Theorem field:affine-dichotomy, (a) and (b), conditional on inventory J134** (paper
tex 872-878; hypothesis tex 4139). Let `p ≥ 1` and ASSUME that for every `j < p` the sequence
`n ↦ β_{n,j} mod 2^p` is automatic, where `β_{n,j} = [X^j] B_n(1 - X)` are the coefficients of
`B_n` in the `(1-y)` basis (this is the first assertion of tex 4139, "For fixed `j` the
sequence `n ↦ β_{n,j} mod 2^p` is automatic by theorem field:transform at precision `p + 2j`
followed by the fixed exact division by `4^j`"; it is the ONLY statement that the third run of
the stage has to add). Then: (a) for all integers `a, c`, the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic if and only if `c` is even;
(b) for every integer `t`, the sequence `n ↦ B_n(t) mod 2^p` is automatic. -/
theorem exAO_neg_J81_of_beta (p : ℕ) (hp : 1 ≤ p)
    (hβ : ∀ j, j < p → cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      ((((exAE_B n).comp (1 - X)).coeff j : ℤ) : ZMod (2 ^ p)))) :
    (∀ a c : ℤ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c) ∧
    (∀ t : ℤ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) :=
  ⟨exAO_affine_dichotomy_of_beta p hp hβ, exAO_specialization_of_beta p hβ⟩

end Ising3D
