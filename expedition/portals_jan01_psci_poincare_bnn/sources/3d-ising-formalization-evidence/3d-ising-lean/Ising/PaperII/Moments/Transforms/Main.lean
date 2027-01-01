import Ising.PaperII.Moments.Transforms.Bal
import Ising.PaperII.Moments.Transforms.Euler
import Ising.PaperII.Moments.Transforms.Binom
import Ising.PaperII.Moments.Transforms.Dvd
import Ising.PaperII.Moments.Transforms.Unit
import Ising.PaperII.Moments.Transforms.Pow
import Ising.PaperII.Moments.Transforms.Newton

/-!
# Stage ExAA: entry points (generic algebra for `cubic_ising_onsager.tex`)

Leaf of stage ExAA of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"). The stage contains only generic algebra: no Ising object
occurs, every statement is universally quantified, and nothing is evaluated. One entry point per
inventory entry (generic parts; the Ising parts of these entries belong to later stages):

* J37 (tex 577-585), balanced residues `bal_m` of (ons:residues): `exAA_main_J37`;
* J69 (tex 807-812), `ξ = ζ/(1+ζ)²` and its integral Catalan inverse: `exAA_main_J69`;
* J71 (tex 814-817), the formal identity (field:D-transform): `exAA_main_J71`;
* J79 (tex 862-867), Lagrange coefficients `C_{M,m}`, the absorption identity and the rational
  generating function of the binomial array: `exAA_main_J79`;
* J103 (tex 3926-3933), the binomial identities and inequalities of the height bound:
  `exAA_main_J103`;
* J108 (tex 3948-3953), successive extraction of the factors `1 - A_n s^n` of a unit, the
  divisor relation, integrality (Gauss, monic division): `exAA_main_J108`;
* J110 (tex 3957), `X ≡ Y (mod 2^p)` implies `X^r ≡ Y^r (mod 2^{p + v₂(r)})`: `exAA_main_J110`;
* J113 (tex 3985), only the pure identity `ζ/(1-ζ) = ½((1-4ξ)^{-1/2} - 1)`: `exAA_main_J113`
  (the 3D values displayed in that paragraph are data and are not formalised);
* J120 (tex 4034-4051), Lemma `field:newton`: `exAA_main_J120`.

Two further entry points collect tools of the stage plan that serve entries of later stages:
`exAA_main_divisibility` (the toolkit for `(1-y)^n ∣ C_n`, J36/J73) and `exAA_main_circle` (the
circle identity behind (ons:moment-poly), J35).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

universe u v

/-- **Entry point J37** (tex 577-585, (ons:residues)): the balanced residue
`bal_m(r) = r - m ⌊r/m + 1/2⌋` "extends [the operation of Theorem `bulk:recovery`] to any integer
representative of a residue class modulo a positive integer `m`". Clauses: the defining formula;
`bal_m(r) ≡ r (mod m)`; `-m ≤ 2 bal_m(r) < m`; independence of the representative; uniqueness;
agreement with the library operation `cubAQ_bal p` on `0 ≤ r < 2^p`; exact recovery of an integer
`c` with `2|c| < 2^p` from any representative of its class modulo `2^p` (the mechanism of
(ons:recovery)). -/
theorem exAA_main_J37 :
    (∀ m r : ℤ, exAA_bal m r = r - m * ⌊(r : ℚ) / m + 1 / 2⌋) ∧
    (∀ m r : ℤ, exAA_bal m r ≡ r [ZMOD m]) ∧
    (∀ m r : ℤ, 0 < m → -m ≤ 2 * exAA_bal m r ∧ 2 * exAA_bal m r < m) ∧
    (∀ m r s : ℤ, 0 < m → r ≡ s [ZMOD m] → exAA_bal m r = exAA_bal m s) ∧
    (∀ m r c : ℤ, 0 < m → r ≡ c [ZMOD m] → -m ≤ 2 * c → 2 * c < m → exAA_bal m r = c) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ r : ℤ, 0 ≤ r → r < 2 ^ p → exAA_bal (2 ^ p) r = cubAQ_bal p r) ∧
    (∀ (p : ℕ) (r c : ℤ), (r : ZMod (2 ^ p)) = (c : ZMod (2 ^ p)) → 2 * |c| < 2 ^ p →
      exAA_bal (2 ^ p) r = c) :=
  ⟨fun _ _ ↦ rfl, exAA_bal_modEq, exAA_bal_range, exAA_bal_congr,
    fun m r c hm h h1 h2 ↦ exAA_bal_unique m r c hm h h1 h2,
    fun p hp r h0 h1 ↦ exAA_bal_eq_cubAQ_bal p hp r h0 h1, exAA_bal_two_pow_eq⟩

/-- **Entry point J69** (tex 807-812, generic part): "Put `ξ = ζ/(1+ζ)²`, so that `x = 4ξ`,
`q = 1 - 4ξ`. Its formal inverse at zero, `ζ = ξ(1+ζ)²`, has integer Catalan coefficients."
Clauses: the functional equation of `ζ = exAA_cat ∈ ℤ⟦ξ⟧`; its coefficients are the Catalan
numbers; `(1-ζ)² = (1-4ξ)(1+ζ)²` (so `q = ((1-ζ)/(1+ζ))²`); `ξ(ζ) (1+ζ)² = ζ` for
`ξ(ζ) = exAA_xi`; `ξ(ζ(ξ)) = ξ` and `ζ(ξ(ζ)) = ζ`; uniqueness of the solution of
`Z = ξ(1+Z)²` over every commutative ring. The finite-volume identity (field:finite-bridge)
itself belongs to stage ExAI. -/
theorem exAA_main_J69 :
    exAA_cat = X * (1 + exAA_cat) ^ 2 ∧
    (∀ n : ℕ, coeff n exAA_cat = if n = 0 then 0 else (catalan n : ℤ)) ∧
    (1 - exAA_cat) ^ 2 = (1 - 4 * X) * (1 + exAA_cat) ^ 2 ∧
    exAA_xi * (1 + X) ^ 2 = X ∧
    exAA_xi.subst exAA_cat = X ∧
    exAA_cat.subst exAA_xi = X ∧
    (∀ (R : Type u) [CommRing R] (Z : PowerSeries R), Z = X * (1 + Z) ^ 2 → Z = exAA_catR R) :=
  ⟨exAA_cat_eq, exAA_cat_coeff, exAA_cat_sq, exAA_xi_mul, exAA_xi_subst_cat, exAA_cat_subst_xi,
    fun _ _ Z hZ ↦ exAA_catR_unique Z hZ⟩

/-- **Entry point J71** (tex 814-817, (field:D-transform), formal part):
`D_L = -(ξ/N) ∂_ξ log G_L = ζ/(1-ζ) - ((1+ζ)/(1-ζ)) ρ_L(y, ζ)`. Over every commutative ring `R`:

1. Euler transport: `ξ ∂_ξ (F∘ζ) · (1-ζ) = (1+ζ) · ((ζ ∂_ζ F)∘ζ)` for every series `F`;
2. the identity (field:D-transform) for `G (1+ζ)^N = Q(ζ)`, `N ρ Q = ζ Q'`, `N D G = -ξ G'`
   (`Q(0) = 1`, `N` not a zero divisor of `R`): `D (1-ζ) = ζ - (1+ζ) ρ(ζ)`;
3. coefficient extraction: `[ξ^n] ((1+ζ)/(1-ζ)) F(ζ) = Σ_{m ≤ n} binom(2n, n+m) [ζ^m] F`;
4. the bulk form: `[ξ^n] (ζ/(1-ζ) + ((1+ζ)/(1-ζ)) Σ_{m≥1} q_m ζ^m) = ½ binom(2n, n) +
   Σ_{m=1}^{n} binom(2n, n+m) q_m` for `n ≥ 1`, the formula (ons:moment-poly) for `C_n`.

Here `1/(1-ζ)` is `exAA_catInvR R`, with `(1-ζ) · exAA_catInvR R = 1` (clause 5). -/
theorem exAA_main_J71 (R : Type u) [CommRing R] :
    (∀ F : PowerSeries R, X * d⁄dX (F.subst (exAA_catR R)) * (1 - exAA_catR R) =
      (1 + exAA_catR R) * (X * d⁄dX F).subst (exAA_catR R)) ∧
    (∀ (N : ℕ), (∀ a : R, (N : R) * a = 0 → a = 0) → ∀ Q ρ G D : PowerSeries R,
      constantCoeff Q = 1 → (N : PowerSeries R) * (ρ * Q) = X * d⁄dX Q →
      G * (1 + exAA_catR R) ^ N = Q.subst (exAA_catR R) →
      (N : PowerSeries R) * (D * G) = -(X * d⁄dX G) →
      D * (1 - exAA_catR R) =
        exAA_catR R - (1 + exAA_catR R) * ρ.subst (exAA_catR R)) ∧
    (∀ (F : PowerSeries R) (n : ℕ),
      coeff n ((1 + exAA_catR R) * exAA_catInvR R * F.subst (exAA_catR R)) =
        ∑ m ∈ Finset.range (n + 1), (Nat.choose (2 * n) (n + m) : R) * coeff m F) ∧
    (∀ (q : ℕ → R) (n : ℕ), 1 ≤ n →
      coeff n (exAA_catR R * exAA_catInvR R + (1 + exAA_catR R) * exAA_catInvR R *
          (PowerSeries.mk fun m ↦ if m = 0 then 0 else q m).subst (exAA_catR R)) =
        ((n.centralBinom / 2 : ℕ) : R) +
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : R) * q m) ∧
    (1 - exAA_catR R) * exAA_catInvR R = 1 :=
  ⟨exAA_euler_transport, fun N hN Q ρ G D hQ hρ hG hD ↦ exAA_D_transform N hN Q ρ G D hQ hρ hG hD,
    exAA_coeff_transform, exAA_C_transform, exAA_catInvR_mul R⟩

/-- The kernel `C_{M,m}` as a difference of two affine pullbacks of the binomial array
(tex 867): for `m < M` it is the difference of the coefficients of `U^{2M-1} V^{M-m}` and
`U^{2M-1} V^{M-m-1}` of the binomial series `1/(1 - U(1+V))`. -/
theorem exAA_CMm_eq_binomSeries (M m : ℕ) (h : m < M) :
    exAA_CMm M m =
      MvPowerSeries.coeff (Finsupp.single 0 (2 * M - 1) + Finsupp.single 1 (M - m))
          exAA_binomSeries -
        MvPowerSeries.coeff (Finsupp.single 0 (2 * M - 1) + Finsupp.single 1 (M - m - 1))
          exAA_binomSeries := by
  rw [exAA_CMm_of_le M m h.le, exAA_binomSeries_coeff, exAA_binomSeries_coeff]
  simp [h]

/-- **Entry point J79** (tex 862-867, generic part): "Lagrange inversion gives
`[d^M] v(d)^m = (m/M) binom(2M, M-m) = C_{M,m}` for `M ≥ m ≥ 1`. [...] use
`n binom(k, n) = k binom(k-1, n-1)` [...] The array of binomial coefficients has rational
generating function `1/(1 - U(1+V))`, and `C_{M,m}` is a difference of its affine pullbacks."
Here `v(d)` is the Catalan series (`v = d (1+v)²`) and `C_{M,m} = exAA_CMm M m` is the kernel
(field:binomial-kernel), with binomial coefficients outside their natural range equal to zero.
Clauses: `[d^M] v^m = C_{M,m}` for ALL `M, m ≥ 0`; the paper's formula for `m ≤ M`;
`C_{M,m} = 0` for `M < m`; `C_{M,m} = (m/M) binom(2M, M-m)` for `M ≥ m ≥ 1`; the absorption
identity; the generating function; the affine pullbacks. -/
theorem exAA_main_J79 :
    (∀ M m : ℕ, coeff M (exAA_cat ^ m) = exAA_CMm M m) ∧
    (∀ M m : ℕ, m ≤ M → exAA_CMm M m = (Nat.choose (2 * M - 1) (M - m) : ℤ) -
      if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0) ∧
    (∀ M m : ℕ, M < m → exAA_CMm M m = 0) ∧
    (∀ M m : ℕ, 1 ≤ m → m ≤ M →
      (exAA_CMm M m : ℚ) = (m : ℚ) / M * (Nat.choose (2 * M) (M - m) : ℚ)) ∧
    (∀ n k : ℕ, 1 ≤ n → n * Nat.choose k n = k * Nat.choose (k - 1) (n - 1)) ∧
    exAA_binomSeries * (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) = 1 ∧
    (∀ M m : ℕ, m < M → exAA_CMm M m =
      MvPowerSeries.coeff (Finsupp.single 0 (2 * M - 1) + Finsupp.single 1 (M - m))
          exAA_binomSeries -
        MvPowerSeries.coeff (Finsupp.single 0 (2 * M - 1) + Finsupp.single 1 (M - m - 1))
          exAA_binomSeries) :=
  ⟨exAA_coeff_cat_pow, exAA_CMm_of_le, exAA_CMm_of_lt, exAA_CMm_rat, exAA_choose_absorb,
    exAA_binomSeries_mul, exAA_CMm_eq_binomSeries⟩

/-- **Entry point J103** (tex 3926-3933, binomial part of the height estimate):
`Σ_{j=0}^{k} binom(n+j-1, j) = binom(n+k, k) ≤ binom(3n, n) ≤ (27/4)^n` for `k ≤ 2n`, and
`(37 · 27/4)^n = (999/4)^n < 2^{8n}` for `n ≥ 1`. The bound on `|[y^k] B_n|` itself belongs to
stage ExAF. -/
theorem exAA_main_J103 :
    (∀ n k : ℕ, ∑ j ∈ Finset.range (k + 1), Nat.choose (n + j - 1) j = Nat.choose (n + k) k) ∧
    (∀ n k : ℕ, k ≤ 2 * n → Nat.choose (n + k) k ≤ Nat.choose (3 * n) n) ∧
    (∀ n : ℕ, (Nat.choose (3 * n) n : ℚ) ≤ (27 / 4) ^ n) ∧
    (∀ n : ℕ, (Nat.choose (3 * n) n : ℝ) ≤ (27 / 4) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((37 : ℚ) * (27 / 4)) ^ n = (999 / 4) ^ n ∧ ((999 : ℚ) / 4) ^ n < 2 ^ (8 * n)) :=
  ⟨exAA_hockey, exAA_choose_le_three, exAA_choose_three, exAA_choose_three_real,
    exAA_height_const⟩

/-- **Entry point J108** (tex 3948-3953, generic part): "Successive extraction of factors
`1 - A_n s^n` therefore yields integer polynomials. Taking formal logarithms gives
(field:moments) and (field:product-recursion)." For a power series `U` with constant coefficient
`1` over a commutative ring `R`, with `A_n = exAA_unitFactor U n`:

1. `U ≡ ∏_{m=1}^{n} (1 - A_m X^m)` modulo `X^{n+1}` for every `n`;
2. the `A_n` are unique with this property;
3. the `A_n` lie in every subring containing the coefficients of `U` (integrality);
4. if `X U' = -U Σ_{n≥1} B_n X^n`, then `B_n = Σ_{m ∣ n} m A_m^{n/m}` (field:moments) and
   `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` (field:product-recursion) for `n ≥ 1`.

The `ℚ`-algebra form with `U = exp(-Σ B_n X^n / n)` is `exAA_main_J108_exp`; the divisibility
by `(1-y)^n` and the Gauss step are in `exAA_main_divisibility`. The integral unit itself
(Bezout argument on tori) belongs to stages ExAE and ExAI. -/
theorem exAA_main_J108 (R : Type u) [CommRing R] (U : PowerSeries R)
    (hU : constantCoeff U = 1) :
    (∀ n k : ℕ, k ≤ n →
      coeff k (∏ m ∈ Finset.Icc 1 n, (1 - C (exAA_unitFactor U m) * X ^ m)) = coeff k U) ∧
    (∀ A' : ℕ → R, (∀ n k : ℕ, k ≤ n →
      coeff k (∏ m ∈ Finset.Icc 1 n, (1 - C (A' m) * X ^ m)) = coeff k U) →
      ∀ n : ℕ, 1 ≤ n → A' n = exAA_unitFactor U n) ∧
    (∀ S : Subring R, (∀ k : ℕ, coeff k U ∈ S) → ∀ n : ℕ, exAA_unitFactor U n ∈ S) ∧
    (∀ B : ℕ → R, X * d⁄dX U = -(U * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) →
      ∀ n : ℕ, 1 ≤ n →
        B n = ∑ m ∈ n.divisors, (m : R) * exAA_unitFactor U m ^ (n / m) ∧
        (n : R) * exAA_unitFactor U n =
          B n - ∑ m ∈ n.properDivisors, (m : R) * exAA_unitFactor U m ^ (n / m)) :=
  ⟨fun n k hk ↦ exAA_unitFactor_spec U hU n k hk,
    fun A' h n hn ↦ exAA_unitFactor_unique U A' h n hn,
    fun S hS n ↦ exAA_unitFactor_mem S U hS n,
    fun B hB n hn ↦ ⟨exAA_unitFactor_divisor U B hU hB n hn,
      exAA_unitFactor_recursion U B hU hB n hn⟩⟩

/-- **Entry point J108, exponential form** (tex 3953, (field:moments) and
(field:product-recursion)). Over a `ℚ`-algebra `R`, for any sequence `B_n`: the unit
`U = exp(-Σ_{n≥1} B_n X^n / n)` (`exAA_expNeg B`) has constant coefficient `1` and logarithmic
derivative `X U' = -U Σ B_n X^n`, and is the only such series; its product coefficients `A_n`
satisfy `B_n = Σ_{m ∣ n} m A_m^{n/m}`; and a sequence `A'` satisfying the triangular relation
`n A'_n = B_n - Σ_{m ∣ n, m < n} m A'_m^{n/m}` (`n ≥ 1`) is the sequence of product
coefficients. -/
theorem exAA_main_J108_exp (R : Type u) [CommRing R] [Algebra ℚ R] (B : ℕ → R) :
    constantCoeff (exAA_expNeg B) = 1 ∧
    X * d⁄dX (exAA_expNeg B) =
      -(exAA_expNeg B * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) ∧
    (∀ U : PowerSeries R, constantCoeff U = 1 →
      X * d⁄dX U = -(U * PowerSeries.mk fun n ↦ if n = 0 then 0 else B n) →
      U = exAA_expNeg B) ∧
    (∀ n : ℕ, 1 ≤ n →
      B n = ∑ m ∈ n.divisors, (m : R) * exAA_unitFactor (exAA_expNeg B) m ^ (n / m)) ∧
    (∀ A' : ℕ → R, (∀ n : ℕ, 1 ≤ n → (n : R) * A' n =
        B n - ∑ m ∈ n.properDivisors, (m : R) * A' m ^ (n / m)) →
      ∀ n : ℕ, 1 ≤ n → A' n = exAA_unitFactor (exAA_expNeg B) n) :=
  ⟨exAA_expNeg_constantCoeff B, exAA_expNeg_derivative B,
    fun U hU hB ↦ exAA_expNeg_unique B U hU hB,
    fun n hn ↦ exAA_unitFactor_divisor_exp B n hn,
    fun A' h n hn ↦ exAA_unitFactor_eq_of_recursion B A' h n hn⟩

/-- **Entry point J110** (tex 3957, generic part): "In an integer polynomial ring,
`X ≡ Y (mod 2^p)`, `p ≥ 1`, implies `X^r ≡ Y^r (mod 2^{p + v₂(r)})` by odd-power factorization
and repeated squaring." Stated in every commutative ring, with `v₂(r) = padicValNat 2 r`
(equivalently `multiplicity 2 r`), and in the form `r = 2^v s`. The modular evaluator built on
it belongs to stage ExAJ. -/
theorem exAA_main_J110 (R : Type u) [CommRing R] (x y : R) (p : ℕ) (hp : 1 ≤ p)
    (h : (2 : R) ^ p ∣ x - y) :
    (∀ r : ℕ, (2 : R) ^ (p + padicValNat 2 r) ∣ x ^ r - y ^ r) ∧
    (∀ r : ℕ, (2 : R) ^ (p + multiplicity 2 r) ∣ x ^ r - y ^ r) ∧
    (∀ v s : ℕ, (2 : R) ^ (p + v) ∣ x ^ (2 ^ v * s) - y ^ (2 ^ v * s)) :=
  ⟨fun r ↦ exAA_two_adic_pow x y p r hp h,
    fun r ↦ exAA_two_adic_pow_multiplicity x y p r hp h,
    fun v s ↦ exAA_two_pow_dvd_pow_sub_pow x y p v s hp h⟩

/-- **Entry point J113** (tex 3985, ONLY the pure power-series identity; the 3D values displayed
in that paragraph are data and are not formalised):
`ζ/(1-ζ) = ½((1-4ξ)^{-1/2} - 1)` for the Catalan series `ζ = ξ(1+ζ)²`. In `ℤ⟦ξ⟧`, with
`1/(1-ζ) = exAA_catInv`: `S = 1 + 2ζ/(1-ζ)` satisfies `S² (1-4ξ) = 1`; it is the only series with
constant coefficient `1` and this property; and `[ξ^n] ζ/(1-ζ) = ½ binom(2n, n)` for `n ≥ 1`. -/
theorem exAA_main_J113 :
    (1 - exAA_cat) * exAA_catInv = 1 ∧
    (1 + 2 * (exAA_cat * exAA_catInv)) ^ 2 * (1 - 4 * X) = 1 ∧
    (∀ S : PowerSeries ℤ, constantCoeff S = 1 → S ^ 2 * (1 - 4 * X) = 1 →
      S = 1 + 2 * (exAA_cat * exAA_catInv)) ∧
    (∀ n : ℕ, 1 ≤ n → coeff n (exAA_cat * exAA_catInv) = ((n.centralBinom / 2 : ℕ) : ℤ)) ∧
    (∀ m n : ℕ, coeff n ((1 + exAA_cat) * exAA_cat ^ m * exAA_catInv) =
      (Nat.choose (2 * n) (n + m) : ℤ)) :=
  ⟨exAA_catInv_mul, exAA_cat_div_sqrt, exAA_cat_div_sqrt_unique, exAA_coeff_cat_div,
    exAA_coeff_cat_pow_mul⟩

/-- **Entry point J120** (tex 4034-4051), Lemma `field:newton`: with `f(k) = d_k⁻¹`,
`d_k = (2k-1)!!`, in the 2-adic integers and `α_j = (Δ^j f)(0)`: "For all `j ≥ 0`,
`v₂(α_j) ≥ ⌈j/2⌉`, with `v₂(α_{2j}) = j`. In particular, modulo `2^p` only `j ≤ 2p-2` are
needed." Valuations are stated as divisibility in `ℤ_[2]` (`⌈j/2⌉ = (j+1)/2`). Clauses:

1. `d_k f(k) = 1`, and `f`, `α` are the images of the rational `1/(2k-1)!!` and of its rational
   Newton coefficients `exAA_newtonAlpha`;
2. `2^⌈j/2⌉ ∣ α_j`;
3. `α_{2j} = 2^j · unit`, i.e. `α_{2j} ≠ 0` and `v₂(α_{2j}) = j`;
4. Newton's formula `f(k) = Σ_{j ≤ k} α_j binom(k, j)` (in `ℤ_[2]` and in `ℚ`);
5. `f(k) ≡ Σ_{j ≤ 2p-2} α_j binom(k, j)` modulo `2^p`;
6. in `ZMod (2^p)`: `d_k · Σ_{j ≤ 2p-2} binom(k, j) α_j = 1`, and `α_j (-2)^D = 0` when
   `p ≤ ⌈j/2⌉ + D`. -/
theorem exAA_main_J120 :
    ((∀ k : ℕ, (exAA_dfact k : ℤ_[2]) * exAA_newtonF2 k = 1) ∧
      (∀ k : ℕ, ((exAA_newtonF2 k : ℤ_[2]) : ℚ_[2]) = ((exAA_newtonF k : ℚ) : ℚ_[2])) ∧
      (∀ j : ℕ, ((exAA_newtonAlpha2 j : ℤ_[2]) : ℚ_[2]) = ((exAA_newtonAlpha j : ℚ) : ℚ_[2]))) ∧
    (∀ j : ℕ, (2 : ℤ_[2]) ^ ((j + 1) / 2) ∣ exAA_newtonAlpha2 j) ∧
    (∀ j : ℕ, (∃ u : ℤ_[2]ˣ, exAA_newtonAlpha2 (2 * j) = 2 ^ j * (u : ℤ_[2])) ∧
      exAA_newtonAlpha2 (2 * j) ≠ 0 ∧ (exAA_newtonAlpha2 (2 * j)).valuation = j) ∧
    ((∀ k : ℕ, exAA_newtonF2 k =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j) ∧
      (∀ k : ℕ, exAA_newtonF k =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * exAA_newtonAlpha j)) ∧
    (∀ p k : ℕ, (2 : ℤ_[2]) ^ p ∣ exAA_newtonF2 k -
      ∑ j ∈ Finset.range (2 * p - 1), (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j) ∧
    ((∀ p k : ℕ, ((exAA_dfact k : ℕ) : ZMod (2 ^ p)) * ∑ j ∈ Finset.range (2 * p - 1),
        (k.choose j : ZMod (2 ^ p)) * PadicInt.toZModPow p (exAA_newtonAlpha2 j) = 1) ∧
      (∀ p j D : ℕ, p ≤ (j + 1) / 2 + D →
        PadicInt.toZModPow p (exAA_newtonAlpha2 j) * (-2 : ZMod (2 ^ p)) ^ D = 0)) :=
  ⟨⟨exAA_newtonF2_mul, exAA_newtonF2_cast, exAA_newtonAlpha2_cast⟩, exAA_newton_dvd,
    fun j ↦ ⟨exAA_newton_even j, exAA_newton_even_valuation j⟩,
    ⟨exAA_newton_formula, exAA_newton_formula_rat⟩, exAA_newton_trunc,
    ⟨exAA_newton_zmod, exAA_newton_zmod_weight⟩⟩

/-- **The divisibility toolkit for `(1-y)^n`** (stage plan; serves J36, J73 and J108: "divisible
by `(1-y)^n` over `ℚ[y]`, hence over `ℤ[y]` by monic polynomial division", tex 822):

1. (i) divisibility by `(1-y)^n` descends from `ℚ[y]` to `ℤ[y]`;
2. (ii) Gauss: if `(1-y)^n p` (`p ∈ ℚ[y]`) is integral, then so is `p`;
3. (iii) a pointwise limit on `(0,1)` of rational polynomials of bounded degree, each divisible
   by `(1-y)^n`, is divisible by `(1-y)^n`;
4. (iv) `(1-y)^n ∣ p(y²)` implies `(1-y)^n ∣ p(y)` over `ℚ`. -/
theorem exAA_main_divisibility (n : ℕ) :
    (∀ p : Polynomial ℤ, (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ p.map (Int.castRingHom ℚ) →
      (1 - Polynomial.X : Polynomial ℤ) ^ n ∣ p) ∧
    (∀ (p : Polynomial ℚ) (P : Polynomial ℤ),
      P.map (Int.castRingHom ℚ) = (1 - Polynomial.X) ^ n * p →
      ∃ P' : Polynomial ℤ, P'.map (Int.castRingHom ℚ) = p ∧ P = (1 - Polynomial.X) ^ n * P') ∧
    (∀ (ι : Type v) (l : Filter ι) [l.NeBot] (D : ℕ) (pk : ι → Polynomial ℚ) (p : Polynomial ℚ),
      (∀ i, (pk i).natDegree ≤ D) → (∀ i, (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ pk i) →
      (∀ w ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto (fun i ↦ Polynomial.aeval w (pk i)) l
        (nhds (Polynomial.aeval w p))) →
      (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ p) ∧
    (∀ p : Polynomial ℚ, (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ p.comp (Polynomial.X ^ 2) →
      (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ p) :=
  ⟨fun p h ↦ exAA_one_sub_dvd_of_map_dvd n p h, fun p P h ↦ exAA_gauss n p P h,
    fun _ l _ D pk p hdeg hdvd hlim ↦ exAA_dvd_of_tendsto_rat l n D pk p hdeg hdvd hlim,
    fun p h ↦ exAA_dvd_of_comp_sq_rat n p h⟩

/-- **The circle identity** (stage plan; serves J35, the passage from the power sums `q_m` to
the moments, tex 555-560): for `z` on the unit circle,
`((1 + Re z)/2)^n = 4^{-n} (binom(2n, n) + 2 Σ_{m=1}^{n} binom(2n, n+m) Re(z^m))`. -/
theorem exAA_main_circle (z : Circle) (n : ℕ) :
    ((1 + (z : ℂ).re) / 2) ^ n = (4 : ℝ)⁻¹ ^ n * ((Nat.centralBinom n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * ((z : ℂ) ^ m).re) :=
  exAA_circle_identity z n

end Ising3D
