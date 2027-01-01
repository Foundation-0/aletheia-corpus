import Ising.PaperII.MagneticField.ModularRecovery.Evaluator
import Ising.PaperII.MagneticField.ModularRecovery.Affine

/-!
# Stage ExAJ: entry points (finite transforms and exact modular recovery)

Leaf of stage ExAJ of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), subsection "The finite transform into global moment
polynomials" (tex l.832-867) and the appendix passages tex l.3943, l.3957. One entry point per
inventory entry of the stage; every statement is universally quantified and nothing is
evaluated.

* J76 (tex l.832-841), the coefficients `β_{n,j}`, `b*_{n,j}` and the kernel `C_{M,m}`:
  `exAJ_main_J76`;
* J77 (tex l.843-857), Theorem field:transform, clauses (a), (b), (c), (e), (f):
  `exAJ_main_J77`, and `exAJ_transform` (the signature of the stage plan). Clause (d), the joint
  automaticity of `b*`, belongs to stage ExAN;
* J78 (tex l.859), "only thermal orders up to `3n` enter": `exAJ_main_J78`;
* J79 (tex l.862-867), the identity in the variable `d`, the coefficient extraction, and the
  affine form of the summation: `exAJ_main_J79`, `exAJ_main_J79_affine`;
* J107 (tex l.3943), divisibility by `4^j`, precision `2^{12n}`, the thermal precision
  `12n + ⌈log₂(3n)⌉`: `exAJ_main_J107`;
* J110 (tex l.3957), the exact modular evaluator of the product polynomials `A_n`:
  `exAJ_main_J110`.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- **J76: the coefficients in the `(1 - y)` basis** (tex l.832-841). "Put
`B_n(y) = Σ_{j=0}^{2n} β_{n,j} (1 - y)^j`, `b*_{n,j} = [d^j] B_n(1 - 4d) = 4^j β_{n,j}`, and
define, for `M ≥ m ≥ 1`, `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)`. Binomial
coefficients outside their natural range are zero."
(i) for `n ≥ 1`, `B_n = Σ_{j ≤ 2n} β_{n,j} (1 - y)^j` with `β_{n,j} = exAJ_beta n j`;
(ii) the coefficients of any expansion of `B_n` in powers of `1 - y` are the `β_{n,j}`;
(iii) `b*_{n,j} = exAJ_bstar n j` is the coefficient of `d^j` of `B_n(1 - 4d)` and equals
`4^j β_{n,j}`;
(iv) `C_{M,m} = exAA_CMm M m` is the displayed difference for `m ≤ M` (the second binomial is
outside its range, hence zero, when `m = M`). -/
theorem exAJ_main_J76 :
    (∀ n : ℕ, 1 ≤ n →
      exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_beta n j) * (1 - X) ^ j) ∧
    (∀ (n N : ℕ) (c : ℕ → ℤ),
      exAE_B n = ∑ j ∈ Finset.range (N + 1), C (c j) * (1 - X) ^ j →
        ∀ j : ℕ, j ≤ N → exAJ_beta n j = c j) ∧
    (∀ n j : ℕ, exAJ_bstar n j = ((exAE_B n).comp (1 - 4 * X)).coeff j ∧
      exAJ_bstar n j = 4 ^ j * exAJ_beta n j) ∧
    (∀ M m : ℕ, m ≤ M → exAA_CMm M m = (Nat.choose (2 * M - 1) (M - m) : ℤ) -
      if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0) :=
  ⟨exAJ_B_expansion, fun n N c h j hj ↦ exAJ_beta_unique n N c h j hj,
    fun n j ↦ ⟨rfl, exAJ_bstar_eq n j⟩, exAA_CMm_of_le⟩

/-- **Theorem field:transform, clauses (a), (b), (c)** (tex l.843-855), with the signature of the
stage plan. For `n ≥ 1` and `0 ≤ j ≤ 2n`:
(a) the thermal transform (field:thermal-transform),
`β_{n,j} = (-1)^{n+1} n / (4^j (n+j)) Σ_{m=n}^{n+j} binom(2(n+j), n+j-m) Σ_{k=n}^{m} binom(k, n)
h_{m-1,k}`;
(b) the magnetic transform (field:magnetic-transform),
`b*_{n,j} = (-1)^{n+1} Σ_{m=n}^{n+j} C_{n+j,m} Σ_{k=n}^{m} binom(k-1, n-1) a_{m,k}`;
(c) "the second transform is division-free": (b) is an identity between integers, and
`b*_{n,j} = 4^j β_{n,j}`.
The hypothesis `j ≤ 2n` of the paper is not needed (see `exAJ_main_J77`). -/
theorem exAJ_transform (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (_hj : j ≤ 2 * n) :
    (exAJ_beta n j : ℚ) = (-1) ^ (n + 1) * n / (4 ^ j * (n + j)) *
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAI_h (m - 1) k ∧
    exAJ_bstar n j = (-1) ^ (n + 1) *
      ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
        ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k ∧
    exAJ_bstar n j = 4 ^ j * exAJ_beta n j :=
  ⟨exAJ_thermal n hn j, exAJ_magnetic n hn j, exAJ_bstar_eq n j⟩

/-- **J77: Theorem field:transform (Finite reconstruction of the global polynomials),
clauses (a), (b), (c), (e), (f)** (tex l.843-857). Let `n ≥ 1`.
(a) For every `j ≥ 0` (the paper: `0 ≤ j ≤ 2n`), the thermal transform
(field:thermal-transform) for `β_{n,j}`.
(b), (c) For every `j ≥ 0`, the magnetic transform (field:magnetic-transform) for `b*_{n,j}`,
an identity between integers ("division-free"), and `b*_{n,j} = 4^j β_{n,j}`.
(e) "To recover `B_n` exactly, it suffices to evaluate this array modulo `2^{12n}`, divide by
`4^j` with the corresponding precision loss, perform the integer binomial change of basis, and
use balanced residues modulo `2^{8n}`": for ANY integers `r_j ≡ b*_{n,j}` modulo `2^{12n}`
(`j ≤ 2n`), `4^j ∣ r_j` and
`[y^k] B_n = bal_{2^{8n}} (Σ_{j=0}^{2n} (r_j / 4^j) (-1)^k binom(j, k))` for every `k`.
(f) "The product polynomials then follow from the exact integer recursion
(field:product-recursion)": `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` in `ℤ[y]`, and any
integer polynomials satisfying these relations for all divisors of `n` have `n`th term `A_n`.
Clause (d) (joint automaticity of `b*`) is stage ExAN; its input is `exAJ_bstar_affSum`. -/
theorem exAJ_main_J77 (n : ℕ) (hn : 1 ≤ n) :
    (∀ j : ℕ, (exAJ_beta n j : ℚ) = (-1) ^ (n + 1) * n / (4 ^ j * (n + j)) *
      ∑ m ∈ Finset.Icc n (n + j), (Nat.choose (2 * (n + j)) (n + j - m) : ℚ) *
        ∑ k ∈ Finset.Icc n m, (Nat.choose k n : ℚ) * exAI_h (m - 1) k) ∧
    (∀ j : ℕ, exAJ_bstar n j = (-1) ^ (n + 1) *
        ∑ m ∈ Finset.Icc n (n + j), exAA_CMm (n + j) m *
          ∑ k ∈ Finset.Icc n m, (Nat.choose (k - 1) (n - 1) : ℤ) * exAI_a m k ∧
      exAJ_bstar n j = 4 ^ j * exAJ_beta n j) ∧
    (∀ r : ℕ → ℤ, (∀ j : ℕ, j ≤ 2 * n → r j ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)]) →
      (∀ j : ℕ, j ≤ 2 * n → (4 : ℤ) ^ j ∣ r j) ∧
      ∀ k : ℕ, (exAE_B n).coeff k = exAA_bal (2 ^ (8 * n))
        (∑ j ∈ Finset.range (2 * n + 1), r j / 4 ^ j * ((-1) ^ k * (Nat.choose j k : ℤ)))) ∧
    (n : ℤ[X]) * exAE_A n =
      exAE_B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAE_A m ^ (n / m) ∧
    ∀ A : ℕ → ℤ[X],
      (∀ m ∈ n.divisors, (m : ℤ[X]) * A m =
        exAE_B m - ∑ d ∈ m.properDivisors, (d : ℤ[X]) * A d ^ (m / d)) →
      A n = exAE_A n :=
  ⟨exAJ_thermal n hn, fun j ↦ ⟨exAJ_magnetic n hn j, exAJ_bstar_eq n j⟩,
    fun r hr ↦ ⟨(exAJ_recovery n hn r hr).1, (exAJ_recovery n hn r hr).2.2⟩,
    exAE_A_recursion n hn, fun A hA ↦ exAJ_A_determined A n hn hA⟩

/-- **J78: thermal orders** (tex l.859). "In particular, only thermal orders up to `3n` enter
the reconstruction of the `n`th moment polynomial." Let `n ≥ 1`.
(i) For ANY integer array `h` that agrees with `h_{m-1,k}` at the thermal orders `m ≤ 3n`
(i.e. `h_{i,k}`, `i < 3n`, `k ≤ i + 1`), the numerators of its thermal transform are
`(n + j) 4^j β_{n,j}` for `j ≤ 2n`, and `B_n = Σ_{j ≤ 2n} (T_j / (4^j (n+j))) (1 - y)^j` in
`ℚ[y]`.
(ii) For ANY integer array `a` that agrees with `a_{m,k}` for `k ≤ m ≤ 3n`, its magnetic transform
is `4^j β_{n,j} = b*_{n,j}` for `j ≤ 2n`, and `B_n = Σ_{j ≤ 2n} (T_j / 4^j) (1 - y)^j` in `ℤ[y]`
(exact divisions). The remaining sentences of tex l.859 are not assertions of this stage. -/
theorem exAJ_main_J78 (n : ℕ) (hn : 1 ≤ n) :
    (∀ h : ℕ → ℕ → ℤ, (∀ i k : ℕ, i < 3 * n → k ≤ i + 1 → h i k = exAI_h i k) →
      (∀ j : ℕ, j ≤ 2 * n →
        ((n + j : ℕ) : ℤ) * (4 ^ j * exAJ_beta n j) = exAJ_thermT h n j) ∧
      (exAE_B n).map (Int.castRingHom ℚ) = ∑ j ∈ Finset.range (2 * n + 1),
        C ((exAJ_thermT h n j : ℚ) / (4 ^ j * (n + j))) * (1 - X) ^ j) ∧
    (∀ a : ℕ → ℕ → ℤ, (∀ m k : ℕ, m ≤ 3 * n → k ≤ m → a m k = exAI_a m k) →
      (∀ j : ℕ, j ≤ 2 * n → 4 ^ j * exAJ_beta n j = exAJ_magT a n j) ∧
      exAE_B n = ∑ j ∈ Finset.range (2 * n + 1),
        C (exAJ_magT a n j / 4 ^ j) * (1 - X) ^ j) :=
  ⟨fun h hh ↦ ⟨exAJ_orders_thermal n hn h hh, exAJ_B_of_thermT n hn h hh⟩,
    fun a ha ↦ ⟨fun j hj ↦ by rw [← exAJ_bstar_eq, exAJ_orders_magnetic n hn a ha j hj],
      exAJ_B_of_magT n hn a ha⟩⟩

/-- **J79: the proof of Theorem field:transform** (tex l.862-866). Let `n ≥ 1`.
(i) "Using `d = (1 - y)/4`, relation (field:moment-vanishing) is
`d^n B_n(1 - 4d) = (-1)^{n+1} n [s^n] Φ(v(d), 1 + s)`, `v = d (1 + v)²`": an identity of power
series in `d` over `ℚ`, with `v(d) = exAA_catR ℚ` and `[s^n] Φ(v, 1 + s) = exAI_PhiShift n`;
(ii) `v = d (1 + v)²`;
(iii) "Lagrange inversion gives `[d^M] v(d)^m = C_{M,m}`" (proved in stage ExAA);
(iv) "extract `[d^{n+j}]`": for every `j`,
`b*_{n,j} = (-1)^{n+1} n Σ_{m ≤ n+j} C_{n+j,m} Σ_{k ≤ m} binom(k, n) φ_{m,k}`,
`φ_{m,k} = [v^m q^k] Φ`;
(v) "use `n binom(k, n) = k binom(k-1, n-1)`".
The affine form of the index constraints is `exAJ_main_J79_affine`. -/
theorem exAJ_main_J79 (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.X : ℚ⟦X⟧) ^ n *
        PowerSeries.map (Int.castRingHom ℚ) (((exAE_B n).comp (1 - 4 * X) : ℤ[X]) : ℤ⟦X⟧) =
      PowerSeries.C ((-1 : ℚ) ^ (n + 1) * n) * (exAI_PhiShift n).subst (exAA_catR ℚ) ∧
    exAA_catR ℚ = PowerSeries.X * (1 + exAA_catR ℚ) ^ 2 ∧
    (∀ M m : ℕ, PowerSeries.coeff M (exAA_catR ℚ ^ m) = (exAA_CMm M m : ℚ)) ∧
    (∀ j : ℕ, (exAJ_bstar n j : ℚ) = (-1) ^ (n + 1) * n *
      ∑ m ∈ Finset.range (n + j + 1), (exAA_CMm (n + j) m : ℚ) *
        ∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ) *
          MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi) ∧
    ∀ k : ℕ, n * Nat.choose k n = k * Nat.choose (k - 1) (n - 1) :=
  ⟨exAJ_shift_identity n hn, exAA_catR_eq ℚ, exAA_catR_coeff_pow ℚ, exAJ_bstar_phi n hn,
    fun k ↦ exAA_choose_absorb n k hn⟩

/-- **J79, last sentences: the affine form of the magnetic transform** (tex l.867). "`C_{M,m}`
is a difference of [the binomial array's] affine pullbacks. The constraints on the summation
indices `m, k` are affine, with both bounded by `n + j`." For every commutative ring `R` (for
the residues modulo `2^p`: `R = ZMod (2^p)`):
(i) for ALL `(n, j) ∈ ℕ²`, the array `b*` "extended by zero at `n = 0` and `j > 2n`"
(`exAJ_bstarExt`, tex l.855; it equals `b*_{n,j}` for all `n ≥ 1` and all `j`) is
`(-1)^{n+1}` times the difference of two bounded affine sums (`exAD_affSum`) over the affine
relations `exAJ_relA` (`1 ≤ n ≤ k ≤ m ≤ n + j`) and `exAJ_relB` (the same with
`m + 1 ≤ n + j`) of products of the binomial array at two pairs of affine arguments and of the
array `a_{m,k}`;
(ii) on both relations the summed indices satisfy `m, k ≤ 1 + n + j`;
(iii) on both relations all affine arguments lie in `[0, 2 (1 + n + j)]`.
This is the input of the multi-input affine summation argument of stage ExAN (clause (d)
of Theorem field:transform); no automaton is constructed here. -/
theorem exAJ_main_J79_affine (R : Type*) [CommRing R] :
    (∀ nj : Fin 2 → ℕ, ((exAJ_bstarExt (nj 0) (nj 1) : ℤ) : R) = (-1) ^ (nj 0 + 1) *
      (exAD_affSum exAJ_relA
          (fun z ↦ ∏ i : Fin 3, exAJ_G R i fun t ↦ cubAM_formEval (exAJ_formA i t) z) nj -
        exAD_affSum exAJ_relB
          (fun z ↦ ∏ i : Fin 3, exAJ_G R i fun t ↦ cubAM_formEval (exAJ_formB i t) z) nj)) ∧
    (∀ n x : Fin 2 → ℕ, (cubAM_Holds exAJ_relA (Fin.append n x) ↔
        1 ≤ n 0 ∧ n 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ n 0 + n 1) ∧
      (cubAM_Holds exAJ_relB (Fin.append n x) ↔
        1 ≤ n 0 ∧ n 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + 1 ≤ n 0 + n 1)) ∧
    (∀ n x : Fin 2 → ℕ, (cubAM_Holds exAJ_relA (Fin.append n x) ∨
        cubAM_Holds exAJ_relB (Fin.append n x)) → ∀ i, x i ≤ 1 * (1 + ∑ j, n j)) ∧
    (∀ n x : Fin 2 → ℕ, cubAM_Holds exAJ_relA (Fin.append n x) → ∀ (i : Fin 3) (t : Fin 2),
      0 ≤ cubAM_formEval (exAJ_formA i t) (Fin.append n x) ∧
        cubAM_formEval (exAJ_formA i t) (Fin.append n x) ≤ 2 * (1 + ∑ i, (n i : ℤ))) ∧
    ∀ n x : Fin 2 → ℕ, cubAM_Holds exAJ_relB (Fin.append n x) → ∀ (i : Fin 3) (t : Fin 2),
      0 ≤ cubAM_formEval (exAJ_formB i t) (Fin.append n x) ∧
        cubAM_formEval (exAJ_formB i t) (Fin.append n x) ≤ 2 * (1 + ∑ i, (n i : ℤ)) := by
  refine ⟨exAJ_bstar_affSum R, fun n x ↦ ?_, fun n x h ↦ ?_, exAJ_formA_bound, exAJ_formB_bound⟩
  · obtain ⟨a0, a1, a2, a3⟩ := exAJ_append_apply n x
    rw [exAJ_holds_relA, exAJ_holds_relB, a0, a1, a2, a3]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rcases h with h | h
    · exact exAJ_relA_bound n x h
    · exact exAJ_relB_bound n x h

/-- **J107: exact modular reconstruction** (tex l.3943). Let `n ≥ 1`.
(i) "`b*_{n,j}` is divisible by `4^j`";
(ii) "at precision `2^{12n}`, division by this power retains at least `8n` bits, since
`j ≤ 2n`": if `r ≡ b*_{n,j}` modulo `2^{12n}` and `j ≤ 2n`, then `4^j ∣ r` and
`r / 4^j ≡ β_{n,j}` modulo `2^{8n}`;
(iii) "convert from the `(1 - y)` basis to the ordinary monomial basis by integer binomial
sums": `[y^k] B_n = Σ_{j ≤ 2n} β_{n,j} (-1)^k binom(j, k)`;
(iv) "use (field:B-height-proof) with the balanced-residue rule": `2 |[y^k] B_n| < 2^{8n}`, and
for ANY integer array `a ≡ a_{m,k}` modulo `2^{12n}` (`k ≤ m ≤ 3n`) the evaluator `exAJ_recover`
applied to the magnetic transform of `a` outputs `[y^k] B_n`;
(v) "Formula (field:thermal-transform) is a second independent transform: precision
`12n + ⌈log₂(3n)⌉` suffices for the `h` inputs to account for the additional denominator `n + j`
(divide its two-primary part and invert the odd part)": for ANY integer array
`h ≡ h_{m-1,k}` modulo `2^{12n + ⌈log₂(3n)⌉}` (`k ≤ m ≤ 3n`) and `j ≤ 2n`, the numerator `T_j` of
its thermal transform is divisible by `2^{2j + v₂(n+j)}`, `β_{n,j}` is
`o_j⁻¹ (T_j / 2^{2j + v₂(n+j)})` in `ZMod (2^{8n})` with `o_j` the odd part of `n + j`, and the
balanced residue of the binomial sums of these residues is `[y^k] B_n`. -/
theorem exAJ_main_J107 (n : ℕ) (hn : 1 ≤ n) :
    (∀ j : ℕ, (4 : ℤ) ^ j ∣ exAJ_bstar n j) ∧
    (∀ (j : ℕ) (r : ℤ), j ≤ 2 * n → r ≡ exAJ_bstar n j [ZMOD 2 ^ (12 * n)] →
      (4 : ℤ) ^ j ∣ r ∧ r / 4 ^ j ≡ exAJ_beta n j [ZMOD 2 ^ (8 * n)]) ∧
    (∀ k : ℕ, (exAE_B n).coeff k = ∑ j ∈ Finset.range (2 * n + 1),
      exAJ_beta n j * ((-1) ^ k * (Nat.choose j k : ℤ))) ∧
    (∀ k : ℕ, 2 * |(exAE_B n).coeff k| < 2 ^ (8 * n)) ∧
    (∀ a : ℕ → ℕ → ℤ,
      (∀ m k : ℕ, m ≤ 3 * n → k ≤ m → a m k ≡ exAI_a m k [ZMOD 2 ^ (12 * n)]) →
      ∀ k : ℕ, exAJ_recover n (exAJ_magT a n) k = (exAE_B n).coeff k) ∧
    ∀ h : ℕ → ℕ → ℤ,
      (∀ i k : ℕ, i < 3 * n → k ≤ i + 1 →
        h i k ≡ exAI_h i k [ZMOD 2 ^ (12 * n + Nat.clog 2 (3 * n))]) →
      (∀ j : ℕ, j ≤ 2 * n →
        (2 : ℤ) ^ (2 * j + padicValNat 2 (n + j)) ∣ exAJ_thermT h n j ∧
        (exAJ_beta n j : ZMod (2 ^ (8 * n))) =
          (((n + j) / 2 ^ padicValNat 2 (n + j) : ℕ) : ZMod (2 ^ (8 * n)))⁻¹ *
            ((exAJ_thermT h n j / 2 ^ (2 * j + padicValNat 2 (n + j)) : ℤ) :
              ZMod (2 ^ (8 * n)))) ∧
      ∀ k : ℕ, (exAE_B n).coeff k = exAA_bal (2 ^ (8 * n))
        (((∑ j ∈ Finset.range (2 * n + 1), exAJ_thermalBeta n h j *
          ((-1) ^ k * (Nat.choose j k : ZMod (2 ^ (8 * n))))).val : ℕ) : ℤ) :=
  ⟨exAJ_four_pow_dvd_bstar n, fun j r hj hr ↦ exAJ_recovery_div n j hj r hr, exAJ_B_coeff n hn,
    exAJ_two_mul_coeff_lt n hn, fun a ha k ↦ exAJ_recovery_magnetic n hn a ha k,
    fun h hh ↦ ⟨fun j hj ↦ ⟨(exAJ_thermal_precision n hn h hh j hj).1,
      (exAJ_thermal_precision n hn h hh j hj).2.2⟩, exAJ_thermal_recovery n hn h hh⟩⟩

/-- **J110: the exact modular evaluator of the product polynomials** (tex l.3957). Let
`n ≥ 1`.
(i) "In an integer polynomial ring, `X ≡ Y (mod 2^p)`, `p ≥ 1`, implies
`X^r ≡ Y^r (mod 2^{p+v₂(r)})`" (stage ExAA).
(ii) "For the `n`th product coefficient modulo `2^p` it suffices to compute
`B_m mod 2^{p+v₂(m)}` for `m ∣ n` and apply the recursion in increasing divisor order. At each
step divide the numerator by the known two-primary part of the divisor and invert its odd
part": for every `p ≥ 1` and ANY integer polynomials `B'_m` with `B'_m ≡ B_m` modulo
`2^{p+v₂(m)}` (`m ∣ n`), the explicit evaluator `exAJ_Aeval p B'` has a numerator divisible by
`2^{v₂(n)}` at `n` (exact division) and outputs `A_n` modulo `2^p`.
(iii) The evaluator at `n` only reads the inputs `B'_m`, `m ∣ n`, and (iv) it is one step of the
recursion applied to the previously computed values.
(v) At precision `p = 8n` the balanced residues of the output are the coefficients of `A_n`.
"This is an exact modular evaluator, not a claim of joint automaticity of the
product-coefficient array." -/
theorem exAJ_main_J110 (n : ℕ) (hn : 1 ≤ n) :
    (∀ (p r : ℕ) (x y : ℤ[X]), 1 ≤ p → (2 : ℤ[X]) ^ p ∣ x - y →
      (2 : ℤ[X]) ^ (p + padicValNat 2 r) ∣ x ^ r - y ^ r) ∧
    (∀ (p : ℕ) (B : ℕ → ℤ[X]), 1 ≤ p →
      (∀ m ∈ n.divisors,
        (B m).map (Int.castRingHom (ZMod (2 ^ (p + padicValNat 2 m)))) =
          (exAE_B m).map (Int.castRingHom (ZMod (2 ^ (p + padicValNat 2 m))))) →
      (2 : ℤ[X]) ^ padicValNat 2 n ∣ exAJ_Anum B (exAJ_Aeval p B) n ∧
      (exAJ_Aeval p B n).map (Int.castRingHom (ZMod (2 ^ p))) =
        (exAE_A n).map (Int.castRingHom (ZMod (2 ^ p)))) ∧
    (∀ (p : ℕ) (B B' : ℕ → ℤ[X]), (∀ m ∈ n.divisors, B m = B' m) →
      exAJ_Aeval p B n = exAJ_Aeval p B' n) ∧
    (∀ (p : ℕ) (B : ℕ → ℤ[X]), exAJ_Aeval p B n =
      C ((((((n / 2 ^ padicValNat 2 n : ℕ) : ZMod (2 ^ p))⁻¹).val : ℕ) : ℤ)) *
        exAJ_divCoeff (B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAJ_Aeval p B m ^ (n / m))
          (2 ^ padicValNat 2 n)) ∧
    ∀ B : ℕ → ℤ[X],
      (∀ m ∈ n.divisors,
        (B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m)))) =
          (exAE_B m).map (Int.castRingHom (ZMod (2 ^ (8 * n + padicValNat 2 m))))) →
      ∀ k : ℕ, (exAE_A n).coeff k =
        exAA_bal (2 ^ (8 * n)) ((exAJ_Aeval (8 * n) B n).coeff k) :=
  ⟨fun p r x y hp h ↦ exAA_two_adic_pow x y p r hp h,
    fun p B hp hB ↦ exAJ_A_evaluator p hp B n hn hB,
    fun p B B' h ↦ exAJ_Aeval_congr p B B' n hn h,
    fun p B ↦ exAJ_Aeval_eq p B n,
    fun B hB k ↦ exAJ_A_recover n hn B hB k⟩

end Ising3D
