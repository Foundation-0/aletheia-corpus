import Ising.PaperII.MagneticField.Transforms.PhiMain
import Ising.PaperII.MagneticField.ModularRecovery.Main
import Ising.PaperII.MagneticField.AnalyticDomain.Main
import Ising.PaperII.MagneticField.CartierSystems.Main
import Ising.PaperII.MagneticField.Activity.NegMain

/-!
# Stage ExAQ (capstone): the joint arithmetic in temperature and field, one statement each

`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"), section 4.3 (tex 760-880). Each of the three theorems of
that section is stated here ONCE; their clauses are proved in different stages and are
assembled here.

* `exAQ_field_local_auto`: the joint arithmetic structure, field:local-auto (tex 788-794,
  inventory J66): (a) stage ExAI, (b) stage ExAN (through ExAL, ExAM, ExAD), (c), (d) stage
  ExAK;
* `exAQ_field_transform`: the finite reconstruction of the global polynomials, field:transform
  (tex 843-857, inventory J77): (a), (b), (c), (e), (f) stage ExAJ, (d) stage ExAN;
* `exAQ_field_affine_dichotomy`: the affine-coordinate criterion, field:affine-dichotomy
  (tex 872-878, inventory J81): the negative half and the positive half for even `a` are the
  second run of stage ExAO; the remaining case (`a` odd, `c` even) follows from the automaticity
  of the columns `n ↦ β_{n,j} mod 2^p` proved in stage ExAN (`exAN_beta_col_isAuto`).

Dictionary. `P_L(v, q) = exAI_P L` (variable `0 = v`, variable `1 = q`), `Φ = exAI_Phi`
(coefficientwise limit of `N⁻¹ log P_L`, `exAI_stab`), `h_{i,k} = exAI_h i k`,
`a_{m,k} = exAI_a m k` (integer arrays; the paper writes `h_{m-1,k}`), `B_n = exAE_B n`,
`β_{n,j} = exAJ_beta n j`, `b*_{n,j} = exAJ_bstar n j`, `C_{M,m} = exAA_CMm M m`,
`A_n = exAE_A n`, `bal_m(r) = exAA_bal m r`. Two-index arrays are functions
`(Fin 2 → ℕ) → ZMod (2^p)`; index `0` is the first index of the paper. An array is jointly
2-automatic (`cubAL_IsAuto`) when its binary kernel
`{n ↦ f(2^e n + r) : e ≥ 0, 0 ≤ r_i < 2^e}` (`cubAL_kernel`) is finite (Definition
mod:def-kernel). "Effectively constructible finite joint binary kernel" is stated in the
effective form of the campaign: an explicit finite system reading the paired binary digits of
the two indices, least significant first (`cubAL_StateSys 2`), whose state set depends on `p`
only, which outputs the array for every common word length containing both binary expansions
(`cubAL_Gen`), is invariant under zero-digit padding (`cubAL_PadInv`) and has an explicit bound
on its number of states; finiteness of the kernel and the bound on its size follow.

Nothing is instantiated at a concrete `p`; no entry of an array is evaluated.
-/

open Filter Topology Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The affine-coordinate criterion: the remaining cases -/

/-- The affine-coordinate criterion (a) for all integers `a, c` (tex 872-876), in the form of
the stage plan: for `p ≥ 1` the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p`, with the row
`n = 0` equal to zero, is jointly 2-automatic if and only if `c` is even. The reduction of
stage ExAO (`exAO_affine_dichotomy_of_beta`) applied to the automaticity of the columns
`n ↦ β_{n,j} mod 2^p` of stage ExAN (`exAN_beta_col_isAuto`). -/
theorem exAQ_affine_dichotomy_full (p : ℕ) (hp : 1 ≤ p) (a c : ℤ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c :=
  exAO_affine_dichotomy_of_beta p hp (fun j _ ↦ exAN_beta_col_isAuto p j) a c

/-- The affine-coordinate criterion (a) on the range `n ≥ 1` of the paper: for `p ≥ 1` and all
integers `a, c`, the array `(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p` is jointly 2-automatic if
and only if `c` is even. -/
theorem exAQ_affine_dichotomy_succ (p : ℕ) (hp : 1 ≤ p) (a c : ℤ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
      Even c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ exAO_shift_isAuto _ ((exAQ_affine_dichotomy_full p hp a c).2 hc)⟩
  by_contra hc
  exact exAO_affine_not_auto_succ a c (Int.not_even_iff_odd.1 hc) p hp h

/-- The affine-coordinate criterion (b) for an integer `t` (tex 876-877), in the form of the
stage plan: for every `p` the sequence `n ↦ B_n(t) mod 2^p` (with the term `n = 0` equal to
zero) is automatic. -/
theorem exAQ_specialization (p : ℕ) (t : ℤ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) :=
  exAO_specialization_of_beta p (fun j _ ↦ exAN_beta_col_isAuto p j) t

/-- The affine-coordinate criterion (b) on the range `n ≥ 1` of the paper: for every integer
`t` and every `p`, the sequence `n ↦ B_{n+1}(t) mod 2^p` is automatic. -/
theorem exAQ_specialization_succ (p : ℕ) (t : ℤ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B (n + 1)) : ℤ) : ZMod (2 ^ p))) := by
  have h0 : cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C t + C 0 * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
    rcases Int.even_or_odd t with ht | ht
    · exact exAO_affine_auto_even t 0 ht Even.zero p
    · exact exAO_affine_auto_of_beta p (fun j _ ↦ exAN_beta_col_isAuto p j) t 0 ht Even.zero
  have hrow := exAO_row_isAuto _ (exAO_shift_isAuto _ h0)
  have heq : (fun n : ℕ ↦ ((((exAE_B (![![n, 0] 0 + 1, ![n, 0] 1] 0)).comp
      (C t + C 0 * X)).coeff (![![n, 0] 0 + 1, ![n, 0] 1] 1) : ℤ) : ZMod (2 ^ p))) =
      fun n : ℕ ↦ ((aeval t (exAE_B (n + 1)) : ℤ) : ZMod (2 ^ p)) := by
    funext n
    have hC : (C t + C 0 * X : ℤ[X]) = C t := by
      rw [C_0, zero_mul, add_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hC, comp_C, coeff_C_zero,
      coe_aeval_eq_eval]
  rw [heq] at hrow
  exact hrow

/-- "Given `t mod 2^p`" (tex 877): the residue modulo `2^p` of the value of an integer
polynomial at a 2-adic integer `t` depends only on the residue of `t` modulo `2^p`; it is the
residue of the value at any integer `t₀ ≡ t`. -/
theorem exAQ_padic_residue (p : ℕ) (t : ℤ_[2]) (t₀ : ℤ)
    (h : PadicInt.toZModPow p t = (t₀ : ZMod (2 ^ p))) (P : ℤ[X]) :
    PadicInt.toZModPow p (aeval t P) = ((aeval t₀ P : ℤ) : ZMod (2 ^ p)) := by
  have e1 : (PadicInt.toZModPow p).comp (algebraMap ℤ ℤ_[2]) =
      Int.castRingHom (ZMod (2 ^ p)) := RingHom.ext_int _ _
  have e2 : (Int.castRingHom (ZMod (2 ^ p))).comp (algebraMap ℤ ℤ) =
      Int.castRingHom (ZMod (2 ^ p)) := RingHom.ext_int _ _
  have h2 : ((aeval t₀ P : ℤ) : ZMod (2 ^ p)) =
      Int.castRingHom (ZMod (2 ^ p)) (aeval t₀ P) := rfl
  rw [h2, aeval_def, aeval_def, hom_eval₂, hom_eval₂, e1, e2, h]
  rfl

/-- The affine-coordinate criterion (b) as printed (tex 876-877): "every fixed 2-adic
specialization `n ↦ B_n(t) mod 2^p` is automatic", for every 2-adic integer `t`, every `p`,
on the range `n ≥ 1` of the paper. -/
theorem exAQ_specialization_padic (p : ℕ) (t : ℤ_[2]) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      PadicInt.toZModPow p (aeval t (exAE_B (n + 1)))) := by
  obtain ⟨t₀, ht₀⟩ := ZMod.intCast_surjective (PadicInt.toZModPow p t)
  have heq : (fun n : ℕ ↦ PadicInt.toZModPow p (aeval t (exAE_B (n + 1)))) =
      fun n : ℕ ↦ ((aeval t₀ (exAE_B (n + 1)) : ℤ) : ZMod (2 ^ p)) :=
    funext fun n ↦ exAQ_padic_residue p t t₀ ht₀.symm (exAE_B (n + 1))
  rw [heq]
  exact exAQ_specialization_succ p t₀

/-! ### The three theorems -/

/-- **Joint arithmetic structure, field:local-auto** (tex 788-794, inventory J66), all
clauses.

* **(a)** "The arrays in (field:ht-coefficients) have integer coefficients": the coefficient
  of `v^i q^k` of `∂_v Φ` is the integer `h_{i,k} = exAI_h i k` (the paper's `h_{m-1,k}` with
  `i = m - 1`), and the coefficient of `v^m q^k` of `q ∂_q Φ` is the integer
  `a_{m,k} = exAI_a m k`;
* **(b)** "For every fixed `p ≥ 1`, both arrays have effectively constructible finite joint
  binary kernels modulo `2^p`. The states read the paired binary digits of the two indices and
  are independent of the subsequently requested indices": for every `p` (the case `p = 0` is
  trivial), for the array `(i, k) ↦ h_{i,k} mod 2^p` and for the array
  `(m, k) ↦ a_{m,k} mod 2^p`, the explicit finite system (`exAN_hSys p`, `exAN_aSys p`; state
  sets `exAN_hState p`, `exAN_aState p` depending on `p` only) produces the array, is
  padding-invariant and has at most `exAN_hBound p`, `exAN_aBound p` states; hence the array is
  jointly 2-automatic, with at most that many kernel elements;
* **(c)** "the limit (field:local-phi) is locally uniform on `|v| < 1/512`, `|q| < 2`": on this
  polydisc (`exAK_D`), for every torus `L ≥ 3` the function `exAK_logPa L` is the holomorphic
  logarithm of `P_L(v, q)` that vanishes at `v = 0`; the series `Φ(v, q)` converges, with sum
  `exAK_Phia`; and `N⁻¹ log P_L → Φ` locally uniformly (tori indexed by `L = n + 3`);
* **(d)** "`|h_{m-1,k}| < 2^{10m}`", for every `m ≥ 1` and every `k`.

Clause (a) is `exAI_integral`, `exAI_arrays_q0`; (b) is `exAN_local_auto`; (c) is
`exAK_local_uniform`, `exAK_zero_free_torus`; (d) is `exAK_h_bound`. -/
theorem exAQ_field_local_auto :
    ((∀ i k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 k)
        (MvPowerSeries.pderiv 0 exAI_Phi) = ((exAI_h i k : ℤ) : ℚ)) ∧
      ∀ m k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
        (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 exAI_Phi) = ((exAI_a m k : ℤ) : ℚ)) ∧
    (∀ p : ℕ,
      ((∀ n : Fin 2 → ℕ, exAN_hArr p n = ((exAI_h (n 0) (n 1) : ℤ) : ZMod (2 ^ p))) ∧
        cubAL_Gen (exAN_hSys p) (exAN_hInit p) (exAN_hArr p) ∧ cubAL_PadInv (exAN_hSys p) ∧
        Nat.card (exAN_hState p) ≤ exAN_hBound p ∧ cubAL_IsAuto (exAN_hArr p) ∧
        (cubAL_kernel (exAN_hArr p)).ncard ≤ exAN_hBound p) ∧
      ((∀ n : Fin 2 → ℕ, exAN_aArr p n = ((exAI_a (n 0) (n 1) : ℤ) : ZMod (2 ^ p))) ∧
        cubAL_Gen (exAN_aSys p) (exAN_aInit p) (exAN_aArr p) ∧ cubAL_PadInv (exAN_aSys p) ∧
        Nat.card (exAN_aState p) ≤ exAN_aBound p ∧ cubAL_IsAuto (exAN_aArr p) ∧
        (cubAL_kernel (exAN_aArr p)).ncard ≤ exAN_aBound p)) ∧
    ((∀ z : ℂ × ℂ, z ∈ exAK_D ↔ ‖z.1‖ < 1 / 512 ∧ ‖z.2‖ < 2) ∧
      (∀ (L : ℕ) [NeZero L], 3 ≤ L →
        (∀ q : ℂ, exAK_logPa L (0, q) = 0) ∧ AnalyticOnNhd ℂ (exAK_logPa L) exAK_D ∧
        ∀ z ∈ exAK_D,
          Complex.exp (exAK_logPa L z) = MvPolynomial.aeval ![z.1, z.2] (exAI_P L)) ∧
      (∀ z ∈ exAK_D, HasSum (fun e : ℕ × ℕ ↦
        ((MvPowerSeries.coeff (Finsupp.single 0 e.1 + Finsupp.single 1 e.2)
          exAI_Phi : ℚ) : ℂ) * z.1 ^ e.1 * z.2 ^ e.2) (exAK_Phia z)) ∧
      TendstoLocallyUniformlyOn
        (fun (n : ℕ) (z : ℂ × ℂ) ↦ exAK_logPa (n + 3) z / ((n + 3 : ℕ) : ℂ) ^ 3)
        exAK_Phia atTop exAK_D) ∧
    ∀ m k : ℕ, 1 ≤ m → |exAI_h (m - 1) k| < 2 ^ (10 * m) := by
  refine ⟨⟨fun i k ↦ ?_, fun m k ↦ ?_⟩, fun p ↦ ⟨⟨fun _ ↦ rfl, (exAN_local_auto p).1⟩,
    fun _ ↦ rfl, (exAN_local_auto p).2⟩, ⟨fun _ ↦ Iff.rfl, fun L _ hL ↦ ?_,
    exAK_local_uniform.2.1, exAK_local_uniform.2.2.1⟩, fun m k hm ↦ (exAK_h_bound m k hm).2.2.2⟩
  · rw [exAI_h_cast, exAI_hQ_eq_coeff_pderiv]
  · rw [exAI_a_cast, exAI_aQ_eq_coeff_pderiv]
  · obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := exAK_zero_free_torus L (by omega)
    refine ⟨h5, h7, fun z hz ↦ (h6 z (hz.1.trans (by norm_num)) hz.2.le).2⟩

/-- **Finite reconstruction of the global polynomials, field:transform** (tex 843-857,
inventory J77), all clauses, with the notation of tex 832-841.

For every `n ≥ 1`:

* **(notation)** `B_n(y) = Σ_{j=0}^{2n} β_{n,j} (1 - y)^j` and
  `b*_{n,j} = [d^j] B_n(1 - 4d)`;
* **(a)** (field:thermal-transform)
  `β_{n,j} = ((-1)^{n+1} n / (4^j (n+j))) Σ_{m=n}^{n+j} binom(2(n+j), n+j-m)
  Σ_{k=n}^{m} binom(k, n) h_{m-1,k}`;
* **(b)** (field:magnetic-transform)
  `b*_{n,j} = (-1)^{n+1} Σ_{m=n}^{n+j} C_{n+j,m} Σ_{k=n}^{m} binom(k-1, n-1) a_{m,k}`;
* **(c)** "the second transform is division-free": (b) is an identity between integers, and
  `b*_{n,j} = 4^j β_{n,j}`;
* **(e)** "to recover `B_n` exactly, it suffices to evaluate this array modulo `2^{12n}`,
  divide by `4^j` with the corresponding precision loss, perform the integer binomial change of
  basis, and use balanced residues modulo `2^{8n}`": for ANY integers `r_j ≡ b*_{n,j}` modulo
  `2^{12n}` (`0 ≤ j ≤ 2n`), `4^j` divides `r_j` and
  `[y^k] B_n = bal_{2^{8n}}(Σ_{j=0}^{2n} (r_j/4^j) (-1)^k binom(j, k))` for every `k`;
* **(f)** "the product polynomials then follow from the exact integer recursion
  (field:product-recursion)": `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` in `ℤ[y]`, and any
  integer polynomials satisfying these relations at all divisors of `n` have `n`-th term `A_n`.

The paper states (a), (b) for `0 ≤ j ≤ 2n`; they hold for every `j ≥ 0` (both sides vanish for
`j > 2n`) and are stated so. Moreover:

* **(kernel)** `C_{M,m} = binom(2M-1, M-m) - binom(2M-1, M-m-1)` for `m ≤ M`, "binomial
  coefficients outside their natural range are zero" (the second one when `m = M`);
* **(d)** "the array `b*_{n,j}` (extended by zero at `n = 0` and `j > 2n`) has an effectively
  constructible finite joint binary kernel modulo every fixed `2^p`": for every `p`, the
  explicit finite system `exAN_bstarSys p` (state set `exAN_bstarState p`, depending on `p`
  only) produces the extended array of residues `exAN_bstarArr p`, is padding-invariant and has
  at most `exAN_bstarBound p` states; hence the array is jointly 2-automatic, with at most that
  many kernel elements.

Clauses (a), (b), (c), (e), (f) are `exAJ_main_J77`, `exAJ_main_J76` (stage ExAJ); clause (d)
is `exAN_main_J77d` (stage ExAN). -/
theorem exAQ_field_transform :
    (∀ n : ℕ, 1 ≤ n →
      (exAE_B n = ∑ j ∈ Finset.range (2 * n + 1), C (exAJ_beta n j) * (1 - X) ^ j ∧
        ∀ j : ℕ, exAJ_bstar n j = ((exAE_B n).comp (1 - 4 * X)).coeff j) ∧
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
          (∑ j ∈ Finset.range (2 * n + 1),
            r j / 4 ^ j * ((-1) ^ k * (Nat.choose j k : ℤ)))) ∧
      ((n : ℤ[X]) * exAE_A n =
          exAE_B n - ∑ m ∈ n.properDivisors, (m : ℤ[X]) * exAE_A m ^ (n / m) ∧
        ∀ A : ℕ → ℤ[X],
          (∀ m ∈ n.divisors, (m : ℤ[X]) * A m =
            exAE_B m - ∑ d ∈ m.properDivisors, (d : ℤ[X]) * A d ^ (m / d)) →
          A n = exAE_A n)) ∧
    (∀ M m : ℕ, m ≤ M → exAA_CMm M m = (Nat.choose (2 * M - 1) (M - m) : ℤ) -
      if m < M then (Nat.choose (2 * M - 1) (M - m - 1) : ℤ) else 0) ∧
    ∀ p : ℕ,
      (∀ nj : Fin 2 → ℕ, exAN_bstarArr p nj =
        if nj 0 = 0 ∨ 2 * nj 0 < nj 1 then 0
        else ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) ∧
      cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p) (exAN_bstarArr p) ∧
      cubAL_PadInv (exAN_bstarSys p) ∧ Nat.card (exAN_bstarState p) ≤ exAN_bstarBound p ∧
      cubAL_IsAuto (exAN_bstarArr p) ∧
      (cubAL_kernel (exAN_bstarArr p)).ncard ≤ exAN_bstarBound p := by
  refine ⟨fun n hn ↦ ?_, exAJ_main_J76.2.2.2, exAN_main_J77d⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := exAJ_main_J77 n hn
  exact ⟨⟨exAJ_B_expansion n hn, fun _ ↦ rfl⟩, h1, h2, h3, h4, h5⟩

/-- **Affine-coordinate criterion, field:affine-dichotomy** (tex 872-878, inventory J81).
"For fixed integers `a, c` and `p ≥ 1`, the array `(n, j) ↦ [X^j] B_n(a + cX) (mod 2^p)` is
jointly 2-automatic if and only if `c` is even. Here `X` is a formal coordinate, and `c = 0` is
included. In particular, every fixed 2-adic specialization `n ↦ B_n(t) mod 2^p` is automatic,
given `t mod 2^p`."

Let `p ≥ 1`.

* **(a)** for all integers `a, c`: the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` on the range
  `n ≥ 1` of the paper (written with `B_{n+1}`) is jointly 2-automatic if and only if `c` is
  even; the same holds for the array extended by the zero row at `n = 0` (the form of the stage
  plan; `exAE_B 0 = 0` is a convention, the paper uses `n ≥ 1` only);
* **(b)** for every integer `t`, the sequence `n ↦ B_n(t) mod 2^p` is automatic (on `n ≥ 1`,
  and extended by zero at `n = 0`); for every 2-adic integer `t`, the residue `B_n(t) mod 2^p`
  is that of `B_n(t₀)` for any integer `t₀ ≡ t` modulo `2^p` ("given `t mod 2^p`"), and the
  sequence `n ↦ B_n(t) mod 2^p` is automatic.

Clause (b) holds for `p = 0` as well; in (a) the hypothesis `p ≥ 1` is needed (modulo `1`
every array is constant). The direction "only if" and the case of even `a` are the second run
of stage ExAO (`exAO_affine_not_auto`, `exAO_affine_auto_even`); the case `a` odd, `c` even is
`exAO_affine_auto_of_beta` applied to `exAN_beta_col_isAuto` (Theorem field:transform at
precision `p + 2j`, followed by the exact division by `4^j`, tex 4139). -/
theorem exAQ_field_affine_dichotomy (p : ℕ) (hp : 1 ≤ p) :
    ((∀ a c : ℤ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
        Even c) ∧
      ∀ a c : ℤ, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
        ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
        Even c) ∧
    (∀ t : ℤ,
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
        ((aeval t (exAE_B (n + 1)) : ℤ) : ZMod (2 ^ p))) ∧
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)))) ∧
    (∀ (t : ℤ_[2]) (t₀ : ℤ), PadicInt.toZModPow p t = (t₀ : ZMod (2 ^ p)) → ∀ n : ℕ,
      PadicInt.toZModPow p (aeval t (exAE_B n)) =
        ((aeval t₀ (exAE_B n) : ℤ) : ZMod (2 ^ p))) ∧
    ∀ t : ℤ_[2], cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      PadicInt.toZModPow p (aeval t (exAE_B (n + 1)))) :=
  ⟨⟨exAQ_affine_dichotomy_succ p hp, exAQ_affine_dichotomy_full p hp⟩,
    fun t ↦ ⟨exAQ_specialization_succ p t, exAQ_specialization p t⟩,
    fun t t₀ h n ↦ exAQ_padic_residue p t t₀ h (exAE_B n), exAQ_specialization_padic p⟩

end Ising3D
