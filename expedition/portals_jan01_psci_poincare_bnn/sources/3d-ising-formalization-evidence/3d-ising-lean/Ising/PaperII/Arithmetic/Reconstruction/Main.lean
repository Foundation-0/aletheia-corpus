import Ising.PaperII.Arithmetic.Reconstruction.Norm
import Ising.PaperII.Arithmetic.Reconstruction.Pack
import Ising.PaperII.Arithmetic.TraceFormula.Cubic
import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment

set_option autoImplicit false

/-!
# Paper II, stage P2L: the all-order reconstruction (Appendix B.4, Theorem `thm:main`)

Source: `appendices/B-integer-reconstruction.tex`, l.408-495, of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

On one periodic cube of side `L > 2N`, `V = L³`, the chain

Kummer trace → `Q_V` → cyclotomic norms over `ℚ(t)` → `g_m` → `W_n` → `b_{n,k}` → `a_{n,k}`

determines the coefficients of `B_n`, `1 ≤ n ≤ N`. All quantities are formed at the integer
`M = 2^{9N}`; `g_m` and `W_n` are *defined* as rational numbers by the displayed divisions, and
that the divisions are exact is part of the statements.

* `p2L_g L M m = -H_m[Q_V](M)/V` (eq:main-g); `p2L_Wlat L M n`, the quotient (eq:main-W);
* `p2L_g_norm`, `p2L_g_eq_G`, `p2L_g_exact`: the two forms of `g_m`, `g_m = G_m(M) ∈ ℤ`, the
  divisibility by `V` in `ℤ[y]` and at `y = M`;
* `p2L_moment_eval`, `p2L_Wlat_eq`, `p2L_Wlat_chain`: the moment transform at `M`, and
  `W_n = C_n(M)/(1-M)^n = (1/2V) Tr_{A_V/E}(αⁿ)|_{y=M} = B_n(M)`;
* `p2L_kummerTrace`, `p2L_kummer_iff`: "form `Q_V` by the Kummer trace";
* **`p2L_main`** (Theorem `thm:main`), `p2L_main_indep` (independence of `N` and `L`);
* `p2L_masterW` (eq:masterW), `p2L_master_coeff`.
-/

open Polynomial

namespace Ising3D

/-! ### The Kummer trace -/

/-- "Form `Q_V` by the Kummer trace (eq:trace)": the integer polynomial `Q ∈ ℤ[t, y]` is, in
`k₀ = ℚ(ζ₇)(t, y)`, the normalised trace `7^{-V} Tr_{L_G/E_G^*} Φ_G(t, y, z)` on the torus of side
`L` (stage P2A). -/
def p2L_kummerTrace (L : ℕ) [NeZero L] (Q : (ℤ[X])[X]) : Prop :=
  p2A_Tq p2A_k0 (InfraSite L) 7 (p2A_PhiTorus L p2A_t0 p2A_y0) =
    algebraMap p2A_k0 (p2A_Estar p2A_k0 (InfraSite L) 7) (p2A_ev p2A_t0 p2A_y0 Q)

/-- The Kummer trace on the torus of side `L` determines exactly one polynomial of `ℤ[t, y]`, the
library's torus polynomial `exAH_Q L`. -/
theorem p2L_kummer_iff (L : ℕ) [NeZero L] (Q : (ℤ[X])[X]) :
    p2L_kummerTrace L Q ↔ Q = exAH_Q L := by
  rw [p2L_kummerTrace, p2A_k0_trace_torus]
  constructor
  · intro h
    exact (p2A_ev0_injective ((algebraMap p2A_k0 (p2A_Estar p2A_k0 (InfraSite L) 7)).injective
      h)).symm
  · rintro rfl
    rfl

/-! ### The numbers `g_m` and `W_n` formed on the lattice -/

/-- `g_m = -H_m[Q](M)/V`, `V = L³` (first expression of (eq:main-g)), a rational number formed
from a polynomial `Q ∈ ℤ[t, y]`, the side `L` and an integer `M`. -/
noncomputable def p2L_g (L : ℕ) (Q : (ℤ[X])[X]) (M : ℤ) (m : ℕ) : ℚ :=
  -(((p2B_H Q m).eval M : ℤ) : ℚ) / (L : ℚ) ^ 3

/-- `W_n = (½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) g_m)/(1 - M)^n` (eq:main-W), a rational
number formed from the `g_m`. -/
noncomputable def p2L_Wlat (L : ℕ) (Q : (ℤ[X])[X]) (M : ℤ) (n : ℕ) : ℚ :=
  ((Nat.choose (2 * n) n : ℚ) / 2 +
    ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℚ) * p2L_g L Q M m) / (1 - (M : ℚ)) ^ n

/-- **(eq:main-g), second expression**: for `m ≥ 1`, every side `L` and every integer `M`,
`-H_m[Q_V](M)/V = -(1/V) [t^m] 𝒞_m[Q_V](t, M)`, where `𝒞_m[Q_V](t, M) ∈ ℚ[t]` is the product over
`d ∣ m` of the norms `Nm_{ℚ(t)(ζ_d)/ℚ(t)} Q_V(ζ_d t, M)`. -/
theorem p2L_g_norm (L : ℕ) [NeZero L] (M : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    p2L_g L (exAH_Q L) M m =
        -(1 / (L : ℚ) ^ 3) * (p2B_cycPoly ℚ (p2L_spec (exAH_Q L) M) m).coeff m ∧
      algebraMap ℚ[X] (RatFunc ℚ) (p2B_cycPoly ℚ (p2L_spec (exAH_Q L) M) m) =
        ∏ d ∈ m.divisors, p2B_cycFactor ℚ (p2L_spec (exAH_Q L) M) d := by
  refine ⟨?_, (p2L_reconstruction_coeff (exAH_Q L) m hm M).2.2.1⟩
  rw [p2L_g, p2L_eval_H (exAH_Q L) (exAH_Q_coeff_zero L) m hm M]
  ring

/-- **`g_m = -(1/V) H_m[Q_V](M) = G_m(M) ∈ ℤ`** (l.453-456) for `1 ≤ m` and `L ≥ 2m` (the paper:
`m ≤ n ≤ N` and `L > 2N`); `G_m` is the library's `exAE_q m`. -/
theorem p2L_g_eq_G (L : ℕ) [NeZero L] (M : ℤ) (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    p2L_g L (exAH_Q L) M m = (((exAE_q m).eval M : ℤ) : ℚ) := by
  have hL0 : (L : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h : (p2B_H (exAH_Q L) m).eval M = -((L : ℤ) ^ 3 * (exAE_q m).eval M) := by
    rw [p2B_H_torus L m hm hL]
    simp
  rw [p2L_g, h]
  push_cast
  rw [neg_neg, mul_div_cancel_left₀ _ hL0]

/-- **"The divisibility by `V` holds in `ℤ[y]` before evaluation"** (l.457-458), hence also at
`y = M`. -/
theorem p2L_g_exact (L : ℕ) [NeZero L] (M : ℤ) (m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    (L : ℤ[X]) ^ 3 ∣ p2B_H (exAH_Q L) m ∧ (L : ℤ) ^ 3 ∣ (p2B_H (exAH_Q L) m).eval M := by
  have h : (L : ℤ[X]) ^ 3 ∣ p2B_H (exAH_Q L) m := by
    rw [p2B_H_torus L m hm hL]
    exact (Dvd.intro _ rfl).neg_right
  refine ⟨h, ?_⟩
  obtain ⟨P, hP⟩ := h
  exact ⟨P.eval M, by rw [hP]; simp⟩

/-- **The moment transform at `M`** (l.459-465): for `n ≥ 1`, `L ≥ 2n` and every integer `M`,
`½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) g_m = C_n(M) = (1 - M)^n B_n(M)`. -/
theorem p2L_moment_eval (L : ℕ) [NeZero L] (M : ℤ) (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n ≤ L) :
    (Nat.choose (2 * n) n : ℚ) / 2 +
          ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℚ) * p2L_g L (exAH_Q L) M m =
        (((exAE_C n).eval M : ℤ) : ℚ) ∧
      (((exAE_C n).eval M : ℤ) : ℚ) = (1 - (M : ℚ)) ^ n * (((exAE_B n).eval M : ℤ) : ℚ) := by
  have hcb : ((Nat.centralBinom n / 2 : ℕ) : ℚ) = (Nat.choose (2 * n) n : ℚ) / 2 := by
    obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
    rw [← Nat.centralBinom_eq_two_mul_choose, hk, Nat.mul_div_cancel_left k (by norm_num)]
    push_cast
    ring
  constructor
  · rw [exAE_C, eval_add, eval_C, eval_finsetSum, Int.cast_add, Int.cast_natCast, hcb,
      Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [p2L_g_eq_G L M m hm.1 (by omega)]
    simp
  · rw [(exAE_height_divisibility n hn).1]
    simp

/-- **(eq:main-W): the quotient is the integer `B_n(M)`**, for `n ≥ 1`, `L ≥ 2n` and every integer
`M ≠ 1`; the division by `(1 - M)^n` is exact in `ℤ`. -/
theorem p2L_Wlat_eq (L : ℕ) [NeZero L] (M : ℤ) (hM : M ≠ 1) (n : ℕ) (hn : 1 ≤ n)
    (hL : 2 * n ≤ L) :
    p2L_Wlat L (exAH_Q L) M n = (((exAE_B n).eval M : ℤ) : ℚ) ∧
      (1 - M) ^ n ∣ (exAE_C n).eval M := by
  have hMq : (1 - (M : ℚ)) ^ n ≠ 0 := by
    refine pow_ne_zero n (sub_ne_zero.2 fun h ↦ hM ?_)
    exact_mod_cast h.symm
  obtain ⟨h1, h2⟩ := p2L_moment_eval L M n hn hL
  constructor
  · rw [p2L_Wlat, h1, h2, mul_div_cancel_left₀ _ hMq]
  · refine ⟨(exAE_B n).eval M, ?_⟩
    have h3 := congrArg (eval M) (exAE_height_divisibility n hn).1
    simpa using h3

/-- **`W_n = C_n(M)/(1 - M)^n = (1/2V) Tr_{A_V/E}(αⁿ)|_{y=M} = B_n(M)`** (l.466-473), for `n ≥ 1`,
`L ≥ 2n` and every integer `M ≠ 1`. The folded trace is the one of stage P2C
(`A_V = E[Z]/(Q_V(Z, y))`, `α = (2 + Z + Z⁻¹)/(1 - y)`), an element of `E = ℚ(y)`, and `|_{y=M}` is
the evaluation of rational functions. -/
theorem p2L_Wlat_chain (L : ℕ) [NeZero L] (M : ℤ) (hM : M ≠ 1) (n : ℕ) (hn : 1 ≤ n)
    (hL : 2 * n ≤ L) :
    p2L_Wlat L (exAH_Q L) M n = (((exAE_C n).eval M : ℤ) : ℚ) / (1 - (M : ℚ)) ^ n ∧
      (((exAE_C n).eval M : ℤ) : ℚ) / (1 - (M : ℚ)) ^ n =
        RatFunc.eval (RingHom.id ℚ) (M : ℚ) ((2 * (L : RatFunc ℚ) ^ 3)⁻¹ *
          Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) ∧
      RatFunc.eval (RingHom.id ℚ) (M : ℚ) ((2 * (L : RatFunc ℚ) ^ 3)⁻¹ *
          Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) =
        (((exAE_B n).eval M : ℤ) : ℚ) := by
  have hBV : RatFunc.eval (RingHom.id ℚ) (M : ℚ) ((2 * (L : RatFunc ℚ) ^ 3)⁻¹ *
      Algebra.trace (RatFunc ℚ) (p2C_A L) (p2C_alpha L ^ n)) =
      (((exAE_B n).eval M : ℤ) : ℚ) := by
    have h := p2C_BV_stable L n hn hL
    rw [p2C_BV] at h
    rw [h]
    change RatFunc.eval (RingHom.id ℚ) (M : ℚ)
      (algebraMap ℚ[X] (RatFunc ℚ) ((exAE_B n).map (Int.castRingHom ℚ))) = _
    rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, eval₂_map,
      RingHom.id_comp]
    exact eval₂_at_apply (Int.castRingHom ℚ) M
  have hMq : (1 - (M : ℚ)) ^ n ≠ 0 := by
    refine pow_ne_zero n (sub_ne_zero.2 fun h ↦ hM ?_)
    exact_mod_cast h.symm
  obtain ⟨h1, h2⟩ := p2L_moment_eval L M n hn hL
  refine ⟨by rw [p2L_Wlat, h1], ?_, hBV⟩
  rw [hBV, h2, mul_div_cancel_left₀ _ hMq]

/-! ### Theorem `thm:main` -/

/-- **Theorem `thm:main` (all-order reconstruction).** Let `1 ≤ n ≤ N`, `0 ≤ k ≤ 2n`, and let
`L > 2N`, `V = L³`, `M = 2^{9N}`, `R_n = 2^{9n}`. On the cube of side `L` form `Q_V ∈ ℤ[t, y]` by
the Kummer trace (eq:trace): such a polynomial `Q` exists, and it is the torus polynomial
`exAH_Q L`. Then, with `g_m = p2L_g L Q M m` and `W_n = p2L_Wlat L Q M n`:

* (eq:main-g): `g_m = -H_m[Q_V](M)/V = -(1/V) [t^m] 𝒞_m[Q_V](t, M)` for `1 ≤ m ≤ n`, the product
  `𝒞_m[Q_V](t, M)` of the norms `Nm_{ℚ(t)(ζ_d)/ℚ(t)} Q_V(ζ_d t, M)` over `d ∣ m`; the division by
  `V` is exact, `g_m = G_m(M) ∈ ℤ`;
* (eq:main-W): the numerator `½ binom(2n, n) + Σ_m binom(2n, n+m) g_m` is an integer divisible by
  `(1 - M)^n`, and the quotient is `W_n = B_n(M)`;
* (eq:main-b): `b_{n,k} = rem_{R_n}(⌊(2W_n + M^k)/(2M^k)⌋)` and `a_{n,k} = bal_{R_n}(b_{n,k})`;
* (eq:main-height): `B_n ∈ ℤ[y]` (the library's integer polynomial `exAE_B n`), `deg B_n ≤ 2n`,
  `|a_{n,k}| < 2^{8n}`, `a_{n,k} = [y^k] B_n`.

The residue `b_{n,k} = p2L_b n k` and the coefficient `a_{n,k} = exAR_arr n k` on the right sides
do not involve `N` and `L`; see also `p2L_main_indep`. -/
theorem p2L_main (L : ℕ) [NeZero L] (N n k : ℕ) (hL : 2 * N < L) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hk : k ≤ 2 * n) :
    (∃ Q : (ℤ[X])[X], p2L_kummerTrace L Q) ∧
    ∀ Q : (ℤ[X])[X], p2L_kummerTrace L Q → Q = exAH_Q L ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        p2L_g L Q (2 ^ (9 * N)) m =
            -(((p2B_H Q m).eval (2 ^ (9 * N)) : ℤ) : ℚ) / (L : ℚ) ^ 3 ∧
          p2L_g L Q (2 ^ (9 * N)) m =
            -(1 / (L : ℚ) ^ 3) * (p2B_cycPoly ℚ (p2L_spec Q (2 ^ (9 * N))) m).coeff m ∧
          algebraMap ℚ[X] (RatFunc ℚ) (p2B_cycPoly ℚ (p2L_spec Q (2 ^ (9 * N))) m) =
            ∏ d ∈ m.divisors, p2B_cycFactor ℚ (p2L_spec Q (2 ^ (9 * N))) d ∧
          (L : ℤ) ^ 3 ∣ (p2B_H Q m).eval (2 ^ (9 * N)) ∧
          p2L_g L Q (2 ^ (9 * N)) m = (((exAE_q m).eval (2 ^ (9 * N)) : ℤ) : ℚ)) ∧
      (∃ c : ℤ, (Nat.choose (2 * n) n : ℚ) / 2 + ∑ m ∈ Finset.Icc 1 n,
            (Nat.choose (2 * n) (n + m) : ℚ) * p2L_g L Q (2 ^ (9 * N)) m = (c : ℚ) ∧
          (1 - 2 ^ (9 * N)) ^ n ∣ c) ∧
      p2L_Wlat L Q (2 ^ (9 * N)) n = ((Nat.choose (2 * n) n : ℚ) / 2 + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℚ) * p2L_g L Q (2 ^ (9 * N)) m) / (1 - 2 ^ (9 * N)) ^ n ∧
      p2L_Wlat L Q (2 ^ (9 * N)) n = (((exAE_B n).eval (2 ^ (9 * N)) : ℤ) : ℚ) ∧
      p2L_b n k =
        p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_Wlat L Q (2 ^ (9 * N)) n) (2 ^ (9 * N)) k) ∧
      exAR_arr n k = exAA_bal (2 ^ (9 * n)) (p2L_b n k) ∧
      (exAE_B n).natDegree ≤ 2 * n ∧ |exAR_arr n k| < 2 ^ (8 * n) ∧
      exAR_arr n k = (exAE_B n).coeff k := by
  have hM : (2 : ℤ) ^ (9 * N) ≠ 1 := (one_lt_pow₀ (by norm_num) (by omega)).ne'
  refine ⟨⟨exAH_Q L, (p2L_kummer_iff L _).2 rfl⟩, fun Q hQ ↦ ?_⟩
  obtain rfl := (p2L_kummer_iff L Q).1 hQ
  have hW := p2L_Wlat_eq L (2 ^ (9 * N)) hM n hn (by omega)
  have hpack := p2L_pack n N k hn hnN hk
  refine ⟨rfl, fun m hm hmn ↦ ⟨rfl, (p2L_g_norm L _ m hm).1, (p2L_g_norm L _ m hm).2,
      (p2L_g_exact L _ m hm (by omega)).2, p2L_g_eq_G L _ m hm (by omega)⟩,
    ⟨_, (p2L_moment_eval L (2 ^ (9 * N)) n hn (by omega)).1, hW.2⟩, ?_, hW.1, ?_,
    (p2L_bal_b n hn k).symm, (exAE_height_divisibility n hn).2, (exAF_height n hn k).1, rfl⟩
  · rw [p2L_Wlat]
    push_cast
    rfl
  · rw [hW.1]
    exact hpack.2.symm

/-- **Theorem `thm:main`, last clause.** "The residue and the signed coefficient are independent of
`N` and `L` in the indicated ranges": for `L > 2N ≥ 2n` and `L' > 2N' ≥ 2n` the finite expressions
(eq:main-b) formed on the two cubes with the two bases `2^{9N}`, `2^{9N'}` agree. -/
theorem p2L_main_indep (L L' : ℕ) [NeZero L] [NeZero L'] (N N' n k : ℕ) (hL : 2 * N < L)
    (hL' : 2 * N' < L') (hn : 1 ≤ n) (hnN : n ≤ N) (hnN' : n ≤ N') (hk : k ≤ 2 * n) :
    p2L_rem (2 ^ (9 * n))
          (p2L_round (p2L_Wlat L (exAH_Q L) (2 ^ (9 * N)) n) (2 ^ (9 * N)) k) =
        p2L_rem (2 ^ (9 * n))
          (p2L_round (p2L_Wlat L' (exAH_Q L') (2 ^ (9 * N')) n) (2 ^ (9 * N')) k) ∧
      exAA_bal (2 ^ (9 * n)) (p2L_rem (2 ^ (9 * n))
          (p2L_round (p2L_Wlat L (exAH_Q L) (2 ^ (9 * N)) n) (2 ^ (9 * N)) k)) =
        exAA_bal (2 ^ (9 * n)) (p2L_rem (2 ^ (9 * n))
          (p2L_round (p2L_Wlat L' (exAH_Q L') (2 ^ (9 * N')) n) (2 ^ (9 * N')) k)) := by
  have key : ∀ (L N : ℕ) [NeZero L], 2 * N < L → n ≤ N →
      p2L_rem (2 ^ (9 * n)) (p2L_round (p2L_Wlat L (exAH_Q L) (2 ^ (9 * N)) n) (2 ^ (9 * N)) k) =
        p2L_b n k := by
    intro L N _ hL hnN
    have hM : (2 : ℤ) ^ (9 * N) ≠ 1 := (one_lt_pow₀ (by norm_num) (by omega)).ne'
    rw [(p2L_Wlat_eq L (2 ^ (9 * N)) hM n hn (by omega)).1]
    exact (p2L_pack n N k hn hnN hk).2
  rw [key L N hL hnN, key L' N' hL' hnN']
  exact ⟨rfl, rfl⟩

/-! ### A finite formula for any coefficient -/

/-- **(eq:masterW).** For `n ≥ 1`, `N = n`, `M = R_n = 2^{9n}` and any `L > 2n`, `V = L³`:
`W_n = (½ binom(2n, n) - (1/V) Σ_{m=1}^{n} binom(2n, n+m) [t^m] ∏_{d ∣ m} Nm Q_V(ζ_d t, M))
/(1 - M)^n`, the norms being those of `ℚ(t)(ζ_d)/ℚ(t)`: for every family `P_m ∈ ℚ[t]` of polynomials
representing the products of norms. (Such a family exists: `p2L_g_norm`.) -/
theorem p2L_masterW (L : ℕ) [NeZero L] (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n < L) (P : ℕ → ℚ[X])
    (hP : ∀ m ∈ Finset.Icc 1 n, algebraMap ℚ[X] (RatFunc ℚ) (P m) =
      ∏ d ∈ m.divisors, p2B_cycFactor ℚ (p2L_spec (exAH_Q L) (2 ^ (9 * n))) d) :
    (p2L_W n n : ℚ) = ((Nat.choose (2 * n) n : ℚ) / 2 - 1 / (L : ℚ) ^ 3 *
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℚ) * (P m).coeff m) /
        (1 - 2 ^ (9 * n)) ^ n := by
  have hM : (2 : ℤ) ^ (9 * n) ≠ 1 := (one_lt_pow₀ (by norm_num) (by omega)).ne'
  have hW := (p2L_Wlat_eq L (2 ^ (9 * n)) hM n hn hL.le).1
  have hsum : ∑ m ∈ Finset.Icc 1 n,
      (Nat.choose (2 * n) (n + m) : ℚ) * p2L_g L (exAH_Q L) (2 ^ (9 * n)) m =
      -(1 / (L : ℚ) ^ 3 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℚ) * (P m).coeff m) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨h1, h2⟩ := p2L_g_norm L (2 ^ (9 * n)) m (Finset.mem_Icc.1 hm).1
    have h3 := RatFunc.algebraMap_injective ℚ ((hP m hm).trans h2.symm)
    rw [h1, h3]
    ring
  rw [p2L_W, ← hW, p2L_Wlat, hsum, ← sub_eq_add_neg]
  push_cast
  rfl

/-- **"(eq:masterW) and (eq:main-b) determine `a_{n,k}` from the lattice"** (l.492-495): for
`n ≥ 1`, `k ≤ 2n`, `L > 2n` and `M = R = 2^{9n}`, the coefficient `a_{n,k}` is the balanced residue
of the rounded quotient of the right side of (eq:masterW). The formula involves no `B_j` with
`j < n`. -/
theorem p2L_master_coeff (L : ℕ) [NeZero L] (n k : ℕ) (hn : 1 ≤ n) (hL : 2 * n < L)
    (hk : k ≤ 2 * n) :
    exAR_arr n k = exAA_bal (2 ^ (9 * n)) (p2L_rem (2 ^ (9 * n)) (p2L_round
      (((Nat.choose (2 * n) n : ℚ) / 2 - 1 / (L : ℚ) ^ 3 *
        ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℚ) *
          (p2B_cycPoly ℚ (p2L_spec (exAH_Q L) (2 ^ (9 * n))) m).coeff m) /
        (1 - 2 ^ (9 * n)) ^ n) (2 ^ (9 * n)) k)) := by
  rw [← p2L_masterW L n hn hL (fun m ↦ p2B_cycPoly ℚ (p2L_spec (exAH_Q L) (2 ^ (9 * n))) m)
    fun m hm ↦ (p2L_g_norm L _ m (Finset.mem_Icc.1 hm).1).2]
  exact (p2L_pack n n k hn le_rfl hk).1

end Ising3D
