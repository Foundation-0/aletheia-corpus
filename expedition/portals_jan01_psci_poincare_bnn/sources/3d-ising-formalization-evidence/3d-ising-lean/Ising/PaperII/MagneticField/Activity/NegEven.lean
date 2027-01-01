import Ising.PaperII.MagneticField.Activity.NegOdd

/-!
# Stage ExAO, second run: the positive half of the affine-coordinate criterion for even `a`

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:affine-dichotomy (tex 872-878, inventory J81) and the last paragraph of its proof,
tex 4141 (inventory J135): "If `a` is even, use instead the `y` basis. For each fixed `r`,
`[y^r] ρ(y, ζ)` is a polynomial in `ζ`, by (field:exposed) with `m = 2r`. [...] Thus
`n ↦ [y^r] D_n(y)` is automatic. Division by `(1-y)^n` through degree `r` uses only the
finitely many lower `y`-degrees and the coefficients `binom(n+i-1, i)`, `0 ≤ i ≤ r`.
Consequently `n ↦ [y^r] B_n(y)` is automatic at fixed `r`. Substitution of the even polynomial
`a + cX` kills all `r ≥ p` modulo `2^p` and completes the proof. A fixed 2-adic integer is
specified modulo `2^p` by an ordinary integer, so the specialization assertion follows from the
same theorem with `c = 0`."

Sequences are arrays on `ℕ^1` (`cubAL_ofSeq`), "automatic" is `cubAL_IsAuto`.

* `exAO_C_coeff_isAuto`: for fixed `r`, `n ↦ [y^r] C_n mod 2^p` is automatic (`D_n = C_n`; by
  `exAO_C_coeff` it is a fixed finite combination of the binomial sequences
  `binom(2n, n+m)`, the composition through the Catalan series being already contained in the
  definition (ons:moment-poly) of `C_n`);
* `exAO_B_coeff_isAuto`: for fixed `r`, `n ↦ [y^r] B_n mod 2^p` is automatic;
* `exAO_even_subst_isAuto`: for any family `P_n` of integer polynomials whose coefficient
  sequences `n ↦ [y^r] P_n mod 2^p` (`r < p`) are automatic and any EVEN `a, c`, the array
  `(n, j) ↦ [X^j] P_n(a + cX) mod 2^p` is jointly automatic;
* **`exAO_affine_auto_even`**: the positive half of the criterion for `a` even and `c` even;
* `exAO_affine_dichotomy_even`: the criterion (a) for even `a`, unconditionally
  (`exAO_affine_auto_even_succ`, `exAO_affine_dichotomy_even_succ`: the same for the rows
  `n ≥ 1` only, independently of the convention `B_0 = 0`);
* `exAO_spec_of_affine`, **`exAO_specialization_even`**: the specialisation statement (b) for
  even `t`;
* `exAO_odd_sq_pow_periodic`, `exAO_odd_sq_pow_isAuto`: for odd `b` the multiplier `b^{2n}` of
  the rational-activity evaluator is periodic modulo `2^p` (last sentence of tex 4141);
* `exAO_affine_auto_of_beta`, `exAO_affine_dichotomy_of_beta`, `exAO_specialization_of_beta`:
  the remaining case (`a` odd, `c` even; `t` odd) reduced to the single statement that is not
  proved in this run: for fixed `j`, the sequence `n ↦ β_{n,j} mod 2^p` is automatic, where
  `β_{n,j} = [X^j] B_n(1 - X)` (paper tex 4139, inventory J134; it needs the joint
  automaticity of the scaled array `b*` of Theorem field:transform, stage ExAN).
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### Fixed `y`-degree: the sequences `n ↦ [y^r] C_n` and `n ↦ [y^r] B_n` -/

/-- The sequence `n ↦ ½ binom(2n, n) mod 2^p` (the value `0` at `n = 0`) is automatic: it is
`n ↦ binom(2n - 1, n - 1)`. -/
theorem exAO_half_central_isAuto (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p))) := by
  have h := exAO_binom_seq_isAuto p (-1) 2 (-1) 1
  have heq : (fun n : ℕ ↦ exAO_binZ p (-1 + 2 * (n : ℤ)) (-1 + 1 * (n : ℤ))) =
      fun n : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [exAO_binZ_of_neg p _ _ (Or.inl (by norm_num)), Nat.centralBinom_zero]
      norm_num
    · have e1 : (-1 + 2 * (n : ℤ)) = ((2 * n - 1 : ℕ) : ℤ) := by omega
      have e2 : (-1 + 1 * (n : ℤ)) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [e1, e2, exAO_binZ_natCast, exAO_half_centralBinom n hn]
  rw [heq] at h
  exact h

/-- **For fixed `r`, the sequence `n ↦ [y^r] C_n mod 2^p` is automatic** (paper tex 4141:
"`n ↦ [y^r] D_n(y)` is automatic"; `D_n = C_n`). By `exAO_C_coeff` it is the fixed finite
combination `[r = 0] ½ binom(2n, n) + Σ_{m=1}^{r³} [y^r] q_m · binom(2n, n+m)` of automatic
binomial sequences. -/
theorem exAO_C_coeff_isAuto (p r : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ (((exAE_C n).coeff r : ℤ) : ZMod (2 ^ p))) := by
  have h0 : cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      (if r = 0 then ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) else 0)) := by
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]
      exact exAO_half_central_isAuto p
    · simp only [hr, ↓reduceIte]
      exact cubAL_isAuto_const 0
  have hm : ∀ m ∈ Finset.Icc 1 (r ^ 3), cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) * (((exAE_q m).coeff r : ℤ) : ZMod (2 ^ p)))
      := by
    intro m _
    have h := exAO_binom_seq_isAuto p 0 2 (m : ℤ) 1
    have heq : (fun n : ℕ ↦ exAO_binZ p (0 + 2 * (n : ℤ)) ((m : ℤ) + 1 * (n : ℤ))) =
        fun n : ℕ ↦ (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) := by
      funext n
      have e1 : (0 + 2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) := by omega
      have e2 : ((m : ℤ) + 1 * (n : ℤ)) = ((n + m : ℕ) : ℤ) := by omega
      rw [e1, e2, exAO_binZ_natCast]
    rw [heq] at h
    exact cubAL_isAuto_comp (fun x : ZMod (2 ^ p) ↦ x * (((exAE_q m).coeff r : ℤ) :
      ZMod (2 ^ p))) h
  have hsum := cubAL_isAuto_map₂ (fun x y : ZMod (2 ^ p) ↦ x + y) h0
    (cubAL_isAuto_finset_sum (Finset.Icc 1 (r ^ 3)) _ hm)
  have heq : (fun x : Fin 1 → ℕ ↦
      cubAL_ofSeq (fun n : ℕ ↦
        (if r = 0 then ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) else 0)) x +
      (∑ m ∈ Finset.Icc 1 (r ^ 3), cubAL_ofSeq fun n : ℕ ↦
        (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
          (((exAE_q m).coeff r : ℤ) : ZMod (2 ^ p))) x) =
      cubAL_ofSeq fun n : ℕ ↦ (((exAE_C n).coeff r : ℤ) : ZMod (2 ^ p)) := by
    funext x
    simp only [cubAL_ofSeq, Finset.sum_apply]
    rw [exAO_C_coeff, Int.cast_add, Int.cast_sum]
    congr 1
    · split_ifs
      · rw [Int.cast_natCast]
      · rw [Int.cast_zero]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Int.cast_mul, Int.cast_natCast]
  rw [← heq]
  exact hsum

/-- **For fixed `r`, the sequence `n ↦ [y^r] B_n mod 2^p` is automatic** (paper tex 4141:
"Division by `(1-y)^n` through degree `r` uses only the finitely many lower `y`-degrees and the
coefficients `binom(n+i-1, i)`, `0 ≤ i ≤ r`. Consequently `n ↦ [y^r] B_n(y)` is automatic at
fixed `r`"). The row `n = 0` is zero (convention `B_0 = 0`). -/
theorem exAO_B_coeff_isAuto (p r : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ (((exAE_B n).coeff r : ℤ) : ZMod (2 ^ p))) := by
  have hi : ∀ i ∈ Finset.range (r + 1), cubAL_IsAuto (fun x : Fin 1 → ℕ ↦
      cubAL_ofSeq (fun n : ℕ ↦ exAO_binZ p (((i : ℤ) - 1) + 1 * (n : ℤ)) ((i : ℤ) + 0 * (n : ℤ)))
        x *
      cubAL_ofSeq (fun n : ℕ ↦ (((exAE_C n).coeff (r - i) : ℤ) : ZMod (2 ^ p))) x) :=
    fun i _ ↦ cubAL_isAuto_map₂ (fun x y : ZMod (2 ^ p) ↦ x * y)
      (exAO_binom_seq_isAuto p ((i : ℤ) - 1) 1 (i : ℤ) 0) (exAO_C_coeff_isAuto p (r - i))
  have hsum := cubAL_isAuto_finset_sum (Finset.range (r + 1)) _ hi
  have heq : (∑ i ∈ Finset.range (r + 1), fun x : Fin 1 → ℕ ↦
      cubAL_ofSeq (fun n : ℕ ↦ exAO_binZ p (((i : ℤ) - 1) + 1 * (n : ℤ)) ((i : ℤ) + 0 * (n : ℤ)))
        x *
      cubAL_ofSeq (fun n : ℕ ↦ (((exAE_C n).coeff (r - i) : ℤ) : ZMod (2 ^ p))) x) =
      cubAL_ofSeq fun n : ℕ ↦ (((exAE_B n).coeff r : ℤ) : ZMod (2 ^ p)) := by
    funext x
    simp only [cubAL_ofSeq, Finset.sum_apply]
    rcases Nat.eq_zero_or_pos (x 0) with h0 | hn
    · rw [h0, exAO_B_zero, exAO_C_zero]
      simp
    · rw [exAO_B_coeff (x 0) r hn]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have e1 : (((i : ℤ) - 1) + 1 * ((x 0 : ℕ) : ℤ)) = ((x 0 + i - 1 : ℕ) : ℤ) := by omega
      have e2 : ((i : ℤ) + 0 * ((x 0 : ℕ) : ℤ)) = ((i : ℕ) : ℤ) := by omega
      rw [e1, e2, exAO_binZ_natCast]
  rw [← heq]
  exact hsum

/-! ### Even substitutions -/

/-- **Even affine substitutions** (paper tex 4139-4141: "only `j < p` survive after the affine
substitution. The resulting fixed finite sum of automatic sequences times fixed polynomials is
jointly automatic", and "Substitution of the even polynomial `a + cX` kills all `r ≥ p` modulo
`2^p`"). Let `P_n` be integer polynomials such that for every `r < p` the sequence
`n ↦ [y^r] P_n mod 2^p` is automatic, and let `a, c` be even. Then the array
`(n, j) ↦ [X^j] P_n(a + cX) mod 2^p` is jointly 2-automatic. -/
theorem exAO_even_subst_isAuto (P : ℕ → ℤ[X]) (p : ℕ)
    (hP : ∀ r, r < p →
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ (((P n).coeff r : ℤ) : ZMod (2 ^ p))))
    (a c : ℤ) (ha : Even a) (hc : Even c) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((P (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have hr : ∀ r ∈ Finset.range p, cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      (((P (nj 0)).coeff r : ℤ) : ZMod (2 ^ p)) *
        ((((C a + C c * X : ℤ[X]) ^ r).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
    intro r hr
    refine exAO_prod_isAuto (fun n : ℕ ↦ (((P n).coeff r : ℤ) : ZMod (2 ^ p)))
      (fun j : ℕ ↦ ((((C a + C c * X : ℤ[X]) ^ r).coeff j : ℤ) : ZMod (2 ^ p)))
      (hP r (Finset.mem_range.1 hr)) (exAO_finSupp_isAuto _ r fun j hj ↦ ?_)
    rw [exAO_affine_pow_coeff_eq_zero a c r j hj, Int.cast_zero]
  have hsum := cubAL_isAuto_finset_sum (Finset.range p) _ hr
  have heq : (∑ r ∈ Finset.range p, fun nj : Fin 2 → ℕ ↦
      (((P (nj 0)).coeff r : ℤ) : ZMod (2 ^ p)) *
        ((((C a + C c * X : ℤ[X]) ^ r).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) =
      fun nj : Fin 2 → ℕ ↦
        ((((P (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)) := by
    funext nj
    rw [Finset.sum_apply, exAO_even_comp_coeff (P (nj 0)) a c ha hc p (nj 1)]
  rw [← heq]
  exact hsum

/-! ### The positive half for even `a`, and the specialisations at even integers -/

/-- **Theorem field:affine-dichotomy, positive half for even `a`** (paper tex 872-878,
inventory J81 (a); proof tex 4141, inventory J135). For all EVEN integers `a, c` (`c = 0`
included) and every `p`, the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly
2-automatic: its binary kernel is finite. (Index `0` is `n`, index `1` is `j`; the row
`n = 0`, which the paper does not use, is zero by the convention `B_0 = 0`.) -/
theorem exAO_affine_auto_even (a c : ℤ) (ha : Even a) (hc : Even c) (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_even_subst_isAuto exAE_B p (fun r _ ↦ exAO_B_coeff_isAuto p r) a c ha hc

/-- **Specialisations are rows of the case `c = 0`** (paper tex 4141: "the specialization
assertion follows from the same theorem with `c = 0`"): if the array
`(n, j) ↦ [X^j] B_n(t + 0·X) mod 2^p` is automatic, then the sequence `n ↦ B_n(t) mod 2^p` is
automatic. -/
theorem exAO_spec_of_affine (t : ℤ) (p : ℕ)
    (h : cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C t + C 0 * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) := by
  have hrow := exAO_row_isAuto _ h
  have heq : (fun n : ℕ ↦ ((((exAE_B (![n, 0] 0)).comp (C t + C 0 * X)).coeff
      (![n, 0] 1) : ℤ) : ZMod (2 ^ p))) =
      fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) := by
    funext n
    have hC : (C t + C 0 * X : ℤ[X]) = C t := by
      rw [C_0, zero_mul, add_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hC, comp_C, coeff_C_zero,
      coe_aeval_eq_eval]
  rw [heq] at hrow
  exact hrow

/-- **Theorem field:affine-dichotomy (b) for even `t`** (paper tex 872-878, inventory J81 (b);
plan name `exAO_specialization`, here for even `t`): for every EVEN integer `t` and every `p`,
the sequence `n ↦ B_n(t) mod 2^p` is automatic. The value depends on `t mod 2^p` only, which
is the paper's "given `t mod 2^p`". -/
theorem exAO_specialization_even (t : ℤ) (ht : Even t) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) :=
  exAO_spec_of_affine t p (exAO_affine_auto_even t 0 ht Even.zero p)

/-- **Theorem field:affine-dichotomy (a) for even `a`**, both directions: for every EVEN
integer `a`, every integer `c` and every `p ≥ 1`, the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic if and only if `c` is even. -/
theorem exAO_affine_dichotomy_even (a c : ℤ) (ha : Even a) (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c :=
  ⟨exAO_affine_even_of_auto a c p hp, fun hc ↦ exAO_affine_auto_even a c ha hc p⟩

/-- The positive half for even `a` on the paper's range `n ≥ 1` (independent of the convention
`B_0 = 0`): for even `a, c` the array `(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p` is jointly
2-automatic. -/
theorem exAO_affine_auto_even_succ (a c : ℤ) (ha : Even a) (hc : Even c) (p : ℕ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) :=
  exAO_shift_isAuto _ (exAO_affine_auto_even a c ha hc p)

/-- Theorem field:affine-dichotomy (a) for even `a` on the paper's range `n ≥ 1`: for even
`a`, every `c` and `p ≥ 1`, the array `(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p` is jointly
2-automatic if and only if `c` is even. -/
theorem exAO_affine_dichotomy_even_succ (a c : ℤ) (ha : Even a) (p : ℕ) (hp : 1 ≤ p) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔
      Even c := by
  refine ⟨fun h ↦ ?_, fun hc ↦ exAO_affine_auto_even_succ a c ha hc p⟩
  by_contra hc
  exact exAO_affine_not_auto_succ a c (Int.not_even_iff_odd.1 hc) p hp h

/-! ### Reduction of the remaining case (`a` odd) to the `(1 - y)` basis -/

/-- **The case `a` odd, `c` even, reduced to the `(1-y)` basis** (paper tex 4139, inventory
J134: "If `a` is odd, expand in the `(1-y)` basis. [...] Since `1 - a - cX` is even
coefficientwise, only `j < p` survive after the affine substitution"). Write
`β_{n,j} = [X^j] B_n(1 - X)`, so that `B_n(y) = Σ_j β_{n,j} (1-y)^j`. IF for every `j < p` the
sequence `n ↦ β_{n,j} mod 2^p` is automatic, THEN for all odd `a` and even `c` the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic. The hypothesis is the statement
of tex 4139 that is not proved in this run (it follows from Theorem field:transform at
precision `p + 2j`, stage ExAN). -/
theorem exAO_affine_auto_of_beta (p : ℕ)
    (hβ : ∀ j, j < p → cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      ((((exAE_B n).comp (1 - X)).coeff j : ℤ) : ZMod (2 ^ p))))
    (a c : ℤ) (ha : Odd a) (hc : Even c) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have h := exAO_even_subst_isAuto (fun n ↦ (exAE_B n).comp (1 - X)) p hβ (1 - a) (-c)
    (Odd.sub_odd odd_one ha) hc.neg
  have hcomp : ∀ n : ℕ, ((exAE_B n).comp (1 - X)).comp (C (1 - a) + C (-c) * X) =
      (exAE_B n).comp (C a + C c * X) := by
    intro n
    rw [comp_assoc, sub_comp, one_comp, X_comp, C_sub, C_neg, C_1]
    congr 1
    ring
  simp only [hcomp] at h
  exact h

/-- **Theorem field:affine-dichotomy (a), conditional on the automaticity of the sequences
`n ↦ β_{n,j} mod 2^p`** (`β_{n,j} = [X^j] B_n(1 - X)`): under that single hypothesis, for all
integers `a, c` and every `p ≥ 1`, the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly
2-automatic if and only if `c` is even. The direction "only if" and the case of even `a` do
not use the hypothesis. -/
theorem exAO_affine_dichotomy_of_beta (p : ℕ) (hp : 1 ≤ p)
    (hβ : ∀ j, j < p → cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      ((((exAE_B n).comp (1 - X)).coeff j : ℤ) : ZMod (2 ^ p))))
    (a c : ℤ) :
    cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) ↔ Even c := by
  refine ⟨exAO_affine_even_of_auto a c p hp, fun hc ↦ ?_⟩
  rcases Int.even_or_odd a with ha | ha
  · exact exAO_affine_auto_even a c ha hc p
  · exact exAO_affine_auto_of_beta p hβ a c ha hc

/-- **Theorem field:affine-dichotomy (b), conditional on the automaticity of the sequences
`n ↦ β_{n,j} mod 2^p`**: under that hypothesis, for every integer `t` the sequence
`n ↦ B_n(t) mod 2^p` is automatic. For even `t` the hypothesis is not needed
(`exAO_specialization_even`). -/
theorem exAO_specialization_of_beta (p : ℕ)
    (hβ : ∀ j, j < p → cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      ((((exAE_B n).comp (1 - X)).coeff j : ℤ) : ZMod (2 ^ p))))
    (t : ℤ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p))) := by
  rcases Int.even_or_odd t with ht | ht
  · exact exAO_specialization_even t ht p
  · exact exAO_spec_of_affine t p (exAO_affine_auto_of_beta p hβ t 0 ht Even.zero)

/-! ### The periodic multiplier of the rational-activity evaluator -/

/-- For odd `b`, `b^{2^p} ≡ 1 (mod 2^p)`. -/
theorem exAO_odd_pow_two_pow (b : ℤ) (hb : Odd b) (p : ℕ) :
    ((b : ℤ) : ZMod (2 ^ p)) ^ 2 ^ p = 1 := by
  have h1 : (2 : ℤ) ^ 1 ∣ b - 1 := by
    obtain ⟨k, rfl⟩ := hb
    exact ⟨k, by ring⟩
  have h2 := exAA_two_pow_dvd_pow_sub_pow b 1 1 p 1 le_rfl h1
  rw [mul_one, one_pow] at h2
  have h3 : (((2 ^ p : ℕ) : ℤ)) ∣ b ^ 2 ^ p - 1 := by
    refine Dvd.dvd.trans ?_ h2
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_dvd_pow 2 (Nat.le_add_left p 1)
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 ^ p - 1) (2 ^ p)).2 h3
  rw [Int.cast_sub, Int.cast_pow, Int.cast_one, sub_eq_zero] at h4
  exact h4

/-- **The multiplier `b^{2n}` is periodic modulo `2^p`** (paper tex 4141, last sentence,
inventory J135: "For the rational-activity evaluator the multiplier `b^{2n}` is periodic with
period dividing a power of two, since the odd units of `ℤ/2^pℤ` form a finite 2-group"): for
odd `b`, `b^{2(n + 2^p)} ≡ b^{2n} (mod 2^p)` for every `n`. -/
theorem exAO_odd_sq_pow_periodic (b : ℤ) (hb : Odd b) (p n : ℕ) :
    ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n + 2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) := by
  rw [mul_add, pow_add, mul_comm 2 (2 ^ p), pow_mul _ (2 ^ p) 2, exAO_odd_pow_two_pow b hb p,
    one_pow, mul_one]

/-- For odd `b` the sequence `n ↦ b^{2n} mod 2^p` is automatic: it depends on `n mod 2^p`
only. -/
theorem exAO_odd_sq_pow_isAuto (b : ℤ) (hb : Odd b) (p : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) := by
  have key : ∀ n : ℕ, ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) =
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n % 2 ^ p)) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n (2 ^ p)]
    rw [mul_add, pow_add, ← mul_assoc, mul_comm 2 (2 ^ p), mul_assoc,
      pow_mul _ (2 ^ p) (2 * (n / 2 ^ p)), exAO_odd_pow_two_pow b hb p, one_pow, mul_one]
  refine cubAL_isAuto_of_residue p _ fun n m h ↦ ?_
  simp only [cubAL_ofSeq]
  rw [key (n 0), key (m 0), h 0]

end Ising3D
