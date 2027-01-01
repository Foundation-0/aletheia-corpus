import Ising.PaperII.MagneticField.Activity.NegBack
import Ising.PaperII.MagneticField.Activity.NegTools

/-!
# Stage ExAO, second run: the negative half of the affine-coordinate criterion

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
field:affine-dichotomy (tex 872-878, inventory J81 (a)) and its proof, tex 4130-4137 (inventory
J133): "If the unscaled coefficient array of `B_n` were automatic modulo two, so would be the
coefficient array of (field:density-back) after `y = w²`. [...] expand `(1-y)^n` by the
binomial theorem and `(1+ζ)^{-2n-1}` by the negative binomial theorem. [...] Thus the
multi-input summation theorem applies, contradicting (field:exposed). For odd `c`, the affine map
`y = a + cX` is invertible modulo two; the inverse binomial change of polynomial basis is
another bounded affine sum since the degree is at most `2n`. Automaticity in such a coordinate
would imply the excluded unscaled automaticity. This proves the negative half for all `p`."

All arrays are functions `(Fin 2 → ℕ) → ZMod 2` (index `0` is the first paper index), and
"automatic" is `cubAL_IsAuto` (finite binary kernel). The chain of bounded affine sums
(`exAO_bsum_isAuto`, stage ExAD) is:

1. `exAO_C_auto_of_B`: `(n, k) ↦ [y^k] B_n` automatic gives `(n, r) ↦ [y^r] C_n` automatic
   (`C_n = (1-y)^n B_n`, binomial theorem, `exAO_C_coeff_two`);
2. `exAO_rho_auto_of_C`: then `(r, N) ↦ [y^r ζ^N] ρ` is automatic (density-back modulo two,
   `exAO_rho_mod_two`: negative binomial theorem);
3. `exAO_density_auto_of_rho`: then the density array `(m, N) ↦ c_{m,N}` is automatic (the
   substitution `y = w²`), which contradicts `exAO_density_not_auto_two` of the first run;
4. `exAO_B_auto_of_affine`: for odd `c`, `(n, j) ↦ [X^j] B_n(a + cX)` automatic gives
   `(n, k) ↦ [y^k] B_n` automatic (the inverse change of basis).

Results: `exAO_B_not_auto_two`, `exAO_C_not_auto_two`, `exAO_rho_not_auto_two` (the unscaled
arrays are not automatic modulo two), **`exAO_affine_not_auto`** (the negative half for every
`a`, every odd `c` and every `p ≥ 1`), and its instances `exAO_B_not_auto` (`a = 0`, `c = 1`)
and `exAO_beta_not_auto` (`a = 1`, `c = -1`: the unscaled array `β_{n,j}` of tex 4103);
`exAO_affine_not_auto_succ` is the same statement for the rows `n ≥ 1` only.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### Step 1: from `B_n` to `C_n = (1-y)^n B_n` -/

/-- **Binomial expansion of `(1-y)^n` as a bounded affine sum** (tex 4137). If the unscaled
coefficient array `(n, k) ↦ [y^k] B_n mod 2` is automatic, so is `(n, r) ↦ [y^r] C_n mod 2`:
`[y^r] C_n ≡ Σ_{k ≤ r} [y^k] B_n · binom(n, r-k)`. -/
theorem exAO_C_auto_of_B
    (h : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2))) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_C (z 0)).coeff (z 1) : ℤ) : ZMod 2)) := by
  set U : (Fin 2 → ℕ) → ZMod 2 :=
    fun z ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2) with hU
  refine exAO_bsum_isAuto (exAO_extZ U) exAO_binTwo ?_ exAO_binTwo_isAuto
    (.nonneg (exAO_form 0 0 1 (-1)))
    (exAO_form 0 1 0 0) (exAO_form 0 0 0 1) (exAO_form 0 1 0 0) (exAO_form 0 0 1 (-1)) 1 1
    (fun z ↦ Finset.range (z 1 + 1)) ?_ ?_ ?_ _ ?_
  · rw [exAO_extZ_restrict]
    exact h
  · intro z x
    simp only [cubAM_Holds, exAO_formEval_triple, Finset.mem_range]
    omega
  · intro z x hx
    rw [Finset.mem_range] at hx
    omega
  · intro z x hx L hL
    rw [Finset.mem_range] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> rw [exAO_formEval_triple] <;>
      constructor <;> omega
  · intro z
    rw [exAO_C_coeff_two]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have e1 : cubAM_formEval (exAO_form 0 1 0 0) ![z 0, z 1, x] = ((z 0 : ℕ) : ℤ) := by
      rw [exAO_formEval_triple]
      ring
    have e2 : cubAM_formEval (exAO_form 0 0 0 1) ![z 0, z 1, x] = ((x : ℕ) : ℤ) := by
      rw [exAO_formEval_triple]
      ring
    have e4 : cubAM_formEval (exAO_form 0 0 1 (-1)) ![z 0, z 1, x] =
        ((z 1 - x : ℕ) : ℤ) := by
      rw [exAO_formEval_triple]
      omega
    rw [e1, e2, e4, exAO_extZ_natCast, exAO_binTwo_natCast]
    rfl

/-! ### Step 2: from `C_n` to the density `ρ(y, ζ)` -/

/-- The array `(r, N) ↦ [N ≥ 1][r = 0]` (the coefficients of `ζ/(1+ζ)` modulo two) is
automatic. -/
theorem exAO_geom_term_isAuto :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (if 1 ≤ z 1 ∧ z 0 = 0 then 1 else 0 : ZMod 2)) := by
  have hu : cubAL_IsAuto (cubAL_ofSeq fun j : ℕ ↦ (if j = 0 then 1 else 0 : ZMod 2)) :=
    exAO_delta_isAuto 0 1
  have hv : cubAL_IsAuto (cubAL_ofSeq fun j : ℕ ↦ (if 1 ≤ j then 1 else 0 : ZMod 2)) := by
    have h := cubAL_isAuto_comp (fun a : ZMod 2 ↦ 1 - a) hu
    have heq : (fun n : Fin 1 → ℕ ↦
        1 - cubAL_ofSeq (fun j : ℕ ↦ (if j = 0 then 1 else 0 : ZMod 2)) n) =
        cubAL_ofSeq fun j : ℕ ↦ (if 1 ≤ j then 1 else 0 : ZMod 2) := by
      funext n
      simp only [cubAL_ofSeq]
      by_cases h0 : n 0 = 0
      · simp [h0]
      · have h1 : 1 ≤ n 0 := Nat.one_le_iff_ne_zero.2 h0
        simp [h0, h1]
    rw [← heq]
    exact h
  have h := exAO_prod_isAuto _ _ hu hv
  have heq : (fun z : Fin 2 → ℕ ↦ (if z 0 = 0 then 1 else 0 : ZMod 2) *
      (if 1 ≤ z 1 then 1 else 0 : ZMod 2)) =
      fun z : Fin 2 → ℕ ↦ (if 1 ≤ z 1 ∧ z 0 = 0 then 1 else 0 : ZMod 2) := by
    funext z
    by_cases h0 : z 0 = 0 <;> by_cases h1 : 1 ≤ z 1 <;> simp [h0, h1]
  rw [← heq]
  exact h

/-- **Density-back as a bounded affine sum** (tex 4137). If `(n, r) ↦ [y^r] C_n mod 2` is
automatic, so is the coefficient array `(r, N) ↦ [y^r ζ^N] ρ mod 2` of the density:
`[y^r ζ^N] ρ ≡ [N ≥ 1][r = 0] + Σ_{n=1}^{N} [y^r] C_n · binom(N+n-1, N-n)`. -/
theorem exAO_rho_auto_of_C
    (h : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_C (z 0)).coeff (z 1) : ℤ) : ZMod 2))) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦
      ((MvPowerSeries.coeff (lowT_mono (z 0) (z 1)) exAO_rho : ℤ) : ZMod 2)) := by
  set V : (Fin 2 → ℕ) → ZMod 2 :=
    fun z ↦ (((exAE_C (z 0)).coeff (z 1) : ℤ) : ZMod 2) with hV
  have hW : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ∑ n ∈ Finset.Icc 1 (z 1),
      (((exAE_C n).coeff (z 0) : ℤ) : ZMod 2) *
        (Nat.choose (z 1 + n - 1) (z 1 - n) : ZMod 2)) := by
    refine exAO_bsum_isAuto (exAO_extZ V) exAO_binTwo ?_ exAO_binTwo_isAuto
      (.inter (.nonneg (exAO_form (-1) 0 0 1)) (.nonneg (exAO_form 0 0 1 (-1))))
      (exAO_form 0 0 0 1) (exAO_form 0 1 0 0) (exAO_form (-1) 0 1 1) (exAO_form 0 0 1 (-1))
      1 2 (fun z ↦ Finset.Icc 1 (z 1)) ?_ ?_ ?_ _ ?_
    · rw [exAO_extZ_restrict]
      exact h
    · intro z x
      simp only [cubAM_Holds, exAO_formEval_triple, Finset.mem_Icc]
      omega
    · intro z x hx
      rw [Finset.mem_Icc] at hx
      omega
    · intro z x hx L hL
      rw [Finset.mem_Icc] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> rw [exAO_formEval_triple] <;>
        constructor <;> omega
    · intro z
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      have e1 : cubAM_formEval (exAO_form 0 0 0 1) ![z 0, z 1, x] = ((x : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      have e2 : cubAM_formEval (exAO_form 0 1 0 0) ![z 0, z 1, x] = ((z 0 : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      have e3 : cubAM_formEval (exAO_form (-1) 0 1 1) ![z 0, z 1, x] =
          ((z 1 + x - 1 : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        omega
      have e4 : cubAM_formEval (exAO_form 0 0 1 (-1)) ![z 0, z 1, x] =
          ((z 1 - x : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        omega
      rw [e1, e2, e3, e4, exAO_extZ_natCast, exAO_binTwo_natCast]
      rfl
  have hsum := cubAL_isAuto_map₂ (fun a b : ZMod 2 ↦ a + b) exAO_geom_term_isAuto hW
  have heq : (fun z : Fin 2 → ℕ ↦ (if 1 ≤ z 1 ∧ z 0 = 0 then 1 else 0 : ZMod 2) +
      ∑ n ∈ Finset.Icc 1 (z 1), (((exAE_C n).coeff (z 0) : ℤ) : ZMod 2) *
        (Nat.choose (z 1 + n - 1) (z 1 - n) : ZMod 2)) =
      fun z : Fin 2 → ℕ ↦
        ((MvPowerSeries.coeff (lowT_mono (z 0) (z 1)) exAO_rho : ℤ) : ZMod 2) := by
    funext z
    exact (exAO_rho_mod_two (z 0) (z 1)).symm
  rw [← heq]
  exact hsum

/-! ### Step 3: the substitution `y = w²` -/

/-- **The substitution `y = w²` as a bounded affine sum** (tex 4137: "the substitution
`y = w²` and the elementary prefactors are affine operations of the same kind"). If the
coefficient array `(r, N) ↦ [y^r ζ^N] ρ mod 2` is automatic, so is the density array
`(m, N) ↦ c_{m,N} = [w^m ζ^N] ρ(w², ζ) mod 2`: `c_{m,N} = Σ_{r : 2r = m} [y^r ζ^N] ρ`. -/
theorem exAO_density_auto_of_rho
    (h : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦
      ((MvPowerSeries.coeff (lowT_mono (z 0) (z 1)) exAO_rho : ℤ) : ZMod 2))) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ ((exAO_c (z 0) (z 1) : ℤ) : ZMod 2)) := by
  set g : (Fin 2 → ℕ) → ZMod 2 :=
    fun z ↦ ((MvPowerSeries.coeff (lowT_mono (z 0) (z 1)) exAO_rho : ℤ) : ZMod 2) with hg
  refine exAO_bsum_isAuto (exAO_extZ g) (fun _ _ ↦ 1) ?_ (cubAL_isAuto_const 1)
    (.eqZero (exAO_form 0 1 0 (-2)))
    (exAO_form 0 0 0 1) (exAO_form 0 0 1 0) (exAO_form 0 0 0 0) (exAO_form 0 0 0 0) 1 1
    (fun z ↦ (Finset.range (z 0 + 1)).filter fun x ↦ 2 * x = z 0) ?_ ?_ ?_ _ ?_
  · rw [exAO_extZ_restrict]
    exact h
  · intro z x
    simp only [cubAM_Holds, exAO_formEval_triple, Finset.mem_filter, Finset.mem_range]
    omega
  · intro z x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    omega
  · intro z x hx L hL
    rw [Finset.mem_filter, Finset.mem_range] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl <;> rw [exAO_formEval_triple] <;>
      constructor <;> omega
  · intro z
    have hterm : ∀ x : ℕ,
        exAO_extZ g (cubAM_formEval (exAO_form 0 0 0 1) ![z 0, z 1, x])
          (cubAM_formEval (exAO_form 0 0 1 0) ![z 0, z 1, x]) * (1 : ZMod 2) =
        ((MvPowerSeries.coeff (lowT_mono x (z 1)) exAO_rho : ℤ) : ZMod 2) := by
      intro x
      have e1 : cubAM_formEval (exAO_form 0 0 0 1) ![z 0, z 1, x] = ((x : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      have e2 : cubAM_formEval (exAO_form 0 0 1 0) ![z 0, z 1, x] = ((z 1 : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      rw [e1, e2, exAO_extZ_natCast, mul_one]
      rfl
    simp only [hterm]
    by_cases hm : Even (z 0)
    · obtain ⟨r, hr⟩ := hm
      have hfil : ((Finset.range (z 0 + 1)).filter fun x ↦ 2 * x = z 0) = {r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        omega
      rw [hfil, Finset.sum_singleton, hr, ← two_mul, exAO_c_two_mul]
    · have hfil : ((Finset.range (z 0 + 1)).filter fun x ↦ 2 * x = z 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
          not_and]
        intro _ hx
        exact hm ⟨x, by omega⟩
      rw [hfil, Finset.sum_empty, exAO_c_odd _ _ hm, Int.cast_zero]

/-! ### The unscaled arrays are not automatic modulo two -/

/-- The coefficient array `(r, N) ↦ [y^r ζ^N] ρ mod 2` of the density in the variables
`(y, ζ)` is not jointly 2-automatic. -/
theorem exAO_rho_not_auto_two :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦
      ((MvPowerSeries.coeff (lowT_mono (z 0) (z 1)) exAO_rho : ℤ) : ZMod 2)) :=
  fun h ↦ exAO_density_not_auto_two (exAO_density_auto_of_rho h)

/-- The coefficient array `(n, r) ↦ [y^r] C_n mod 2` of the moment polynomials `C_n` is not
jointly 2-automatic. -/
theorem exAO_C_not_auto_two :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_C (z 0)).coeff (z 1) : ℤ) : ZMod 2)) :=
  fun h ↦ exAO_rho_not_auto_two (exAO_rho_auto_of_C h)

/-- **The unscaled coefficient array of `B_n` is not automatic modulo two** (paper tex 4137:
"If the unscaled coefficient array of `B_n` were automatic modulo two, so would be the
coefficient array of (field:density-back) after `y = w²` [...] contradicting
(field:exposed)"): the array `(n, k) ↦ [y^k] B_n mod 2` has an infinite binary kernel. -/
theorem exAO_B_not_auto_two :
    ¬cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2)) :=
  fun h ↦ exAO_C_not_auto_two (exAO_C_auto_of_B h)

/-! ### Step 4: odd affine coordinates -/

/-- The degree bound `deg B_n ≤ 2n` for every `n` (for `n = 0` by the convention `B_0 = 0`). -/
theorem exAO_B_natDegree_le (n : ℕ) : (exAE_B n).natDegree ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [exAO_B_zero, natDegree_zero]
  · exact (exAE_height_divisibility n hn).2

/-- **Odd affine coordinates are invertible modulo two** (tex 4137: "For odd `c`, the affine
map `y = a + cX` is invertible modulo two; the inverse binomial change of polynomial basis is
another bounded affine sum since the degree is at most `2n`"). If `c` is odd and the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2` is automatic, then the unscaled array
`(n, k) ↦ [y^k] B_n mod 2` is automatic. -/
theorem exAO_B_auto_of_affine (a c : ℤ) (hc : Odd c)
    (h : cubAL_IsAuto (fun z : Fin 2 → ℕ ↦
      ((((exAE_B (z 0)).comp (C a + C c * X)).coeff (z 1) : ℤ) : ZMod 2))) :
    cubAL_IsAuto (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2)) := by
  rcases Int.even_or_odd a with ha | ha
  · have heq : (fun z : Fin 2 → ℕ ↦ (((exAE_B (z 0)).coeff (z 1) : ℤ) : ZMod 2)) =
        fun z : Fin 2 → ℕ ↦
          ((((exAE_B (z 0)).comp (C a + C c * X)).coeff (z 1) : ℤ) : ZMod 2) :=
      funext fun z ↦ exAO_even_shift_coeff (exAE_B (z 0)) a c ha hc (z 1)
    rw [heq]
    exact h
  · set A : (Fin 2 → ℕ) → ZMod 2 := fun z ↦
      ((((exAE_B (z 0)).comp (C a + C c * X)).coeff (z 1) : ℤ) : ZMod 2) with hA
    refine exAO_bsum_isAuto (exAO_extZ A) exAO_binTwo ?_ exAO_binTwo_isAuto
      (.nonneg (exAO_form 0 2 0 (-1)))
      (exAO_form 0 1 0 0) (exAO_form 0 0 0 1) (exAO_form 0 0 0 1) (exAO_form 0 0 1 0) 2 2
      (fun z ↦ Finset.range (2 * z 0 + 1)) ?_ ?_ ?_ _ ?_
    · rw [exAO_extZ_restrict]
      exact h
    · intro z x
      simp only [cubAM_Holds, exAO_formEval_triple, Finset.mem_range]
      omega
    · intro z x hx
      rw [Finset.mem_range] at hx
      omega
    · intro z x hx L hL
      rw [Finset.mem_range] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> rw [exAO_formEval_triple] <;>
        constructor <;> omega
    · intro z
      rw [exAO_odd_shift_coeff (exAE_B (z 0)) (2 * z 0) (exAO_B_natDegree_le (z 0)) a c ha hc]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have e1 : cubAM_formEval (exAO_form 0 1 0 0) ![z 0, z 1, x] = ((z 0 : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      have e2 : cubAM_formEval (exAO_form 0 0 0 1) ![z 0, z 1, x] = ((x : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      have e4 : cubAM_formEval (exAO_form 0 0 1 0) ![z 0, z 1, x] = ((z 1 : ℕ) : ℤ) := by
        rw [exAO_formEval_triple]
        ring
      rw [e1, e2, e4, exAO_extZ_natCast, exAO_binTwo_natCast]
      rfl

/-! ### The negative half -/

/-- **Theorem field:affine-dichotomy, negative half** (paper tex 872-878, inventory J81 (a);
proof tex 4130-4137, inventory J133). For all integers `a, c` with `c` ODD and every `p ≥ 1`,
the array `(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is NOT jointly 2-automatic: its binary kernel
is infinite. (Index `0` is `n`, index `1` is `j`; the row `n = 0`, which the paper does not
use, is zero by the convention `B_0 = 0`.) Equivalently: if the array is automatic, then `c`
is even, which is the direction "only if" of the criterion. -/
theorem exAO_affine_not_auto (a c : ℤ) (hc : Odd c) (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  intro h
  have hdvd : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
  have h2 := cubAL_isAuto_comp (ZMod.castHom hdvd (ZMod 2)) h
  simp only [map_intCast] at h2
  exact exAO_B_not_auto_two (exAO_B_auto_of_affine a c hc h2)

/-- The negative half on the paper's range `n ≥ 1` (independent of the convention `B_0 = 0`):
for odd `c` and `p ≥ 1` the array `(n, j) ↦ [X^j] B_{n+1}(a + cX) mod 2^p` is not jointly
2-automatic. -/
theorem exAO_affine_not_auto_succ (a c : ℤ) (hc : Odd c) (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0 + 1)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  intro h
  refine exAO_affine_not_auto a c hc p hp (exAO_unshift_isAuto _ (fun j ↦ ?_) h)
  simp only [Matrix.cons_val_zero, exAO_B_zero, zero_comp, coeff_zero, Int.cast_zero]

/-- The direction "only if" of Theorem field:affine-dichotomy (a): if the array
`(n, j) ↦ [X^j] B_n(a + cX) mod 2^p` is jointly 2-automatic for some `p ≥ 1`, then `c` is
even. -/
theorem exAO_affine_even_of_auto (a c : ℤ) (p : ℕ) (hp : 1 ≤ p)
    (h : cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (C a + C c * X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p)))) :
    Even c := by
  by_contra hc
  exact exAO_affine_not_auto a c (Int.not_even_iff_odd.1 hc) p hp h

/-- The unscaled coefficient array `(n, k) ↦ [y^k] B_n mod 2^p` is not jointly 2-automatic
for any `p ≥ 1` (the case `a = 0`, `c = 1` of the negative half; paper tex 880: "The criterion
does not assert automaticity of the unscaled moment array"). -/
theorem exAO_B_not_auto (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      (((exAE_B (nj 0)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have h := exAO_affine_not_auto 0 1 odd_one p hp
  have hX : (C (0 : ℤ) + C (1 : ℤ) * X : ℤ[X]) = X := by
    rw [C_0, C_1, zero_add, one_mul]
  simpa only [hX, comp_X] using h

/-- **The unscaled array `β_{n,j}` is not automatic** (paper tex 4103, inventory J128, second
half: "the corresponding unscaled array is not"). With
`B_n(y) = Σ_j β_{n,j} (1-y)^j`, i.e. `β_{n,j} = [X^j] B_n(1 - X)`, the array
`(n, j) ↦ β_{n,j} mod 2^p` is not jointly 2-automatic for any `p ≥ 1` (the case `a = 1`,
`c = -1` of the negative half). -/
theorem exAO_beta_not_auto (p : ℕ) (hp : 1 ≤ p) :
    ¬cubAL_IsAuto (fun nj : Fin 2 → ℕ ↦
      ((((exAE_B (nj 0)).comp (1 - X)).coeff (nj 1) : ℤ) : ZMod (2 ^ p))) := by
  have h := exAO_affine_not_auto 1 (-1) (Odd.neg odd_one) p hp
  have hX : (C (1 : ℤ) + C (-1 : ℤ) * X : ℤ[X]) = 1 - X := by
    rw [C_1, C_neg, C_1]
    ring
  simpa only [hX] using h

end Ising3D
