import Ising.PaperII.Moments.Tori.Torus
import Ising.PaperII.Moments.Tori.Partition
import Ising.PaperII.Moments.Transforms.Binom
import Ising.PaperII.Moments.Measures.Moments

/-!
# Stage ExAH: power sums of the torus zeros and the moments of the folded torus measures

Tex 534-538 and 551-557 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* `exAH_power_sums` (first expression of (ons:power-sums)): for `K ≥ 0`,
  `N_L^{-1} Σ_j ζ_{L,j}^{-m} = q_{L,m}(y)`, `y = e^{-4K}`, where `ζ_{L,j}` are the zeros of
  `Q_L^mag(y, ·)` and `q_{L,m}` is the polynomial `exAH_qL L m`.
* `exAH_nuL_isProbabilityMeasure`, `exAH_nuL_support`: `ν_{L,K}` is a probability measure, carried
  by `[0, 1]` when `K ≥ 0`; `exAH_integral_nuL`: integrals against it are averages over the
  folded zeros.
* `exAH_torus_moment_qL`: `4^n ∫ λ^n dν_{L,K} = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m)
  q_{L,m}(y)` for EVERY torus ("reciprocity and the binomial expansion of
  `(2 + ζ + ζ^{-1})^n`"), and `exAH_moment_power` (ons:moment-power): the same with the stable
  polynomials `q_m` as soon as `L ≥ 2n` (the paper: "for all `L` sufficiently large relative to
  `n`").
* `exAH_q_eval`: `q_m(e^{-4K}) = -m b_m(K)`, the bridge to the Mayer coefficients of the library
  (from `exAE_q_map` and `isoFld_mayerCoeff_eq`).
-/

open Polynomial MeasureTheory
open scoped ENNReal PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### Evaluation of the moment polynomials -/

/-- Evaluating an integer polynomial at a real point through `ℚ[y]`. -/
theorem exAH_aeval_map_int (p : ℤ[X]) (x : ℝ) :
    aeval x (p.map (Int.castRingHom ℚ)) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1

/-- `q_m(e^{-4K}) = -m b_m(K)` for every real `K`: the value of the moment polynomial is minus
`m` times the Mayer coefficient of the library. -/
theorem exAH_q_eval (m : ℕ) (K : ℝ) :
    aeval (exAE_y K) (exAE_q m) = -(m : ℝ) * mayerCoeff m K := by
  rw [← exAH_aeval_map_int, exAE_q_map, map_smul, exAE_y, ← isoFld_mayerCoeff_eq, Rat.smul_def]
  push_cast
  ring

/-! ### The logarithm of `Q_L` and the power sums of its zeros -/

/-- `m [t^m] log Q_L^mag(y, t) = -N_L q_{L,m}(y)` at `y = e^{-4K}`, for `m = n + 1 ≥ 1` and every
real `K`. -/
theorem exAH_logCoeff_QR (L : ℕ) [NeZero L] (K : ℝ) (n : ℕ) :
    anisoBS_logCoeff (exAH_QR L K) (n + 1) * ((n : ℝ) + 1) =
      -((L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L (n + 1))) := by
  set ψ : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) (exAE_y K) with hψ
  set q : (ℤ[X])⟦X⟧ := ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) - 1 with hq
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [hq, map_sub, exAH_Q_constantCoeff, map_one, sub_self]
  have hmap : PowerSeries.map ψ q = ((exAH_QR L K : ℝ[X]) : ℝ⟦X⟧) - 1 := by
    rw [hq, map_sub, map_one, exAH_QR, Polynomial.polynomial_map_coe]
  have h1 : (1 : (ℤ[X])⟦X⟧) + q = ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq]
    ring
  have h2 : d⁄dX q = ((derivative (exAH_Q L) : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := by
    rw [hq, map_sub, PowerSeries.derivative_coe]
    simp
  have h := quickLc_coeff_log_subst_map ψ hq0 n
  rw [hmap, h1, h2] at h
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [anisoBS_logCoeff, h, exAH_qL, map_neg, map_smul, exAH_aeval_map_int, Polynomial.coe_mul,
    Polynomial.coe_X, mul_assoc, PowerSeries.coeff_succ_X_mul, Rat.smul_def, aeval_def, hψ,
    coe_eval₂RingHom]
  have e : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext_int _ _
  rw [e]
  push_cast
  field_simp

/-- For a factorisation `Q_L^mag(y, t) = Π_i (1 - c_i t)`, the power sums of the `c_i` have real
parts `Σ_i Re c_i^m = N_L q_{L,m}(y)`, `m ≥ 1`. -/
theorem exAH_sum_re_pow (L : ℕ) [NeZero L] (K : ℝ) (c : Fin (L ^ 3) → ℂ)
    (hfac : (exAH_QR L K).map (algebraMap ℝ ℂ) = ∏ i, (1 - C (c i) * X)) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i, ((c i) ^ m).re = (L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 := anisoBS_poly_logCoeff_eq hfac (n + 1) (by omega)
  have h2 := exAH_logCoeff_QR L K n
  rw [h1] at h2
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast at h2
  field_simp at h2
  linarith

/-- The zeros of the real polynomial `Q_L^mag(e^{-4K}, ·)` are closed under complex
conjugation. -/
theorem exAH_zeros_conj (L : ℕ) [NeZero L] (K : ℝ) :
    (exAH_zeros L K).map (starRingEnd ℂ) = exAH_zeros L K := by
  rw [exAH_zeros, aroots_def]
  set Q : ℂ[X] := (exAH_QR L K).map (algebraMap ℝ ℂ) with hQ
  have h : Q.map (starRingEnd ℂ) = Q := by
    rw [hQ, Polynomial.map_map,
      show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from
        RingHom.ext fun x ↦ Complex.conj_ofReal x]
  calc Q.roots.map (starRingEnd ℂ) = (Q.map (starRingEnd ℂ)).roots :=
        ((IsAlgClosed.splits Q).roots_map _).symm
    _ = Q.roots := by rw [h]

/-- **Power sums of the zeros (ons:power-sums), first expression.** For `K ≥ 0` and `m ≥ 1`,
`Σ_j ζ_{L,j}^{-m} = N_L q_{L,m}(y)` with `y = e^{-4K}`: the normalised inverse power sums of the
zeros of `Q_L^mag(y, ·)` are the values of the polynomials `q_{L,m}`. -/
theorem exAH_power_sums (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (m : ℕ) (hm : 1 ≤ m) :
    ((exAH_zeros L K).map fun ζ ↦ (ζ⁻¹) ^ m).sum =
      (((L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L m) : ℝ) : ℂ) := by
  set s : ℂ := ((exAH_zeros L K).map fun ζ ↦ (ζ⁻¹) ^ m).sum with hs
  have hconj : (starRingEnd ℂ) s = s := by
    rw [hs, map_multiset_sum, Multiset.map_map]
    conv_rhs => rw [← exAH_zeros_conj L K, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ζ _ ↦ ?_)
    simp
  have hre : s.re = (L : ℝ) ^ 3 * aeval (exAE_y K) (exAH_qL L m) := by
    obtain ⟨c, -, hfac, hz⟩ := exAH_QR_exists_roots L K hK
    rw [← exAH_sum_re_pow L K c hfac m hm, hs, hz, Multiset.map_map, ← Complex.re_sum,
      Finset.sum_eq_multiset_sum]
    refine congrArg Complex.re (congrArg Multiset.sum (Multiset.map_congr rfl fun i _ ↦ ?_))
    simp
  rw [← hre]
  exact (Complex.conj_eq_iff_re.1 hconj).symm

/-! ### Sums of Dirac masses on the line -/

/-- Every real function is integrable against a finite sum of Dirac masses on the line, and its
integral is the sum of its values. -/
theorem exAH_multiset_dirac_integral (s : Multiset ℝ) (f : ℝ → ℝ) :
    Integrable f (s.map Measure.dirac).sum ∧
      ∫ x, f x ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    exact ⟨ha.add_measure ih.1, by rw [integral_add_measure ha ih.1, integral_dirac, ih.2]⟩

/-- A finite sum of Dirac masses on the line has total mass the number of points. -/
theorem exAH_multiset_dirac_univ (s : Multiset ℝ) :
    (s.map Measure.dirac).sum Set.univ = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_comm]

/-- A finite sum of Dirac masses gives no mass to a measurable set containing none of the
points. -/
theorem exAH_multiset_dirac_null (s : Multiset ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (h : ∀ x ∈ s, x ∉ A) : (s.map Measure.dirac).sum A = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, _root_.add_apply]
    rw [ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx), Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem (h a (Multiset.mem_cons_self a s))]
    simp

/-! ### The folded torus measures -/

/-- The folded empirical measure as a normalised sum of Dirac masses at the folded zeros. -/
theorem exAH_nuL_eq (L : ℕ) [NeZero L] (K : ℝ) :
    exAH_nuL L K = ((L : ℝ≥0∞) ^ 3)⁻¹ •
      (((exAH_zeros L K).map exAH_fold).map Measure.dirac).sum := by
  rw [exAH_nuL, Multiset.map_map]
  rfl

/-- `ν_{L,K}` is a probability measure (for every real `K`: the polynomial `Q_L^mag(e^{-4K}, ·)`
has `N_L` complex zeros). -/
theorem exAH_nuL_isProbabilityMeasure (L : ℕ) [NeZero L] (K : ℝ) :
    IsProbabilityMeasure (exAH_nuL L K) := by
  refine ⟨?_⟩
  rw [exAH_nuL_eq, _root_.smul_apply, exAH_multiset_dirac_univ, Multiset.card_map,
    exAH_zeros_card, smul_eq_mul]
  push_cast
  refine ENNReal.inv_mul_cancel ?_ ?_
  · exact pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top L)

/-- The fold of a point of the unit circle lies in `[0, 1]`. -/
theorem exAH_fold_mem_Icc (z : ℂ) (hz : ‖z‖ = 1) : exAH_fold z ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (Complex.abs_re_le_norm z)
  rw [hz] at h
  rw [exAH_fold, Set.mem_Icc]
  constructor <;> linarith [h.1, h.2]

/-- For `K ≥ 0` the measure `ν_{L,K}` is carried by `[0, 1]`. -/
theorem exAH_nuL_support (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    exAH_nuL L K (Set.Icc 0 1)ᶜ = 0 := by
  rw [exAH_nuL_eq, _root_.smul_apply, exAH_multiset_dirac_null _ _ measurableSet_Icc.compl,
    smul_zero]
  intro x hx
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 hx
  exact fun h ↦ h (exAH_fold_mem_Icc ζ (exAH_zeros_norm L K hK ζ hζ))

/-- Integrals against `ν_{L,K}` are averages over the folded zeros:
`∫ f dν_{L,K} = N_L^{-1} Σ_j f(cos²(θ_{L,j}/2))`. -/
theorem exAH_integral_nuL (L : ℕ) [NeZero L] (K : ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(exAH_nuL L K) =
      ((exAH_zeros L K).map fun ζ ↦ f (exAH_fold ζ)).sum / (L : ℝ) ^ 3 := by
  rw [exAH_nuL_eq, integral_smul_measure, (exAH_multiset_dirac_integral _ f).2,
    Multiset.map_map]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, smul_eq_mul,
    Function.comp_def]
  rw [div_eq_inv_mul]

/-! ### The moments of the folded torus measures -/

/-- The fold of the inverse of a point of the unit circle is the fold of the point. -/
theorem exAH_fold_inv (c : ℂ) (hc : ‖c‖ = 1) : exAH_fold c⁻¹ = (1 + c.re) / 2 := by
  rw [exAH_fold, Complex.inv_re, Complex.normSq_eq_norm_sq, hc]
  simp

/-- **Moments of the folded torus measure, every torus.** For `K ≥ 0`, every `L ≥ 1` and every
`n`, `4^n ∫ λ^n dν_{L,K} = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_{L,m}(y)` with
`y = e^{-4K}`: reciprocity and the binomial expansion of `(2 + ζ + ζ^{-1})^n`. -/
theorem exAH_torus_moment_qL (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nuL L K) =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAH_qL L m) := by
  obtain ⟨c, hc, hfac, hz⟩ := exAH_QR_exists_roots L K hK
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hterm : ∀ i : Fin (L ^ 3), exAH_fold (c i)⁻¹ ^ n = (4 : ℝ)⁻¹ ^ n *
      ((Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * ((c i) ^ m).re) := by
    intro i
    rw [exAH_fold_inv (c i) (hc i)]
    exact exAA_circle_identity ⟨c i, mem_sphere_zero_iff_norm.2 (hc i)⟩ n
  have hsum : ((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n).sum =
      ∑ i : Fin (L ^ 3), exAH_fold (c i)⁻¹ ^ n := by
    rw [hz, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  have hinner : ∀ m ∈ Finset.Icc 1 n, ∑ i : Fin (L ^ 3),
      (Nat.choose (2 * n) (n + m) : ℝ) * ((c i) ^ m).re =
        (L : ℝ) ^ 3 * ((Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAH_qL L m)) := by
    intro m hm
    rw [← Finset.mul_sum, exAH_sum_re_pow L K c hfac m (Finset.mem_Icc.1 hm).1]
    ring
  have hS : ∑ i : Fin (L ^ 3), exAH_fold (c i)⁻¹ ^ n = (4 : ℝ)⁻¹ ^ n * ((L : ℝ) ^ 3 *
      ((Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAH_qL L m))) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h4 : (4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [exAH_integral_nuL, hsum, hS, mul_div_assoc, mul_div_cancel_left₀ _ hL0, ← mul_assoc, h4,
    one_mul]

/-- **(ons:moment-power).** For `K ≥ 0` and every torus of side `L ≥ 2n`,
`4^n ∫ λ^n dν_{L,K} = binom(2n, n) + 2 Σ_{m=1}^n binom(2n, n+m) q_m(y)`, `y = e^{-4K}`. -/
theorem exAH_moment_power (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hL : 2 * n ≤ L) :
    (4 : ℝ) ^ n * ∫ t, t ^ n ∂(exAH_nuL L K) =
      (Nat.centralBinom n : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose (2 * n) (n + m) : ℝ) * aeval (exAE_y K) (exAE_q m) := by
  rw [exAH_torus_moment_qL L K hK n]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.1 hm
  rw [exAH_torus_stab m L hm'.1 (by omega), exAH_aeval_map_int]

end

end Ising3D
