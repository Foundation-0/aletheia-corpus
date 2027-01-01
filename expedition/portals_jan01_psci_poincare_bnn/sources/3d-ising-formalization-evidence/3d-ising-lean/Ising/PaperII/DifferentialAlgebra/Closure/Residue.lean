import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.PaperII.Arithmetic.CyclotomicNorms.Descent

set_option autoImplicit false

/-!
# Primitives of rational functions and the additive group (stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.222-252 (the general arguments behind the
audit entries I.28, I.29, I.30).

* `p2R_expandAt ρ`: the expansion of a rational function at the point `ρ`, in `K((ξ - ρ))`;
  `p2R_residue ρ`: the coefficient of `(ξ - ρ)⁻¹`.
* `p2R_residue_deriv`: the derivative of a Laurent series, in particular of a rational
  function, has zero residue; `p2R_residue_logDeriv`: the residue of `N'/N` at `ρ` is the
  multiplicity of `ρ` as a zero of `N`.
* `p2R_no_rational_primitive`: for a nonconstant polynomial `N` over a field of characteristic
  zero and `c ≠ 0` the function `c N'/N` has no rational primitive.
* `p2R_transcendental_of_no_primitive`: if `δ f` lies in the differential field `F` and no element
  of `F` has derivative `δ f`, then `f` is transcendental over `F` (averaging the conjugates of
  an algebraic `f` gives a primitive in `F`).
* `p2R_primitive_isPicardVessiot`, `p2R_primitive_dGal`: in that case `F(f)` is a Picard–Vessiot
  extension of `F` for the system `Y' = [[0, δf], [0, 0]] Y`, and its differential Galois group is
  the additive group of the field of constants, `c` acting by `f ↦ f + c`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

universe u

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-! ## Expansions of rational functions and residues -/

section Residue

variable {K : Type u} [Field K]

/-- The expansion at `ρ` of polynomials is injective (characteristic zero). -/
theorem p2R_aeval_x_injective [CharZero K] (ρ : K) :
    Function.Injective (Polynomial.aeval (p2R_laurent K ρ).x : K[X] →ₐ[K] (p2R_laurent K ρ).K) :=
  transcendental_iff_injective.mp (p2R_x_transcendental _)

/-- **The expansion of a rational function at the point `ρ`**, a Laurent series in `ξ - ρ`. -/
def p2R_expandAt [CharZero K] (ρ : K) : RatFunc K →+* (p2R_laurent K ρ).K :=
  IsFractionRing.lift (g := ((Polynomial.aeval (p2R_laurent K ρ).x :
    K[X] →ₐ[K] (p2R_laurent K ρ).K) : K[X] →+* (p2R_laurent K ρ).K)) (p2R_aeval_x_injective ρ)

/-- The expansion of a polynomial `p(ξ)` is `p(ρ + (ξ - ρ))`. -/
theorem p2R_expandAt_algebraMap [CharZero K] (ρ : K) (p : K[X]) :
    p2R_expandAt ρ (algebraMap K[X] (RatFunc K) p) =
      Polynomial.aeval (p2R_laurent K ρ).x p :=
  IsFractionRing.lift_algebraMap _ p

/-- The expansion commutes with `d/dξ`. -/
theorem p2R_expandAt_deriv [CharZero K] (ρ : K) (a : RatFunc K) :
    p2R_expandAt ρ (cubAX_abs_ratDeriv K a) = (p2R_laurent K ρ).d (p2R_expandAt ρ a) := by
  have hp : ∀ p : K[X], p2R_expandAt ρ (cubAX_abs_ratDeriv K (algebraMap K[X] (RatFunc K) p)) =
      (p2R_laurent K ρ).d (p2R_expandAt ρ (algebraMap K[X] (RatFunc K) p)) := by
    intro p
    rw [cubAX_abs_ratDeriv_algebraMap, p2R_expandAt_algebraMap, p2R_expandAt_algebraMap,
      Derivation.map_aeval, (p2R_laurent K ρ).d_x, smul_eq_mul, mul_one]
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) a
  have hq0 : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hq
    (IsFractionRing.injective K[X] (RatFunc K) (by rw [h0, map_zero]))
  set P := algebraMap K[X] (RatFunc K) p with hP
  set Q := algebraMap K[X] (RatFunc K) q with hQ
  have h1 : P / Q * Q = P := div_mul_cancel₀ P hq0
  have h2 := congrArg (fun r ↦ p2R_expandAt ρ (cubAX_abs_ratDeriv K r)) h1
  have h3 := congrArg (fun r ↦ (p2R_laurent K ρ).d (p2R_expandAt ρ r)) h1
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add] at h2 h3
  rw [hp p, hp q] at h2
  have h4 : p2R_expandAt ρ Q ≠ 0 := (map_ne_zero _).mpr hq0
  refine mul_left_cancel₀ h4 ?_
  linear_combination h2 - h3

/-- The elements of the subfield `K(ξ)` of `K((ξ - ρ))` are the expansions of the rational
functions. -/
theorem p2R_mem_rat_iff [CharZero K] (ρ : K) (a : (p2R_laurent K ρ).K) :
    a ∈ p2R_rat (p2R_laurent K ρ) ↔ ∃ r : RatFunc K, p2R_expandAt ρ r = a := by
  constructor
  · intro ha
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K a).mp ha
    refine ⟨algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q, ?_⟩
    rw [map_div₀, p2R_expandAt_algebraMap, p2R_expandAt_algebraMap, hpq]
  · rintro ⟨r, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) r
    rw [map_div₀, p2R_expandAt_algebraMap, p2R_expandAt_algebraMap]
    exact (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨p, q, rfl⟩

/-- **The residue** at `ρ`: the coefficient of `(ξ - ρ)⁻¹`. -/
def p2R_residue (ρ : K) (f : (p2R_laurent K ρ).K) : K :=
  HahnSeries.coeff (Γ := ℤ) (R := K) f (-1)

/-- **Derivatives have zero residue** (audit I.28, l.229-230). -/
theorem p2R_residue_deriv (ρ : K) (f : (p2R_laurent K ρ).K) :
    p2R_residue ρ ((p2R_laurent K ρ).d f) = 0 := by
  refine (p2R_lsD_coeff (E := K) (R := K) f (-1)).trans ?_
  rw [neg_add_cancel, zero_smul]

/-- The residue is additive. -/
theorem p2R_residue_add (ρ : K) (f g : (p2R_laurent K ρ).K) :
    p2R_residue ρ (f + g) = p2R_residue ρ f + p2R_residue ρ g :=
  rfl

/-- A power series in `ξ - ρ` has zero residue. -/
theorem p2R_residue_ofPS (ρ : K) (G : K⟦X⟧) : p2R_residue ρ (p2R_ofPS K ρ G) = 0 := by
  change (HahnSeries.ofPowerSeries ℤ K G).coeff (-1) = 0
  rw [PowerSeries.coeff_coe]
  simp

/-- Constants come out of the residue. -/
theorem p2R_residue_smul (ρ c : K) (f : (p2R_laurent K ρ).K) :
    p2R_residue ρ (c • f) = c * p2R_residue ρ f :=
  rfl

/-- The expansion of a polynomial at `ρ` is the power series `g(ρ + X)`, `X = ξ - ρ`. -/
theorem p2R_aeval_x_ofPS (ρ : K) (g : K[X]) :
    Polynomial.aeval (p2R_laurent K ρ).x g =
      p2R_ofPS K ρ (Polynomial.aeval (PowerSeries.C ρ + PowerSeries.X) g) := by
  rw [← p2R_ofPS_x, Polynomial.aeval_algHom_apply]

/-- **The residue of a logarithmic derivative** (audit I.28, l.225-227): for a nonzero polynomial
`N` the residue of `N'/N` at `ρ` is the multiplicity of `ρ` as a zero of `N`. -/
theorem p2R_residue_logDeriv [CharZero K] (ρ : K) (N : K[X]) (hN : N ≠ 0) :
    p2R_residue ρ (p2R_expandAt ρ (algebraMap K[X] (RatFunc K) (Polynomial.derivative N) /
      algebraMap K[X] (RatFunc K) N)) = (N.rootMultiplicity ρ : K) := by
  set 𝒦 := p2R_laurent K ρ with h𝒦
  obtain ⟨g, hg, hgr⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hN ρ
  set e := N.rootMultiplicity ρ with he
  have hinj := p2R_aeval_x_injective ρ
  -- the local parameter
  set τ : 𝒦.K := Polynomial.aeval 𝒦.x (Polynomial.X - Polynomial.C ρ) with hτ
  have hτ0 : τ ≠ 0 := fun h0 ↦ Polynomial.X_sub_C_ne_zero ρ (hinj (by rw [map_zero]; exact h0))
  have hτs : τ = p2R_ofPS K ρ PowerSeries.X := by
    rw [hτ, p2R_aeval_x_ofPS, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      ← PowerSeries.C_eq_algebraMap, add_sub_cancel_left]
  -- the cofactor is a unit among the power series
  set G : K⟦X⟧ := Polynomial.aeval (PowerSeries.C ρ + PowerSeries.X) g with hG
  have hGs : Polynomial.aeval 𝒦.x g = p2R_ofPS K ρ G := p2R_aeval_x_ofPS ρ g
  have hG0 : PowerSeries.constantCoeff G ≠ 0 := by
    have h1 : PowerSeries.constantCoeff G = g.eval ρ := by
      have h2 : ∀ q : K[X], PowerSeries.constantCoeff
          (Polynomial.aeval (PowerSeries.C ρ + PowerSeries.X : K⟦X⟧) q) = q.eval ρ := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
        | monomial n a => simp
      exact h2 g
    rw [h1]
    exact fun h0 ↦ hgr (Polynomial.dvd_iff_isRoot.mpr h0)
  have hGu : IsUnit G := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hG0)
  obtain ⟨G', hG'⟩ := hGu.exists_right_inv
  have hg0 : Polynomial.aeval 𝒦.x g ≠ 0 := by
    rw [hGs]
    intro h0
    have h1 := congrArg (p2R_ofPS K ρ) hG'
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hginv : (Polynomial.aeval 𝒦.x g)⁻¹ = p2R_ofPS K ρ G' := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hGs, ← map_mul, hG', map_one]
  -- the logarithmic derivative
  have hsplit : Polynomial.aeval 𝒦.x (Polynomial.derivative N) / Polynomial.aeval 𝒦.x N =
      (e : K) • τ⁻¹ + p2R_ofPS K ρ
        (Polynomial.aeval (PowerSeries.C ρ + PowerSeries.X) (Polynomial.derivative g) * G') := by
    have h1 : Polynomial.aeval 𝒦.x (Polynomial.derivative g) = p2R_ofPS K ρ
        (Polynomial.aeval (PowerSeries.C ρ + PowerSeries.X) (Polynomial.derivative g)) :=
      p2R_aeval_x_ofPS ρ _
    rw [map_mul, ← h1, ← hginv]
    conv_lhs => rw [hg]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, map_mul, map_add, map_mul,
      map_mul, map_mul, map_pow, map_pow, ← hτ, Polynomial.aeval_C, Algebra.smul_def]
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0]
      simp [div_eq_mul_inv]
    · obtain ⟨n, hn⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel]
      field_simp
      ring
  rw [map_div₀, p2R_expandAt_algebraMap, p2R_expandAt_algebraMap, hsplit, p2R_residue_add,
    p2R_residue_ofPS, add_zero, p2R_residue_smul]
  have hτinv : τ⁻¹ = (HahnSeries.single (-1) 1 : HahnSeries ℤ K) := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : (HahnSeries.ofPowerSeries ℤ K PowerSeries.X * HahnSeries.single (-1) 1 :
        HahnSeries ℤ K) = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
    rw [hτs]
    exact h1
  rw [hτinv]
  change (e : K) * (HahnSeries.single (-1 : ℤ) (1 : K)).coeff (-1) = _
  rw [HahnSeries.coeff_single_same, mul_one]

/-- **No rational primitive** (audit I.28, l.228-230). Over a field `K` of characteristic zero let
`N` be a nonconstant polynomial and `c ≠ 0`. No rational function has the derivative `c N'/N`: at a
zero of `N` in an algebraic closure the residue of the left side is zero, that of the right side is
`c` times the multiplicity. -/
theorem p2R_no_rational_primitive [CharZero K] (N : K[X]) (hN : 0 < N.natDegree) (c : K)
    (hc : c ≠ 0) (a : RatFunc K) :
    cubAX_abs_ratDeriv K a ≠ RatFunc.C c *
      (algebraMap K[X] (RatFunc K) (Polynomial.derivative N) / algebraMap K[X] (RatFunc K) N) := by
  intro h
  have hN0 : N ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hN; exact lt_irrefl _ hN
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  -- a polynomial identity
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) a
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hq0' : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h0 ↦ hq0 (hinj (by rw [h0, map_zero]))
  have hN0' : algebraMap K[X] (RatFunc K) N ≠ 0 := fun h0 ↦ hN0 (hinj (by rw [h0, map_zero]))
  have hpoly : (Polynomial.derivative p * q - p * Polynomial.derivative q) * N =
      Polynomial.C c * Polynomial.derivative N * q ^ 2 := by
    apply hinj
    rw [cubAX_abs_ratDeriv_div p q hq0, ← RatFunc.algebraMap_C, ← mul_div_assoc, map_pow,
      div_eq_div_iff (pow_ne_zero 2 hq0') hN0'] at h
    rw [map_mul, map_mul, map_mul, map_pow]
    exact h
  -- the same identity over an algebraic closure
  set F := AlgebraicClosure K with hF
  set φ : K →+* F := algebraMap K F with hφ
  have hpoly' := congrArg (Polynomial.map φ) hpoly
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
    ← Polynomial.derivative_map] at hpoly'
  set P := p.map φ with hP
  set Q := q.map φ with hQ
  set M := N.map φ with hM
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq0
  have hM0 : M ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hN0
  have hinjF := IsFractionRing.injective F[X] (RatFunc F)
  have hQ0' : algebraMap F[X] (RatFunc F) Q ≠ 0 := fun h0 ↦ hQ0 (hinjF (by rw [h0, map_zero]))
  have hM0' : algebraMap F[X] (RatFunc F) M ≠ 0 := fun h0 ↦ hM0 (hinjF (by rw [h0, map_zero]))
  -- a zero of `N`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, M.IsRoot ρ := by
    refine IsAlgClosed.exists_root M fun h0 ↦ ?_
    have h1 : M.natDegree = N.natDegree := Polynomial.natDegree_map_eq_of_injective φ.injective N
    rw [Polynomial.natDegree_eq_of_degree_eq_some (h0.trans rfl : M.degree = (0 : ℕ))] at h1
    omega
  have hder : cubAX_abs_ratDeriv F (algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q) =
      RatFunc.C (φ c) * (algebraMap F[X] (RatFunc F) (Polynomial.derivative M) /
        algebraMap F[X] (RatFunc F) M) := by
    rw [cubAX_abs_ratDeriv_div P Q hQ0, ← RatFunc.algebraMap_C, ← mul_div_assoc, map_pow,
      div_eq_div_iff (pow_ne_zero 2 hQ0') hM0', ← map_pow, ← map_mul, ← map_mul, ← map_mul, hpoly']
  -- compare residues
  have h1 := congrArg (fun r ↦ p2R_residue ρ (p2R_expandAt ρ r)) hder
  rw [p2R_expandAt_deriv, p2R_residue_deriv, map_mul, ← RatFunc.algebraMap_C,
    p2R_expandAt_algebraMap, Polynomial.aeval_C, ← Algebra.smul_def, p2R_residue_smul,
    p2R_residue_logDeriv ρ M hM0] at h1
  rcases mul_eq_zero.mp h1.symm with h2 | h2
  · exact hc (φ.injective (by rw [h2, map_zero]))
  · have h3 : M.rootMultiplicity ρ = 0 := by exact_mod_cast h2
    exact (Polynomial.rootMultiplicity_pos hM0).mpr hρ |>.ne' h3

end Residue

/-! ## Transcendence of a primitive -/

section Primitive

variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] {δ : Derivation k K K}
  {F : IntermediateField k K}

/-- **An algebraic primitive gives a primitive in the base field** (audit I.29, l.232-236). If `f`
is algebraic over the differential field `F` and `δ f ∈ F`, then some `a ∈ F` has `δ a = δ f`: the
mean of the conjugates of `f`, which is `-a_{n-1}/n` for the minimal polynomial
`T^n + a_{n-1} T^{n-1} + ⋯`. -/
theorem p2R_primitive_of_algebraic (hF : p2R_Stable δ F) {f : K} (hf : IsAlgebraic F f)
    (hδ : δ f ∈ F) : ∃ a ∈ F, δ a = δ f := by
  classical
  have hint : IsIntegral F f := hf.isIntegral
  set μ := minpoly F f with hμ
  have hmon : μ.Monic := minpoly.monic hint
  obtain ⟨n, hn⟩ : ∃ n, μ.natDegree = n + 1 := ⟨μ.natDegree - 1, by
    have : 0 < μ.natDegree := minpoly.natDegree_pos hint
    omega⟩
  set b : F := ⟨δ f, hδ⟩ with hb
  -- differentiate the minimal equation
  let δF : F → F := fun a ↦ ⟨δ a, hF a a.2⟩
  have hsum : ∑ i ∈ Finset.range (n + 2), (μ.coeff i : K) * f ^ i = 0 := by
    have h1 := minpoly.aeval F f
    rw [← hμ, Polynomial.aeval_eq_sum_range, hn] at h1
    exact h1
  set q : Polynomial F := ∑ i ∈ Finset.range (n + 1), (Polynomial.C (δF (μ.coeff i) +
    ((i + 1 : ℕ) : F) * μ.coeff (i + 1) * b) * Polynomial.X ^ i) with hq
  have hq0 : Polynomial.aeval f q = 0 := by
    have h1 := congrArg δ hsum
    rw [map_zero, map_sum, Finset.sum_range_succ, ← hn, hmon.coeff_natDegree, hn] at h1
    have h2 : δ ((((1 : F) : K)) * f ^ (n + 1)) = ((n + 1 : ℕ) : K) * f ^ n * δ f := by
      rw [OneMemClass.coe_one, one_mul, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
        nsmul_eq_mul, mul_assoc]
    have h3 : ∀ i, δ ((μ.coeff i : K) * f ^ i) =
        (δF (μ.coeff i) : K) * f ^ i + (i : K) * (μ.coeff i : K) * f ^ (i - 1) * δ f := by
      intro i
      rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        nsmul_eq_mul]
      change _ = δ (μ.coeff i : K) * f ^ i + _
      ring
    rw [h2, Finset.sum_congr rfl fun i _ ↦ h3 i, Finset.sum_add_distrib] at h1
    have h4 : ∑ i ∈ Finset.range (n + 1), (i : K) * (μ.coeff i : K) * f ^ (i - 1) * δ f +
        ((n + 1 : ℕ) : K) * f ^ n * δ f =
          ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : K) * (μ.coeff (i + 1) : K) * f ^ i * δ f := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ n, ← hn, hmon.coeff_natDegree, hn]
      simp
    rw [hq, map_sum, ← h1, add_assoc, h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_add, map_mul, map_mul,
      map_natCast]
    change ((δF (μ.coeff i) : K) + ((i + 1 : ℕ) : K) * (μ.coeff (i + 1) : K) * δ f) * f ^ i = _
    ring
  have hqdeg : q.degree < μ.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hn]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff ?_).mpr fun i hi ↦ ?_)
    · exact WithBot.bot_lt_coe _
    · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Finset.mem_range.mp hi
  have hqz : q = 0 := by
    by_contra h0
    exact absurd (minpoly.degree_le_of_ne_zero F f h0 hq0) (not_le.mpr hqdeg)
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff n) hqz
  simp only [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_self, ↓reduceIte] at hcoeff
  rw [← hn, hmon.coeff_natDegree, mul_one, hn] at hcoeff
  have hcoeffK := congrArg (fun a : F ↦ (a : K)) hcoeff
  have h5 : δ (μ.coeff n : K) + ((n + 1 : ℕ) : K) * δ f = 0 := hcoeffK
  have hKchar : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  refine ⟨-(((n + 1 : ℕ) : K)⁻¹ * (μ.coeff n : K)), F.neg_mem (F.mul_mem
    (F.inv_mem (natCast_mem F _)) (μ.coeff n).2), ?_⟩
  have h6 : δ ((((n + 1 : ℕ) : K))⁻¹) = 0 := by
    rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
  rw [map_neg, Derivation.leibniz, h6, smul_zero, add_zero, smul_eq_mul,
    eq_neg_of_add_eq_zero_left h5]
  field_simp

/-- **Transcendence of a primitive** (audit I.29). If `δ f` lies in the differential field `F` and
no element of `F` has the derivative `δ f`, then `f` is transcendental over `F`. -/
theorem p2R_transcendental_of_no_primitive (hF : p2R_Stable δ F) {f : K} (hδ : δ f ∈ F)
    (h : ∀ a ∈ F, δ a ≠ δ f) : Transcendental F f := fun hf ↦ by
  obtain ⟨a, ha, haf⟩ := p2R_primitive_of_algebraic hF hf hδ
  exact h a ha haf

end Primitive

end

end Ising3D
