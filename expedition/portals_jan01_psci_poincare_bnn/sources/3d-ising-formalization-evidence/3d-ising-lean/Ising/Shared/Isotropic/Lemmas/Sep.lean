import Ising.Shared.Theta.CharacteristicTwo.Closure

/-!
# Separability in a formal Laurent field (Lemma `lem:sep` of the combined manuscript)

Lemma `lem:sep` of `ising_obstructions_combined.tex`: every element of `F₂((x))` that is
algebraic over `F₂(x)` is separable over `F₂(x)` (`combI_sep`). Here `F₂((x))` is the library's
`LaurentSeries (ZMod 2)`, an algebra over `F₂(x) = RatFunc (ZMod 2)` through
`hasseObsLaurentAlgebra 2`.

The manuscript differentiates the minimal polynomial with respect to `x`; we use the equivalent
square decomposition instead, which needs no derivation on Laurent series:

* every `c ∈ F₂(x)` is `e² + x f²` with `e, f ∈ F₂(x)` (`combI_ratFunc_decomp`: these sums form
  a subfield containing `x`);
* in `F₂((x))`, `A² + x B² = 0` forces `A = B = 0`, since `x` is not a square (orders have the
  wrong parity, `combI_laurent_sq_add`);
* an inseparable irreducible `P = g(Y²)` with root `h` gives, writing the coefficients of `g` as
  `e_i² + x f_i²`, the relation `E(h)² + x F(h)² = 0`, so `E(h) = F(h) = 0` with
  `deg E, deg F ≤ deg g < deg P`; minimality of `P` forces `E = F = 0`, hence `g = 0`.

Consequences in the form used by the manuscript: an irreducible polynomial over `F₂(x)` with a
root in `F₂((x))` is separable (`combI_sep_of_root`); every intermediate field algebraic over
`F₂(x)` is separable (`combI_sep_field`); and such a field is closed under square roots and
`2^k`-th roots taken in `F₂((x))` (`combI_sq_mem`, `combI_pow_two_pow_mem`), which is how the
manuscript uses the lemma (`K_d(V_d) = K_d` in `lem:gauge`, `X_m ∈ K_d` in Appendix D.2).
-/

open Polynomial

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- In `F₂` every element is its own square. -/
theorem combI_zmod_sq (a : ZMod 2) : a ^ 2 = a := by
  fin_cases a <;> rfl

/-- `2 = 0` in `F₂(x)`. -/
theorem combI_ratFunc_two : (2 : 𝔽) = 0 := CharTwo.two_eq_zero

/-- The elements `e² + x f²` (`e, f ∈ F₂(x)`) form an intermediate field of `F₂(x)/F₂`. -/
noncomputable def combI_sqField : IntermediateField (ZMod 2) 𝔽 where
  carrier := {c | ∃ e f : 𝔽, c = e ^ 2 + RatFunc.X * f ^ 2}
  mul_mem' := by
    rintro _ _ ⟨e₁, f₁, rfl⟩ ⟨e₂, f₂, rfl⟩
    exact ⟨e₁ * e₂ + RatFunc.X * f₁ * f₂, e₁ * f₂ + f₁ * e₂, by
      linear_combination (-(2 : 𝔽) * RatFunc.X * e₁ * e₂ * f₁ * f₂) * combI_ratFunc_two⟩
  add_mem' := by
    rintro _ _ ⟨e₁, f₁, rfl⟩ ⟨e₂, f₂, rfl⟩
    exact ⟨e₁ + e₂, f₁ + f₂, by
      linear_combination (-e₁ * e₂ - RatFunc.X * f₁ * f₂) * combI_ratFunc_two⟩
  algebraMap_mem' a := ⟨algebraMap (ZMod 2) 𝔽 a, 0, by rw [← map_pow, combI_zmod_sq]; ring⟩
  inv_mem' := by
    rintro _ ⟨e, f, rfl⟩
    set c : 𝔽 := e ^ 2 + RatFunc.X * f ^ 2 with hc
    refine ⟨e * c⁻¹, f * c⁻¹, ?_⟩
    rcases eq_or_ne c 0 with h0 | h0
    · rw [h0]; simp
    calc c⁻¹ = c * c⁻¹ * c⁻¹ := by rw [mul_inv_cancel₀ h0, one_mul]
      _ = (e * c⁻¹) ^ 2 + RatFunc.X * (f * c⁻¹) ^ 2 := by rw [hc]; ring

/-- `combI_sqField` is all of `F₂(x)`: it contains `x`, which generates `F₂(x)` over `F₂`. -/
theorem combI_sqField_eq_top : combI_sqField = ⊤ := by
  have hX : (RatFunc.X : 𝔽) ∈ combI_sqField := ⟨0, 1, by ring⟩
  rw [eq_top_iff, ← RatFunc.adjoin_X]
  exact IntermediateField.adjoin_simple_le_iff.mpr hX

/-- Every rational function over `F₂` is `e² + x f²` with `e, f ∈ F₂(x)`. -/
theorem combI_ratFunc_decomp (c : 𝔽) : ∃ e f : 𝔽, c = e ^ 2 + RatFunc.X * f ^ 2 := by
  have h : c ∈ combI_sqField := by rw [combI_sqField_eq_top]; trivial
  exact h

/-- `2 = 0` in `F₂((x))`. -/
theorem combI_laurent_two : (2 : Ω) = 0 := by
  have := modTwo_laurent_charP
  exact CharTwo.two_eq_zero

/-- `x` is not a square in `F₂((x))`: `A² + x B² = 0` forces `A = B = 0`. -/
theorem combI_laurent_sq_add {A B : Ω}
    (h : A ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * B ^ 2 = 0) : A = 0 ∧ B = 0 := by
  rcases eq_or_ne B 0 with hB | hB
  · rw [hB] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h, hB⟩
  exfalso
  have hs : HahnSeries.single (1 : ℤ) (1 : ZMod 2) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hxB : HahnSeries.single (1 : ℤ) (1 : ZMod 2) * B ^ 2 ≠ 0 := mul_ne_zero hs (pow_ne_zero 2 hB)
  have hAB : A ^ 2 = HahnSeries.single (1 : ℤ) (1 : ZMod 2) * B ^ 2 := by
    linear_combination h - HahnSeries.single (1 : ℤ) (1 : ZMod 2) * B ^ 2 * combI_laurent_two
  have hA : A ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hAB
    exact hxB hAB.symm
  have ho := congrArg HahnSeries.order hAB
  rw [HahnSeries.order_mul hs (pow_ne_zero 2 hB), HahnSeries.order_pow,
    HahnSeries.order_pow, HahnSeries.order_single one_ne_zero] at ho
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at ho
  omega

/-- **Lemma `lem:sep`.** Every element of `F₂((x))` algebraic over `F₂(x)` is separable over
`F₂(x)`. -/
theorem combI_sep {h : Ω} (hh : IsAlgebraic 𝔽 h) : IsSeparable 𝔽 h := by
  classical
  have := modTwo_laurent_charP
  have hi : IsIntegral 𝔽 h := hh.isIntegral
  have hirr := minpoly.irreducible hi
  rcases separable_or 2 hirr with hs | ⟨-, g, hg, hgP⟩
  · exact hs
  exfalso
  have hroot : aeval (h ^ 2) g = 0 := by rw [← expand_aeval, hgP, minpoly.aeval]
  set N := g.natDegree with hN
  choose e f hef using combI_ratFunc_decomp
  set E : 𝔽[X] := ∑ i ∈ Finset.range (N + 1), C (e (g.coeff i)) * X ^ i with hE
  set F : 𝔽[X] := ∑ i ∈ Finset.range (N + 1), C (f (g.coeff i)) * X ^ i with hF
  have hEa : aeval h E = ∑ i ∈ Finset.range (N + 1), algebraMap 𝔽 Ω (e (g.coeff i)) * h ^ i := by
    simp [hE, map_sum]
  have hFa : aeval h F = ∑ i ∈ Finset.range (N + 1), algebraMap 𝔽 Ω (f (g.coeff i)) * h ^ i := by
    simp [hF, map_sum]
  have key : aeval h E ^ 2 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) * aeval h F ^ 2 = 0 := by
    rw [← hroot, hEa, hFa, aeval_eq_sum_range, sum_pow_char, sum_pow_char, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := congrArg (algebraMap 𝔽 Ω) (hef (g.coeff i))
    rw [map_add, map_mul, map_pow, map_pow, modTwo_algebraMap_X] at hc
    rw [Algebra.smul_def]
    linear_combination (-(h ^ 2) ^ i) * hc
  obtain ⟨hE0, hF0⟩ := combI_laurent_sq_add key
  have hNpos : 0 < N := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hg)
  have hP : (minpoly 𝔽 h).natDegree = N * 2 := by rw [← hgP, natDegree_expand]
  have hsmall : ∀ Q : 𝔽[X], Q.natDegree ≤ N → aeval h Q = 0 → Q = 0 := by
    intro Q hQ hQ0
    by_contra hne
    have h1 := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero 𝔽 h hne hQ0)
    omega
  have hEdeg : E.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hFdeg : F.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hEz := hsmall E hEdeg hE0
  have hFz := hsmall F hFdeg hF0
  have hEc : E.coeff N = e (g.coeff N) := by
    simp [hE]
  have hFc : F.coeff N = f (g.coeff N) := by
    simp [hF]
  rw [hEz, coeff_zero] at hEc
  rw [hFz, coeff_zero] at hFc
  have hlead : g.coeff N = 0 := by
    rw [hef (g.coeff N), ← hEc, ← hFc]
    ring
  exact hg.ne_zero (leadingCoeff_eq_zero.mp hlead)

/-- **Lemma `lem:sep`, polynomial form.** An irreducible polynomial over `F₂(x)` with a root in
`F₂((x))` is separable. -/
theorem combI_sep_of_root {P : 𝔽[X]} (hP : Irreducible P) {h : Ω} (hh : aeval h P = 0) :
    P.Separable := by
  have hsep : (minpoly 𝔽 h).Separable := combI_sep ⟨P, hP.ne_zero, hh⟩
  rw [← minpoly.eq_of_irreducible hP hh] at hsep
  exact hsep.of_mul_left

/-- Every intermediate field of `F₂((x))/F₂(x)` that is algebraic over `F₂(x)` is a separable
extension of `F₂(x)`. -/
theorem combI_sep_field (M : IntermediateField 𝔽 Ω) [Algebra.IsAlgebraic 𝔽 M] :
    Algebra.IsSeparable 𝔽 M := by
  refine ⟨fun x ↦ ?_⟩
  have hx : IsAlgebraic 𝔽 (x : Ω) :=
    (IntermediateField.isAlgebraic_iff (x := x)).mp (Algebra.IsAlgebraic.isAlgebraic x)
  have hs := combI_sep hx
  rwa [IsSeparable, ← IntermediateField.minpoly_eq] at hs

/-- **Square-root closure.** If `M` is algebraic over `F₂(x)` and `t ∈ F₂((x))` has `t² ∈ M`,
then `t ∈ M`: `t` is separable over `M` (by `combI_sep`) and a root of `Y² - t²`. -/
theorem combI_sq_mem {M : IntermediateField 𝔽 Ω} [Algebra.IsAlgebraic 𝔽 M] {t : Ω}
    (ht : t ^ 2 ∈ M) : t ∈ M := by
  classical
  have := modTwo_laurent_charP
  have halg2 : IsAlgebraic 𝔽 (t ^ 2) :=
    (IntermediateField.isAlgebraic_iff (x := ⟨t ^ 2, ht⟩)).mp
      (Algebra.IsAlgebraic.isAlgebraic _)
  have halg : IsAlgebraic 𝔽 t := halg2.of_pow two_pos
  have hsep : IsSeparable M t := (combI_sep halg).tower_top M
  set c : M := ⟨t ^ 2, ht⟩ with hc
  set q : M[X] := X ^ 2 - C c with hq
  have hqm : q.Monic := monic_X_pow_sub_C c two_ne_zero
  have hqdeg : q.natDegree = 2 := natDegree_X_pow_sub_C c
  have hqt : aeval t q = 0 := by
    rw [hq, map_sub, aeval_X_pow, aeval_C, hc]
    simp
  have hint : IsIntegral M t := ⟨q, hqm, by rwa [← aeval_def]⟩
  have hdvd : minpoly M t ∣ q := minpoly.dvd M t hqt
  have hle : (minpoly M t).natDegree ≤ 2 := by
    have := natDegree_le_of_dvd hdvd hqm.ne_zero
    omega
  have hpos : 0 < (minpoly M t).natDegree := minpoly.natDegree_pos hint
  rcases (by omega : (minpoly M t).natDegree = 1 ∨ (minpoly M t).natDegree = 2) with h1 | h2
  · obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.mp h1
    rw [← hy]
    exact y.2
  · exfalso
    have heq : q = minpoly M t :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd (by omega)
    have hsq : q.Separable := heq ▸ hsep
    have hchar : CharP M 2 :=
      charP_of_injective_algebraMap (algebraMap 𝔽 M).injective 2
    have hder : derivative q = 0 := by
      rw [hq, derivative_sub, derivative_X_pow, derivative_C, sub_zero, CharP.cast_eq_zero,
        map_zero, zero_mul]
    rw [Separable, hder, isCoprime_zero_right] at hsq
    have := natDegree_eq_zero_of_isUnit hsq
    omega

/-- **Iterated root closure.** If `M` is algebraic over `F₂(x)` and `t^{2^k} ∈ M` for some `k`,
then `t ∈ M`. -/
theorem combI_pow_two_pow_mem {M : IntermediateField 𝔽 Ω} [Algebra.IsAlgebraic 𝔽 M] {t : Ω}
    (k : ℕ) (ht : t ^ (2 ^ k) ∈ M) : t ∈ M := by
  induction k generalizing t with
  | zero => simpa using ht
  | succ k ih =>
    apply combI_sq_mem
    apply ih
    rwa [← pow_mul, ← pow_succ']

end Ising3D
