import Ising.Shared.Isotropic.Partition.DimensionDescent
import Ising.Shared.Theta.HasseDerivatives.Reduce

/-!
# Lemma `lem:descent`: reduction modulo two for series over `ℤ_(2)`

The second and third clauses of Lemma `lem:descent` of
`manuscript/ising_obstructions_combined.tex` (l.2162-2186), in the generality of the manuscript:
the series have coefficients in the localisation `ℤ_(2)` of `ℤ` at the prime `2` (audit entries
L-DS2, L-DS3; the library had the statements for integer series only, and no dimension
inequality over `𝔽₂(z)`).

* `combQI_ZLoc` is `ℤ_(2)` (Mathlib's `Localization.AtPrime`), with the inclusion
  `combQI_ZLoc_toRat : ℤ_(2) → ℚ` (injective, image the rationals with odd denominator:
  `combQI_ZLoc_toRat_range`) and the reduction `combQI_ZLoc_red : ℤ_(2) → 𝔽₂`.
* `combQI_descent_modTwo_finrank` (l.2168-2172): for `f_1, …, f_s ∈ ℤ_(2)⟦z⟧`,
  `dim_{𝔽₂(z)} Span {f̄_i} ≤ dim_{ℚ(z)} Span {f_i}`.
* `combQI_descent_modTwo_finrank_const` (l.2173): the same over the constant fields,
  `dim_{𝔽₂} Span {f̄_i} ≤ dim_ℚ Span {f_i}`.
* `combQI_descent_modTwo_finrank_int`, `combQI_descent_modTwo_finrank_const_int`: the special
  case of integer series, the one the manuscript applies.

Proof, as in the manuscript (l.2181-2185): a `ℚ(z)`-linear relation is scaled to a relation with
coefficients in `ℤ[z]` (`hasseObs_exists_int_family`), then divided by `2` as long as all
coefficients are even (`combQI_primitive_relation`; `2` is not a zero divisor in `ℤ_(2)⟦z⟧`), and
reduced modulo two; hence a subfamily whose reductions are independent is independent
(`combQI_linIndep_ratFunc_of_modTwo`, `combQI_linIndep_rat_of_modTwo`). The division step keeps
the degrees of the coefficient polynomials, which gives the constant-field version by "the same
argument restricted to polynomials of degree zero".
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

noncomputable section

/-! ## The ring `ℤ_(2)` -/

/-- The ideal `(2)` of `ℤ` is prime. -/
instance combQI_two_isPrime : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two

/-- `ℤ_(2)`, the localisation of `ℤ` at the prime ideal `(2)`: the ring of rational numbers
with odd denominator. -/
abbrev combQI_ZLoc : Type := Localization.AtPrime (Ideal.span {(2 : ℤ)})

/-- An integer lies outside the prime ideal `(2)` iff it is odd. -/
theorem combQI_mem_primeCompl_iff (s : ℤ) :
    s ∈ (Ideal.span {(2 : ℤ)}).primeCompl ↔ ¬ (2 : ℤ) ∣ s := by
  rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]

/-- The inclusion `ℤ_(2) → ℚ`. -/
def combQI_ZLoc_toRat : combQI_ZLoc →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(2 : ℤ)}).primeCompl) (g := Int.castRingHom ℚ)
    (fun y ↦ by
      have h0 : (y : ℤ) ≠ 0 := fun h ↦
        (combQI_mem_primeCompl_iff _).mp y.2 (h ▸ dvd_zero 2)
      exact (Int.cast_ne_zero.mpr h0 : ((y : ℤ) : ℚ) ≠ 0).isUnit)

/-- The reduction modulo two `ℤ_(2) → 𝔽₂`. -/
def combQI_ZLoc_red : combQI_ZLoc →+* ZMod 2 :=
  IsLocalization.lift (M := (Ideal.span {(2 : ℤ)}).primeCompl) (g := Int.castRingHom (ZMod 2))
    (fun y ↦ by
      have h0 : ((y : ℤ) : ZMod 2) ≠ 0 := fun h ↦
        (combQI_mem_primeCompl_iff _).mp y.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h)
      exact h0.isUnit)

/-- The inclusion `ℤ_(2) → ℚ` on integers. -/
theorem combQI_ZLoc_toRat_int (n : ℤ) :
    combQI_ZLoc_toRat (algebraMap ℤ combQI_ZLoc n) = n :=
  IsLocalization.lift_eq _ n

/-- The reduction `ℤ_(2) → 𝔽₂` on integers is the reduction of integers. -/
theorem combQI_ZLoc_red_int (n : ℤ) :
    combQI_ZLoc_red (algebraMap ℤ combQI_ZLoc n) = n :=
  IsLocalization.lift_eq _ n

/-- The inclusion `ℤ_(2) → ℚ` is injective. -/
theorem combQI_ZLoc_toRat_injective : Function.Injective combQI_ZLoc_toRat := by
  unfold combQI_ZLoc_toRat
  rw [IsLocalization.lift_injective_iff]
  intro a b
  constructor
  · intro h
    have h1 := congrArg combQI_ZLoc_toRat h
    rwa [combQI_ZLoc_toRat_int, combQI_ZLoc_toRat_int] at h1
  · intro h
    rw [Int.cast_injective h]

/-- **`ℤ_(2)` is the ring of rationals with odd denominator**: a rational number is in the
image of `ℤ_(2)` iff its reduced denominator is odd. -/
theorem combQI_ZLoc_toRat_range (q : ℚ) :
    q ∈ Set.range combQI_ZLoc_toRat ↔ Odd q.den := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨n, s⟩, hns⟩ := IsLocalization.surj (Ideal.span {(2 : ℤ)}).primeCompl a
    have h1 := congrArg combQI_ZLoc_toRat hns
    rw [map_mul, combQI_ZLoc_toRat_int, combQI_ZLoc_toRat_int] at h1
    have hs2 : ¬ (2 : ℤ) ∣ (s : ℤ) := (combQI_mem_primeCompl_iff _).mp s.2
    have hs0 : ((s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hs2 (h ▸ dvd_zero 2)
    have hq : combQI_ZLoc_toRat a = (n : ℚ) / ((s : ℤ) : ℚ) := by
      rw [eq_div_iff hs0]
      exact h1
    have hdvd : ((combQI_ZLoc_toRat a).den : ℤ) ∣ (s : ℤ) := by
      rw [hq, ← Rat.divInt_eq_div]
      exact Rat.den_dvd n s
    rw [← Nat.not_even_iff_odd]
    intro heven
    apply hs2
    have h2 : (2 : ℤ) ∣ ((combQI_ZLoc_toRat a).den : ℤ) := by
      exact_mod_cast even_iff_two_dvd.mp heven
    exact h2.trans hdvd
  · intro hodd
    have hmem : (q.den : ℤ) ∈ (Ideal.span {(2 : ℤ)}).primeCompl := by
      rw [combQI_mem_primeCompl_iff]
      intro h2
      have : (2 : ℕ) ∣ q.den := by exact_mod_cast h2
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
    refine ⟨IsLocalization.mk' combQI_ZLoc q.num ⟨(q.den : ℤ), hmem⟩, ?_⟩
    have h1 := IsLocalization.mk'_spec combQI_ZLoc q.num ⟨(q.den : ℤ), hmem⟩
    have h2 := congrArg combQI_ZLoc_toRat h1
    rw [map_mul, combQI_ZLoc_toRat_int, combQI_ZLoc_toRat_int] at h2
    have hd0 : ((q.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h3 : combQI_ZLoc_toRat (IsLocalization.mk' combQI_ZLoc q.num ⟨(q.den : ℤ), hmem⟩) =
        (q.num : ℚ) / ((q.den : ℤ) : ℚ) := by
      rw [eq_div_iff hd0]
      exact h2
    rw [h3]
    exact_mod_cast Rat.num_div_den q

/-! ## Integer polynomials as series over `ℤ_(2)` -/

/-- An integer polynomial viewed as a power series over `ℤ_(2)`. -/
def combQI_polyZLoc (Q : ℤ[X]) : PowerSeries combQI_ZLoc :=
  ((Q.map (algebraMap ℤ combQI_ZLoc) : combQI_ZLoc[X]) : PowerSeries combQI_ZLoc)

/-- The image in `ℚ⟦z⟧` of an integer polynomial viewed over `ℤ_(2)`. -/
theorem combQI_map_toRat_polyZLoc (Q : ℤ[X]) :
    PowerSeries.map combQI_ZLoc_toRat (combQI_polyZLoc Q) =
      ((Q.map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
  rw [combQI_polyZLoc, ← Polynomial.polynomial_map_coe, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

/-- The reduction in `𝔽₂⟦z⟧` of an integer polynomial viewed over `ℤ_(2)`. -/
theorem combQI_map_red_polyZLoc (Q : ℤ[X]) :
    PowerSeries.map combQI_ZLoc_red (combQI_polyZLoc Q) =
      ((Q.map (Int.castRingHom (ZMod 2)) : (ZMod 2)[X]) : PowerSeries (ZMod 2)) := by
  rw [combQI_polyZLoc, ← Polynomial.polynomial_map_coe, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

/-- Coefficient extension `ℤ_(2)⟦z⟧ → ℚ⟦z⟧` is injective. -/
theorem combQI_map_toRat_injective :
    Function.Injective (PowerSeries.map combQI_ZLoc_toRat) :=
  PowerSeries.map_injective _ combQI_ZLoc_toRat_injective

/-- `2` is not a zero divisor in `ℤ_(2)⟦z⟧`. -/
theorem combQI_two_mul_eq_zero {S : PowerSeries combQI_ZLoc}
    (h : combQI_polyZLoc (Polynomial.C 2) * S = 0) : S = 0 := by
  apply combQI_map_toRat_injective
  have h1 := congrArg (PowerSeries.map combQI_ZLoc_toRat) h
  rw [map_mul, combQI_map_toRat_polyZLoc, map_zero, Polynomial.map_C, Polynomial.coe_C] at h1
  rw [map_zero]
  refine (mul_eq_zero.mp h1).resolve_left fun h2 ↦ ?_
  have h3 := congrArg (PowerSeries.constantCoeff (R := ℚ)) h2
  rw [PowerSeries.constantCoeff_C, map_zero] at h3
  norm_num at h3

/-- **Primitive relations over `ℤ_(2)`** (l.2181-2184). A nontrivial relation `Σ_i Q_i f_i = 0`
with `Q_i ∈ ℤ[z]` between series `f_i ∈ ℤ_(2)⟦z⟧` can be replaced by one in which some `Q_i` is
nonzero modulo two, without increasing the degrees of the `Q_i`: divide by `2` as long as every
coefficient is even. The induction is on the absolute value `N` of a fixed nonzero coefficient. -/
theorem combQI_primitive_relation {ι : Type*} [Fintype ι] (v : ι → PowerSeries combQI_ZLoc)
    (N : ℕ) :
    ∀ (Q : ι → ℤ[X]) (i₀ : ι) (n₀ : ℕ), ((Q i₀).coeff n₀).natAbs = N → (Q i₀).coeff n₀ ≠ 0 →
      ∑ i, combQI_polyZLoc (Q i) * v i = 0 →
      ∃ Q' : ι → ℤ[X], (∃ i, (Q' i).map (Int.castRingHom (ZMod 2)) ≠ 0) ∧
        (∀ i, (Q' i).natDegree ≤ (Q i).natDegree) ∧
        ∑ i, combQI_polyZLoc (Q' i) * v i = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Q i₀ n₀ hN hne hrel
    by_cases hex : ∃ i, (Q i).map (Int.castRingHom (ZMod 2)) ≠ 0
    · exact ⟨Q, hex, fun i ↦ le_rfl, hrel⟩
    · push Not at hex
      have hdvd : ∀ i, Polynomial.C (2 : ℤ) ∣ Q i := by
        intro i
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro k
        have h1 := congrArg (fun P ↦ P.coeff k) (hex i)
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
      choose Q' hQ' using hdvd
      have hrel' : ∑ i, combQI_polyZLoc (Q' i) * v i = 0 := by
        apply combQI_two_mul_eq_zero
        rw [Finset.mul_sum, ← hrel]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hQ' i, combQI_polyZLoc, combQI_polyZLoc, combQI_polyZLoc, Polynomial.map_mul,
          Polynomial.coe_mul, mul_assoc]
      have hc : (Q i₀).coeff n₀ = 2 * (Q' i₀).coeff n₀ := by
        rw [hQ' i₀, Polynomial.coeff_C_mul]
      have hne' : (Q' i₀).coeff n₀ ≠ 0 := fun h0 ↦ hne (by rw [hc, h0, mul_zero])
      obtain ⟨Q'', hQ''1, hQ''2, hQ''3⟩ :=
        ih ((Q' i₀).coeff n₀).natAbs (by
          rw [← hN, hc, Int.natAbs_mul]
          have hpos : 0 < ((Q' i₀).coeff n₀).natAbs := Int.natAbs_pos.mpr hne'
          have h2 : (2 : ℤ).natAbs = 2 := rfl
          rw [h2]
          omega) Q' i₀ n₀ rfl hne' hrel'
      refine ⟨Q'', hQ''1, fun i ↦ (hQ''2 i).trans ?_, hQ''3⟩
      rw [hQ' i, Polynomial.natDegree_C_mul (two_ne_zero)]

/-! ## Independence descends from the reductions -/

/-- **`lem:descent`, second assertion, independence form** (l.2181-2185): if the reductions
modulo two of `f_i ∈ ℤ_(2)⟦z⟧` are linearly independent over `𝔽₂(z)`, the `f_i` are linearly
independent over `ℚ(z)`. -/
theorem combQI_linIndep_ratFunc_of_modTwo {ι : Type*} [Fintype ι]
    (f : ι → PowerSeries combQI_ZLoc)
    (h : LinearIndependent (RatFunc (ZMod 2)) fun i ↦
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
        LaurentSeries (ZMod 2))) :
    LinearIndependent (RatFunc ℚ) fun i ↦
      (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
        LaurentSeries ℚ) := by
  classical
  rw [combR_descent_linIndep_iff]
  intro p hp
  by_contra hp0
  push Not at hp0
  obtain ⟨i₀, hi₀⟩ := hp0
  -- the relation in `ℚ⟦z⟧`
  have hrelQ : ∑ i, ((p i : ℚ[X]) : PowerSeries ℚ) *
      PowerSeries.map combQI_ZLoc_toRat (f i) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
    rw [map_sum, map_zero, ← hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    rfl
  -- clearing denominators
  obtain ⟨n, P, hn, hP⟩ := hasseObs_exists_int_family p
  have hn' : (n : ℚ[X]) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hrelZ : ∑ i, combQI_polyZLoc (P i) * f i = 0 := by
    apply combQI_map_toRat_injective
    rw [map_sum, map_zero]
    calc ∑ i, PowerSeries.map combQI_ZLoc_toRat (combQI_polyZLoc (P i) * f i)
        = ∑ i, (((n : ℚ[X]) : ℚ[X]) : PowerSeries ℚ) *
            (((p i : ℚ[X]) : PowerSeries ℚ) * PowerSeries.map combQI_ZLoc_toRat (f i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, combQI_map_toRat_polyZLoc, hP, Polynomial.coe_mul, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrelQ, mul_zero]
  have hPi₀ : P i₀ ≠ 0 := by
    intro h0
    have h1 := hP i₀
    rw [h0, Polynomial.map_zero] at h1
    exact hi₀ ((mul_eq_zero.mp h1.symm).resolve_left hn')
  obtain ⟨Q', ⟨i₁, hi₁⟩, -, hrel'⟩ := combQI_primitive_relation f _ P i₀ (P i₀).natDegree rfl
    (Polynomial.leadingCoeff_ne_zero.mpr hPi₀) hrelZ
  -- reduction modulo two
  have hrel2 : ∑ i, (((Q' i).map (Int.castRingHom (ZMod 2)) : (ZMod 2)[X]) :
      PowerSeries (ZMod 2)) * PowerSeries.map combQI_ZLoc_red (f i) = 0 := by
    have h1 := congrArg (PowerSeries.map combQI_ZLoc_red) hrel'
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, combQI_map_red_polyZLoc]
  have h0 := Fintype.linearIndependent_iff.mp h
    (fun i ↦ algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))
      ((Q' i).map (Int.castRingHom (ZMod 2)))) (by
      have h1 := congrArg (HahnSeries.ofPowerSeries ℤ (ZMod 2)) hrel2
      rw [map_sum, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hasseObs_ratFunc_smul, hasseObs_smul_eq_mul]) i₁
  exact hi₁ (RatFunc.algebraMap_injective (ZMod 2) (h0.trans (map_zero _).symm))

/-- **`lem:descent`, constant-field version of the second assertion, independence form**
(l.2173, l.2185): if the reductions modulo two of `f_i ∈ ℤ_(2)⟦z⟧` are linearly independent over
`𝔽₂`, the `f_i` are linearly independent over `ℚ`. -/
theorem combQI_linIndep_rat_of_modTwo {ι : Type*} [Fintype ι]
    (f : ι → PowerSeries combQI_ZLoc)
    (h : LinearIndependent (ZMod 2) fun i ↦
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
        LaurentSeries (ZMod 2))) :
    LinearIndependent ℚ fun i ↦
      (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
        LaurentSeries ℚ) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hc0
  push Not at hc0
  obtain ⟨i₀, hi₀⟩ := hc0
  -- the relation in `ℚ⟦z⟧`, with constant polynomial coefficients
  have hrelQ : ∑ i, ((Polynomial.C (c i) : ℚ[X]) : PowerSeries ℚ) *
      PowerSeries.map combQI_ZLoc_toRat (f i) = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
    rw [map_sum, map_zero, ← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  obtain ⟨n, P, hn, hP⟩ := hasseObs_exists_int_family fun i ↦ Polynomial.C (c i)
  have hn' : (n : ℚ[X]) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hrelZ : ∑ i, combQI_polyZLoc (P i) * f i = 0 := by
    apply combQI_map_toRat_injective
    rw [map_sum, map_zero]
    calc ∑ i, PowerSeries.map combQI_ZLoc_toRat (combQI_polyZLoc (P i) * f i)
        = ∑ i, (((n : ℚ[X]) : ℚ[X]) : PowerSeries ℚ) *
            (((Polynomial.C (c i) : ℚ[X]) : PowerSeries ℚ) *
              PowerSeries.map combQI_ZLoc_toRat (f i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, combQI_map_toRat_polyZLoc, hP, Polynomial.coe_mul, mul_assoc]
      _ = 0 := by rw [← Finset.mul_sum, hrelQ, mul_zero]
  have hPdeg : ∀ i, (P i).natDegree = 0 := by
    intro i
    have h1 : ((P i).map (Int.castRingHom ℚ)).natDegree = 0 := by
      rw [hP i, ← Polynomial.C_eq_intCast, ← Polynomial.C_mul, Polynomial.natDegree_C]
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
  have hPi₀ : P i₀ ≠ 0 := by
    intro h0
    have h1 := hP i₀
    rw [h0, Polynomial.map_zero] at h1
    exact hi₀ (Polynomial.C_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hn'))
  obtain ⟨Q', ⟨i₁, hi₁⟩, hdeg, hrel'⟩ := combQI_primitive_relation f _ P i₀ (P i₀).natDegree
    rfl (Polynomial.leadingCoeff_ne_zero.mpr hPi₀) hrelZ
  have hQ'C : ∀ i, Q' i = Polynomial.C ((Q' i).coeff 0) := fun i ↦
    Polynomial.eq_C_of_natDegree_le_zero ((hdeg i).trans (hPdeg i).le)
  have hrel2 : ∑ i, (((Q' i).coeff 0 : ℤ) : ZMod 2) •
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
        LaurentSeries (ZMod 2)) = 0 := by
    have h1 := congrArg (fun S ↦ HahnSeries.ofPowerSeries ℤ (ZMod 2)
      (PowerSeries.map combQI_ZLoc_red S)) hrel'
    simp only [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, combQI_map_red_polyZLoc, map_mul]
    conv_rhs => rw [hQ'C i]
    rw [Polynomial.map_C, Polynomial.coe_C, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, eq_intCast]
  have h0 := Fintype.linearIndependent_iff.mp h _ hrel2 i₁
  apply hi₁
  rw [hQ'C i₁, Polynomial.map_C, eq_intCast, h0, map_zero]

/-! ## The dimension inequalities -/

/-- If every subfamily of `g` that is linearly independent over `S` gives a subfamily of `f`
linearly independent over `R`, then `dim_S Span g ≤ dim_R Span f`. -/
theorem combQI_finrank_span_le {R S M N : Type*} [Field R] [Field S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {ι : Type*} [Finite ι] (f : ι → M) (g : ι → N)
    (h : ∀ b : Set ι, LinearIndepOn S g b → LinearIndepOn R f b) :
    Module.finrank S (Submodule.span S (Set.range g)) ≤
      Module.finrank R (Submodule.span R (Set.range f)) := by
  obtain ⟨b, hb, hgb⟩ := combR_descent_exists_basis (K := S) g
  rw [hgb]
  exact combR_descent_card_le f (h b hb)

/-- **Lemma `lem:descent`, second assertion** (l.2168-2172, audit L-DS2): for
`f_1, …, f_s ∈ ℤ_(2)⟦z⟧`, the reductions modulo two satisfy
`dim_{𝔽₂(z)} Span_{𝔽₂(z)} {f̄_i} ≤ dim_{ℚ(z)} Span_{ℚ(z)} {f_i}` (spans inside `𝔽₂⸨z⸩` and
`ℚ⸨z⸩`). -/
theorem combQI_descent_modTwo_finrank {ι : Type*} [Finite ι]
    (f : ι → PowerSeries combQI_ZLoc) :
    Module.finrank (RatFunc (ZMod 2)) (Submodule.span (RatFunc (ZMod 2)) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
          LaurentSeries ℚ))) := by
  refine combQI_finrank_span_le _ _ fun b hb ↦ ?_
  have := Fintype.ofFinite b
  exact combQI_linIndep_ratFunc_of_modTwo (fun x : b ↦ f x) hb

/-- **Lemma `lem:descent`, constant-field version of the second assertion** (l.2173, audit
L-DS3): for `f_1, …, f_s ∈ ℤ_(2)⟦z⟧`,
`dim_{𝔽₂} Span_{𝔽₂} {f̄_i} ≤ dim_ℚ Span_ℚ {f_i}`. -/
theorem combQI_descent_modTwo_finrank_const {ι : Type*} [Finite ι]
    (f : ι → PowerSeries combQI_ZLoc) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
          LaurentSeries ℚ))) := by
  refine combQI_finrank_span_le _ _ fun b hb ↦ ?_
  have := Fintype.ofFinite b
  exact combQI_linIndep_rat_of_modTwo (fun x : b ↦ f x) hb

/-! ## Integer series -/

/-- An integer series viewed over `ℤ_(2)` has the expected image in `ℚ⟦z⟧`. -/
theorem combQI_map_toRat_int (v : PowerSeries ℤ) :
    PowerSeries.map combQI_ZLoc_toRat (PowerSeries.map (algebraMap ℤ combQI_ZLoc) v) =
      PowerSeries.map (Int.castRingHom ℚ) v := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
    combQI_ZLoc_toRat_int, eq_intCast]

/-- An integer series viewed over `ℤ_(2)` has the expected reduction in `𝔽₂⟦z⟧`. -/
theorem combQI_map_red_int (v : PowerSeries ℤ) :
    PowerSeries.map combQI_ZLoc_red (PowerSeries.map (algebraMap ℤ combQI_ZLoc) v) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) v := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
    combQI_ZLoc_red_int, eq_intCast]

/-- **Lemma `lem:descent`, second assertion, for integer series** (the case used in the proof
of Theorem `thm:nonhol`): `dim_{𝔽₂(z)} Span {v̄_i} ≤ dim_{ℚ(z)} Span {v_i}` for `v_i ∈ ℤ⟦z⟧`. -/
theorem combQI_descent_modTwo_finrank_int {ι : Type*} [Finite ι] (v : ι → PowerSeries ℤ) :
    Module.finrank (RatFunc (ZMod 2)) (Submodule.span (RatFunc (ZMod 2)) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map (Int.castRingHom (ZMod 2)) (v i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (v i)) :
          LaurentSeries ℚ))) := by
  have h := combQI_descent_modTwo_finrank
    (fun i ↦ PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))
  have e1 : (fun i ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red
      (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))) : LaurentSeries (ZMod 2))) =
      fun i ↦ HahnSeries.ofPowerSeries ℤ (ZMod 2)
        (PowerSeries.map (Int.castRingHom (ZMod 2)) (v i)) :=
    funext fun i ↦ by rw [combQI_map_red_int]
  have e2 : (fun i ↦ (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat
      (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))) : LaurentSeries ℚ)) =
      fun i ↦ HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (v i)) :=
    funext fun i ↦ by rw [combQI_map_toRat_int]
  rw [e1, e2] at h
  exact h

/-- **Lemma `lem:descent`, constant-field version for integer series**:
`dim_{𝔽₂} Span {v̄_i} ≤ dim_ℚ Span {v_i}` for `v_i ∈ ℤ⟦z⟧`. -/
theorem combQI_descent_modTwo_finrank_const_int {ι : Type*} [Finite ι]
    (v : ι → PowerSeries ℤ) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map (Int.castRingHom (ZMod 2)) (v i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (v i)) :
          LaurentSeries ℚ))) := by
  have h := combQI_descent_modTwo_finrank_const
    (fun i ↦ PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))
  have e1 : (fun i ↦ (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red
      (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))) : LaurentSeries (ZMod 2))) =
      fun i ↦ HahnSeries.ofPowerSeries ℤ (ZMod 2)
        (PowerSeries.map (Int.castRingHom (ZMod 2)) (v i)) :=
    funext fun i ↦ by rw [combQI_map_red_int]
  have e2 : (fun i ↦ (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat
      (PowerSeries.map (algebraMap ℤ combQI_ZLoc) (v i))) : LaurentSeries ℚ)) =
      fun i ↦ HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (v i)) :=
    funext fun i ↦ by rw [combQI_map_toRat_int]
  rw [e1, e2] at h
  exact h

end

end Ising3D
