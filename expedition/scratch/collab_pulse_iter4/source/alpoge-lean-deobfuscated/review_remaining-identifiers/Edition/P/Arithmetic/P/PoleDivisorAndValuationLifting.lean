/- Reading edition
Establishes pole divisor bounds for function field elements, eventual degree growth for
multiples of a transcendental pole divisor, existence of divisor-space elements with
prescribed valuations, and base subring inclusion into parameter local rings.
-/

import P.Arithmetic.R.RiemannRochInterpolationTools

noncomputable section
namespace ArithmeticCore.Pipeline.ResidueLifting2
open coordinateData.V Module IsLocalRing RiemannRochTools Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem polarForm_apply (φ : F) (P : Place2 k F) : (principalDivisorOfFunction k φ)⁻ P = max (-P.ord2 φ) 0 := by
  rw [← principal_divisor_apply]; rfl

theorem pole_divisor_eq_zero_of_le_one {φ : F} {P : Place2 k F} (h : P.1 φ ≤ 1) : (principalDivisorOfFunction k φ)⁻ P = 0 := by
  have := (P.order_nonneg_iff_valuation_le_one2 φ).2 h
  rw [polarForm_apply]; omega

theorem one_le_pole_divisor_of_not_le_one {φ : F} {P : Place2 k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (principalDivisorOfFunction k φ)⁻ P := by
  have := mt (P.order_nonneg_iff_valuation_le_one2 φ).1 h
  rw [polarForm_apply]; omega

theorem eventually_mem_space_nsmul_pole_divisor {φ y : F} (h : ∀ P : Place2 k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ riemannRochSpace (n • (principalDivisorOfFunction k φ)⁻) := by
  obtain ⟨E, hESupp, hE⟩ := exists_effective_divisor_mem (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (principalDivisorOfFunction k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [pole_divisor_eq_zero_of_le_one s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (one_le_pole_divisor_of_not_le_one s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem eventually_le_degree_add_smul_pole {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((principalDivisorOfFunction k φ)⁻ + n • (principalDivisorOfFunction k φ)⁻).degree := by
  have := finite_dimensional_over_parameter h
  have : (1 : ℤ) ≤ (principalDivisorOfFunction k φ)⁻.degree := by
    rw [degree_pole_divisor_eq_finrank h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem exists_mem_space_val_eq_sub_one [CharZero k] (hIndexJ : LargeDegreeDimensionAndApproximation) (D : Divisor3 k F) (A : Finset (Place2 k F)) {P : Place2 k F} (hP : P ∉ A)
    (hd : 2 * (genus2 k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ riemannRochSpace D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, point2 R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, degree_sum_single, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, point2 R - point2 P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (hIndexJ k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (hIndexJ k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : riemannRochSpace (D - ∑ R ∈ insert P A, point2 R) ≤
      riemannRochSpace (D - ∑ R ∈ insert P A, point2 R - point2 P) => by
    have := Submodule.finrank_mono le
    unfold divisorSpaceDimension at e1 e2
    omega
  refine ⟨y, divisor_space_mono (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, sum_single_apply]; split_ifs <;> omega
  · rw [valuation_eq_of_mem_not_mem_sub_point h1 h2, Finsupp.sub_apply, sum_single_apply, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := mem_riemann_roch_iff_valuation_le.1 h1 R
    rwa [Finsupp.sub_apply, sum_single_apply, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem mem_local_ring_of_mem_gen {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ localizedCoordinateSubring W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem algebraMap_mem_local_ring {a : K} (h : a ∈ W) : algebraMap K L a ∈ localizedCoordinateSubring W f U :=
  (U.mem_or_inv_mem f).elim (fun e => mem_local_ring_of_mem_gen (.inl rfl) e (algebraMap_mem_gen h))
    fun e => mem_local_ring_of_mem_gen (.inr rfl) e (algebraMap_mem_gen h)

end ArithmeticCore.Pipeline.ResidueLifting2
