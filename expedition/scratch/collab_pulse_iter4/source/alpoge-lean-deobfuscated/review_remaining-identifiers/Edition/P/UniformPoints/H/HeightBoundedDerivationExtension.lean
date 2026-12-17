/- Reading edition
Using height bounds on minimal polynomial coefficients, finds a bounded-degree nonzero
polynomial whose unit valuation guarantees that derivations cancelling on the base field
cancel on the whole field.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.DerivationExtension.W
open IntermediateField Set Polynomial Module
open UniformBounds2 (ht PreservesValuationRingOn one_le_height7 valuation_le_inv_height ht_le_of_forall_valuation_le exists_mem_valuation_eq_height)
open BoundContext (Over)
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {a b : K} {c c' : ℕ}

variable (k) in
def H (z : ι → K) (c : ℕ) (a : K) : Prop := ∀ O : ValuationSubring K, Over k O → O.valuation a ≤ ht z O ^ c

theorem H.mono (h : H k z c a) (e : c ≤ c') : H k z c' a := fun O o => (h O o).trans (pow_le_pow_right₀ (one_le_height7 z O) e)
theorem H.mul (h : H k z c a) (h' : H k z c' b) : H k z (c + c') (a * b) := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem height_eq_one_of_forall_mem {O : ValuationSubring K} (h : ∀ i, z i ∈ O) : ht z O = 1 :=
  le_antisymm (ht_le_of_forall_valuation_le le_rfl fun i => (O.valuation_le_one_iff _).2 (h i)) (one_le_height7 z O)
theorem one2 {O : ValuationSubring K} (e : O.valuation (a * b) = 1) (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) : O.valuation b = 1 := by
  rw [map_mul] at e
  exact le_antisymm h' (e.ge.trans (mul_le_of_le_one_left' h))

omit [Fintype ι] in
theorem valuation_aeval_le_one_of_forall_mem {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) (p : MvPolynomial ι k) : O.valuation (MvPolynomial.aeval z p) ≤ 1 := by
  rw [O.valuation_le_one_iff]
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact o r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)

omit [Fintype ι] in
theorem valuation_aeval_eq_one_of_dvd {O : ValuationSubring K} (o : Over k O) (h : ∀ i, z i ∈ O) {p q : MvPolynomial ι k} (d : p ∣ q)
    (e : O.valuation (MvPolynomial.aeval z q) = 1) : O.valuation (MvPolynomial.aeval z p) = 1 := by
  obtain ⟨r, rfl⟩ := d
  rw [mul_comm, map_mul (MvPolynomial.aeval z)] at e
  exact one2 e (valuation_aeval_le_one_of_forall_mem o h r) (valuation_aeval_le_one_of_forall_mem o h p)

theorem minpoly_coeff_mem_of_mem_all_extensions {F : Type} [Field F] [Algebra F K] (O : ValuationSubring K)
    (h : ∀ O' : ValuationSubring K, (∀ x : F, algebraMap F K x ∈ O → algebraMap F K x ∈ O') → a ∈ O') (i : ℕ) :
    algebraMap F K ((minpoly F a).coeff i) ∈ O := by
  have : IsIntegral (O.comap (algebraMap F K)) a := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K).toSubring K :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure (O.comap (algebraMap F K)) K) K)
    obtain ⟨V, l, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure (O.comap (algebraMap F K)) K).toSubring) (x := a) n
    exact m (h V fun x hx => l ((integralClosure (O.comap (algebraMap F K)) K).algebraMap_mem ⟨x, hx⟩))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F this, coeff_map]
  exact ((minpoly (O.comap (algebraMap F K)) a).coeff i).2

theorem div_mem_iff_valuation_le_of_ne_zero (O : ValuationSubring K) (hbNe22 : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hbNe22))]

variable [FiniteDimensional (adjoin k (range z)) K]

theorem scalar_descends (h : H k z c a) (O : ValuationSubring K) (o : Over k O) (i : ℕ) :
    O.valuation (algebraMap _ K ((minpoly (adjoin k (range z)) a).coeff i)) ≤ (ht z O ^ c) ^ ((minpoly (adjoin k (range z)) a).natDegree - i) := by
  obtain ⟨β, m, hValEq, e⟩ := exists_mem_valuation_eq_height z O
  have hBetaMemAdjoin : β ∈ adjoin k (range z) := by
    rcases m with rfl | m
    exacts [one_mem _, subset_adjoin _ _ m]
  obtain ⟨r, hr⟩ : ∃ r : adjoin k (range z), algebraMap _ K r = β ^ c := ⟨⟨β ^ c, pow_mem hBetaMemAdjoin c⟩, rfl⟩
  have hLowerPos : r ≠ 0 := fun q => pow_ne_zero c hValEq (by rw [← hr, q, map_zero])
  obtain ⟨a', rfl⟩ : ∃ a', a = r • a' := ⟨r⁻¹ • a, (smul_inv_smul₀ hLowerPos a).symm⟩
  rw [IsIntegrallyClosed.minpoly_smul hLowerPos (IsIntegral.of_finite _ a'), coeff_scaleRoots, natDegree_scaleRoots, map_mul, map_mul, map_pow,
    map_pow, hr, map_pow, e]
  refine mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (minpoly_coeff_mem_of_mem_all_extensions O (fun O' l => ?_) i))
  have t : ∀ x ∈ adjoin k (range z), O.valuation x ≤ ht z O → O'.valuation x ≤ O'.valuation β := fun x m q =>
    (div_mem_iff_valuation_le_of_ne_zero O' hValEq).1 (l ⟨x / β, div_mem m hBetaMemAdjoin⟩ ((div_mem_iff_valuation_le_of_ne_zero O hValEq).2 (q.trans e.ge)))
  have q : ht z O' ≤ O'.valuation β := ht_le_of_forall_valuation_le ((map_one O'.valuation).ge.trans (t 1 (one_mem _) ((map_one _).le.trans (one_le_height7 z O))))
    fun j => t _ (subset_adjoin _ _ ⟨j, rfl⟩) (valuation_le_inv_height z O j)
  have q' := (h O' fun x => l (algebraMap k _ x) (o x)).trans (pow_le_pow_left' q c)
  rw [← map_pow, ← div_mem_iff_valuation_le_of_ne_zero O' (pow_ne_zero c hValEq), Algebra.smul_def, hr, mul_div_cancel_left₀ _ (pow_ne_zero c hValEq)] at q'
  exact q'

theorem ev (h : H k z c a) (q : (adjoin k (range z))[X]) (hq : ∀ i, ∃ n : ℕ, q.coeff i = (minpoly (adjoin k (range z)) a).coeff (i + 1) * n) :
    H k z (c * finrank (adjoin k (range z)) K) (aeval a q) := by
  intro O o
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i _ => ?_
  obtain ⟨n, e⟩ := hq i
  by_cases l : i + 1 ≤ (minpoly (adjoin k (range z)) a).natDegree
  · rw [Algebra.smul_def, e, map_mul, map_mul, map_mul, map_pow, map_natCast, pow_mul]
    refine (mul_le_mul' (mul_le_mul' (scalar_descends h O o (i + 1)) ((O.valuation_le_one_iff _).2 (natCast_mem O n))) (pow_le_pow_left' (h O o) i)).trans ?_
    rw [mul_one, ← pow_add]
    have := minpoly.natDegree_le (A := adjoin k (range z)) a
    exact pow_le_pow_right₀ (one_le_pow₀ (one_le_height7 z O)) (by omega)
  · rw [e, coeff_eq_zero_of_natDegree_lt (not_le.1 l), zero_mul, zero_smul, map_zero]
    exact zero_le

theorem exists_bounded_multiple_in_adjoin (h : H k z c a) (a0 : a ≠ 0) : ∃ (r : adjoin k (range z)) (ψ : K), r ≠ 0 ∧ algebraMap _ K r = ψ * a ∧
    H k z (c * finrank (adjoin k (range z)) K) ψ ∧ H k z (c * finrank (adjoin k (range z)) K) (algebraMap _ K r) := by
  refine ⟨-(minpoly (adjoin k (range z)) a).coeff 0, aeval a (minpoly (adjoin k (range z)) a).divX,
    neg_ne_zero.2 (minpoly.coeff_zero_ne_zero (IsIntegral.of_finite _ a) a0), ?_,
    ev h _ fun i => ⟨1, by rw [coeff_divX, Nat.cast_one, mul_one]⟩, fun O o => ?_⟩
  · have := congrArg (aeval a) (divX_mul_X_add (minpoly (adjoin k (range z)) a))
    rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at this
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left this
  · rw [map_neg, Valuation.map_neg, pow_mul]
    exact (scalar_descends h O o 0).trans (pow_le_pow_right₀ (one_le_pow₀ (one_le_height7 z O)) (minpoly.natDegree_le (A := adjoin k (range z)) a))

variable [CharZero k] [Nonempty ι] (hDegreeBound31 : UniformPoints2.degreeBoundFromValuations) (hz : AlgebraicIndependent k z) {s : ℕ} (hs : finrank (adjoin k (range z)) K ≤ s)
include hDegreeBound31 hz hs

theorem norm2 (h : H k z c a) (a0 : a ≠ 0) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ c * s ∧
    ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation a = 1 := by
  obtain ⟨r, ψ, hLowerPos, e, h1, h2⟩ := exists_bounded_multiple_in_adjoin h a0
  have r1 : algebraMap _ K r ≠ 0 := (_root_.map_ne_zero _).2 hLowerPos
  obtain ⟨p, e', d⟩ := hDegreeBound31 k K ι z hz (algebraMap _ K r) r.2 r1 (c * finrank (adjoin k (range z)) K) 0 fun O hODvr => by
    rw [pow_zero, mul_one]
    exact h2 O hODvr.1
  refine ⟨p, fun q => r1 (by rw [e', q, map_zero]), le_trans d (Nat.mul_le_mul_left c hs), fun O o m q => ?_⟩
  rw [← e', e] at q
  exact one2 q ((h1 O o).trans_eq (by rw [height_eq_one_of_forall_mem m, one_pow])) ((h O o).trans_eq (by rw [height_eq_one_of_forall_mem m, one_pow]))

theorem exists_poly_derivation_extends (eta : UniformBounds2.derivationPreservationEtaleAdjoin) {θ φ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (restrictMap2 : φ ≠ 0) (h1 : H k z s φ) (h2 : H k z s (φ * θ)) :
    ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s * s + s) * s * s ∧ ∀ O, Over k O → (∀ i, z i ∈ O) →
      O.valuation (MvPolynomial.aeval z p) = 1 → ∀ δ : Derivation ℤ K K, PreservesValuationRingOn δ O (adjoin k (range z) : Set K) → PreservesValuationRingOn δ O univ := by
  have := UniformBounds2.charZero_of_algebra k (adjoin k (range z))
  obtain ⟨r, ψ, hLowerPos, e, h3, -⟩ := exists_bounded_multiple_in_adjoin h1 restrictMap2
  obtain ⟨t, ht', top'⟩ : ∃ t, H k z (s * s + s) t ∧ adjoin (adjoin k (range z)) {t} = ⊤ := by
    refine ⟨_, (h3.mono (Nat.mul_le_mul_left s hs)).mul h2, top_unique (top.ge.trans (adjoin_simple_le_iff.2 ?_))⟩
    have := smul_mem _ (x := r⁻¹) (mem_adjoin_simple_self (adjoin k (range z)) (ψ * (φ * θ)))
    rwa [show r⁻¹ • (ψ * (φ * θ)) = θ by rw [← mul_assoc, ← e, ← Algebra.smul_def, inv_smul_smul₀ hLowerPos]] at this
  have i := IsIntegral.of_finite (adjoin k (range z)) t
  obtain ⟨p, p0, d, hp⟩ := norm2 hDegreeBound31 hz hs ((ev ht' (derivative (minpoly _ t)) fun i => ⟨i + 1, by rw [coeff_derivative, Nat.cast_succ]⟩).mono
    (Nat.mul_le_mul_left _ hs)) ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ t))
  refine ⟨p, p0, d, fun O o m q δ hDeltaSpec x _ => ?_⟩
  refine eta (adjoin k (range z)) K O t (minpoly _ t) δ ⟨minpoly.monic i, minpoly.aeval _ t, fun n => (O.valuation_le_one_iff _).1
    ((scalar_descends ht' O o n).trans_eq (by rw [height_eq_one_of_forall_mem m, one_pow, one_pow])), hp O o m q⟩ ?_ x (top'.ge trivial)
  rintro _ ⟨y, rfl⟩
  exact hDeltaSpec _ y.2

theorem reduction_main (eta : UniformBounds2.derivationPreservationEtaleAdjoin) {θ : K} (top : adjoin (adjoin k (range z)) {θ} = ⊤) (T : Finset K) (hT : T.card ≤ s) (hZeroNotMem4 : 0 ∉ T)
    (h : ∀ τ, τ = θ ∨ τ ∈ T → ∃ φ ≠ 0, H k z s φ ∧ H k z s (φ * τ)) : ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ (s + 2) ^ 4 ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
        (∀ δ : Derivation ℤ K K, PreservesValuationRingOn δ O (adjoin k (range z) : Set K) → PreservesValuationRingOn δ O univ) ∧ ∀ τ ∈ T, O.valuation τ = 1 := by
  obtain ⟨φ, restrictMap2, h1, h2⟩ := h θ (.inl rfl)
  obtain ⟨p, p0, d, hp⟩ := exists_poly_derivation_extends hDegreeBound31 hz hs eta top restrictMap2 h1 h2
  have : ∀ τ ∈ T, ∃ p ≠ (0 : MvPolynomial ι k), p.totalDegree ≤ s * s + s * s ∧
      ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 → O.valuation τ = 1 := fun τ m => by
    obtain ⟨φ, restrictMap2, h1, h2⟩ := h τ (.inr m)
    obtain ⟨p, p0, d, hp⟩ := norm2 hDegreeBound31 hz hs h1 restrictMap2
    obtain ⟨q, q0, d', hq⟩ := norm2 hDegreeBound31 hz hs h2 (mul_ne_zero restrictMap2 fun e => hZeroNotMem4 (e ▸ m))
    refine ⟨p * q, mul_ne_zero p0 q0, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add d d'), fun O o m e => ?_⟩
    have := hq O o m (valuation_aeval_eq_one_of_dvd o m (dvd_mul_left _ _) e)
    rwa [map_mul, hp O o m (valuation_aeval_eq_one_of_dvd o m (dvd_mul_right _ _) e), one_mul] at this
  choose! q q0 d' hq using this
  refine ⟨p * ∏ τ ∈ T, q τ, mul_ne_zero p0 (Finset.prod_ne_zero_iff.2 q0), ?_, fun O o m e => ⟨hp O o m (valuation_aeval_eq_one_of_dvd o m (dvd_mul_right _ _) e),
    fun τ t => hq τ t O o m (valuation_aeval_eq_one_of_dvd o m ((Finset.dvd_prod_of_mem q t).mul_left p) e)⟩⟩
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add d ((MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ d').trans (Nat.mul_le_mul_right _ hT)))).trans ?_)
  exact Nat.le.intro (k := 5 * s ^ 3 + 24 * s ^ 2 + 32 * s + 16) (by ring)
end UniformPoints2.DerivationExtension.W
