/- Reading edition
Computes Frobenius powers of perturbed and rescaled zeroth Witt coordinates and
establishes filtration bounds for coefficients arising after clearing denominators.
-/

import P.Arithmetic.C.ClearedDenominatorPerturbationFamily
import P.Arithmetic.W.WittRescalingModuloHighIndexMonomials
import P.Vojta.P.ProductBoundForGrowthIterates

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace ClearedDenominatorPerturbation

def scaledFrobeniusVariable (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : CoordPolynomial S fun _ : Option ι => m + 1 :=
  C r * zerothVariable m none ^ p ^ m

lemma scaled_variable_pow_prime_pow {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : CoordPolynomial S fun _ : Option ι => m + 1) * C a * zerothVariable m none) ^ p ^ m =
      scaledFrobeniusVariable p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have hPowPos7 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hFrobPow : ((δ : CoordPolynomial S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow hPowPos7]
  rw [mul_pow, mul_pow, hFrobPow, scaledFrobeniusVariable, map_mul, map_pow, map_natCast]

lemma one_add_scaled_variable_pow_prime_pow {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : CoordPolynomial S fun _ : Option ι => m + 1) * C a * zerothVariable m none) ^ p ^ m =
      1 + scaledFrobeniusVariable p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, scaled_variable_pow_prime_pow hδ]

lemma neg_geom_sum_pow_prime_pow {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : CoordPolynomial S fun _ : Option ι => m + 1) * C a * zerothVariable m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-scaledFrobeniusVariable p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := CoordPolynomial S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, scaled_variable_pow_prime_pow hδ]

lemma perturbed_scale_coeff_zero_pow {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (perturbedScale p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + scaledFrobeniusVariable p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have hCoeffMul : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (perturbedScale p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : CoordPolynomial S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * zerothVariable m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [perturbedScale, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, witt_variables_coeff_zero12]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : CoordPolynomial S fun _ : Option ι => m + 1) := by
      rw [← map_mul, hCoeffMul, map_one]
    linear_combination (-(δ : CoordPolynomial S fun _ : Option ι => m + 1) * zerothVariable m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, one_add_scaled_variable_pow_prime_pow hδ]

lemma rescaled_witt_family_coeff_zero {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (rescaledWittFamily p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : CoordPolynomial S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * zerothVariable m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : CoordPolynomial S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          zerothVariable m none)) ^ i) ^ (-e l).toNat) * (1 + zerothVariable m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [rescaledWittFamily, truncatedOneAddZPow, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, witt_variables_coeff_zero12]

lemma prod_rescaled_coeff_zero_pow {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : CoordinateFamily p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (rescaledWittFamily p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + scaledFrobeniusVariable p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-scaledFrobeniusVariable p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + zerothVariable m (some l)) ^ (D * p ^ m) := by
  simp only [rescaled_witt_family_coeff_zero, ← Finset.prod_pow]
  rw [← one_add_scaled_variable_pow_prime_pow hδ, ← neg_geom_sum_pow_prime_pow hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem cleared_perturbation_quotient_eq (hSub : WittFiltrationCriterion) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : WittCoordinatePolynomial K (m + 1) ι) (e : ι → ℤ) (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : CoordinateFamily p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, WittCoeffAgreement2 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : CoordinateFamily p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (highIndexMonomialIdeal p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (scaledFrobeniusVariable p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          rescaledWittJet p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (highIndexMonomialIdeal p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          clearedEvaluation p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := rescaling_identity_mod_high_index (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (perturbedScale p m ι u δ) (perturbedNormalizedFamily p m u'))
      fun l => WittVector.teichmuller p (truncatedInverseFactors p m (B + 1) t l)) R =
      ev K _ (unitPerturbationFamily p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [perturbed_scale_coeff_zero_pow hδ u u₁ hu N, prod_rescaled_coeff_zero_pow hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := scaledFrobeniusVariable p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with hDataZ
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (highIndexMonomialIdeal p m Γ (Option ι) S B) with hAuxBound6
  have hPowPos7 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hConstZero : constantCoeff (-Z) = 0 := by
    rw [map_neg, hDataZ, scaledFrobeniusVariable, map_mul, map_pow, zerothVariable, constantCoeff_X, zero_pow hPowPos7, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (pow_mem_ideal_of_constant_zero hΓ hConstZero B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have hEvalEq : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [hEvalEq]
  unfold clearedEvaluation
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + zerothVariable m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (unitPerturbationFamily p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem scaled_eval_mul_coeff_bound (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : CoordPolynomial S fun _ : Option ι => m + 1) (J : WittMultiIndex fun _ : Option ι => m + 1)
    (hIndexJ : index p m Γ J < (θ + 1) * p ^ m)
    (affine_height_le_projection_add_const : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * evalSpace p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ evalSpace p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (scaledFrobeniusVariable p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * evalSpace p K (m + 1) w (a + b) := by
  classical
  set v0 := firstWittIdx m (none : Option ι) with hNz2
  have hE : Polynomial.eval₂ (Int.castRingHom _) (scaledFrobeniusVariable p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaledFrobeniusVariable, zerothVariable, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, hNz2]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (scaledFrobeniusVariable p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := hAssume2 p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have hJDecomp : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := index_add_single_zeroth (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← hJDecomp] at hidx
    have hPowPos7 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have hjLeTheta : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have hIndexLt : index p m Γ J' < θ * p ^ m := by omega
    have hLowJ := affine_height_le_projection_add_const J' hIndexLt
    have hMem : s * ((F.coeff j : S) * r ^ j) ∈ evalSpace p K (m + 1) w b := by
      have hF' := intCast_mem_evaluatedFiltration_zero hAssume2 (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j hjLeTheta)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * evalSpace p K (m + 1) w a * evalSpace p K (m + 1) w b := Submodule.mul_mem_mul hLowJ hMem
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem cleared_evaluation_coeff_bound {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : CoordPolynomial K fun _ : Option ι ⊕ ι => m + 1) (hRMem12 : R ∈ weightAtMost p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : CoordinateFamily p ι S) (y : Option ι × κ → WittVector p S)
    (J : WittMultiIndex fun _ : Option ι => m + 1) (hIndexJ : wittWeight2 p J < (θ + 1) * p ^ m) :
    (clearedEvaluation p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      evalSpace p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set coeffMap : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hFrameCond
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) coeffMap with hφ
  set U := universalWittVariables2 p m K ι κ with hU
  have hKey := cleared_evaluation_coeff_mem (κ := κ) b δ D k θ hδ R hRMem12 J hIndexJ
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := CoordIndex fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (coeffMap v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, WittCoeffAgreement2 (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (coeffMap v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, universalWittVariables2, wittVariables, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have hCoeffComp : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (clearedEvaluation p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      clearedEvaluation p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold clearedEvaluation
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, zerothVariable, map_X]
    · have h1 := ScaledComponentRepresentation.ev_map_algHom
          (MvPolynomial.mapAlgHom (σ := CoordIndex fun _ : Option ι => m + 1) φ)
        (unitPerturbationFamily p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have hMapEq : (MvPolynomial.mapAlgHom (σ := CoordIndex fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [hMapEq, unitPerturbationFamily_map, hCoeffComp] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact ev_unitPerturbationFamily_congr m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem hKey

end ClearedDenominatorPerturbation

end ArithmeticCore.FixedDegree2
