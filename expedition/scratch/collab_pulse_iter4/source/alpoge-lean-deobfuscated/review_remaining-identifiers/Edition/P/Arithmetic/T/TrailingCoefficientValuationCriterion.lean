/- Reading edition
If all partial derivatives of the coordinates lie in the valuation ring,
so does their determinant. A nonzero root of value below one forces
the evaluated trailing coefficient to have value below one as well.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace TrailingCoeffCriterion

variable {K : Type} [Field K] {n : ℕ}

theorem aeval_mem_of_contains_coords3 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : ContainsCoords O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuation_mul_lt_one_of_mem_right2 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem derivation_aeval_eq_aeval_pderiv [CharZero K] {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : isDualDerivationBasis D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem derivative_det_mem [CharZero K] {O : ValuationSubring K} (D : Fin n → Derivation ℚ K K) {u : Fin n → K}
    (h : ∀ l j, D j (u l) ∈ O) : jacobianDet4 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun l j => ⟨D j (u l), h l j⟩
  have hM : jacobianDet4 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [hM]
  exact M.det.2

theorem generated_mono [CharZero K] {g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : HasBoundedFieldGenerators g z) : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => alg_of_size_mono2 h (hw l), hgen⟩

theorem alg_of_size_two_coord2 (z : Fin n → K) (l : Fin n) : AlgOfSize2 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, hAddBounded, -⟩ :=
    polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, hAddBounded (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

theorem alg_of_size_aeval_of_bounded4 (z : Fin n → K) {b : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : Bounded2 b p) :
    AlgOfSize2 (b + 2) z (aeval z p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hComponent, -⟩ := polynomial_bound_properties2 (Fin n) (Option (Fin n)) b b p 0
  have h1 : Bounded2 (b + 1) (-rename some p : MvPolynomial (Option (Fin n)) ℤ) :=
    (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (rename some p) 0).2.2.2.2.1
      (polynomial_bound_mono (Nat.le_succ b) (hComponent hp some))
  have h2 : Bounded2 (b + 1) (X none : MvPolynomial (Option (Fin n)) ℤ) :=
    polynomial_bound_mono (by omega) ((polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1 none)
  refine ⟨-rename some p + X none, ?_,
    (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (-rename some p) (X none)).2.2.2.2.2.1 h1 h2,
    by simp [aeval_rename, Function.comp_def]⟩
  intro h0
  have hmem : (none : Option (Fin n)) ∈ (rename some p).vars := by
    rw [neg_add_eq_zero.mp h0, vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact Option.some_ne_none j hj

theorem aeval_option_eq_eval2 (z : Fin n → K) (c : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim c z) H =
      (optionEquivLeft ℤ (Fin n) H).eval₂ (aeval z).toRingHom c := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some]

theorem trailing_coeff_valuation_lt {O : ValuationSubring K} {z : Fin n → K} (hz : ContainsCoords O z) {c : K}
    (hc : c ≠ 0) (hWitness : O.valuation c < 1) {Q : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hQ : Q.eval₂ (aeval z).toRingHom c = 0) : O.valuation (aeval z Q.trailingCoeff) < 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have h0 : Q.trailingCoeff = Q'.coeff 0 := by
    have h := Polynomial.coeff_mul_X_pow Q' k 0
    rw [zero_add] at h
    unfold Polynomial.trailingCoeff
    rw [← hk, hQ', mul_comm, h]
  have h1 : Q'.eval₂ (aeval z).toRingHom c = 0 := by
    rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ hc)
  have h3 : Q'.eval₂ (aeval z).toRingHom c =
      (Q'.divX).eval₂ (aeval z).toRingHom c * c + (aeval z).toRingHom (Q'.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q']
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have h4 : (aeval z).toRingHom Q.trailingCoeff = -(c * (Q'.divX).eval₂ (aeval z).toRingHom c) := by
    rw [h0]
    linear_combination h1 - h3
  change O.valuation ((aeval z).toRingHom Q.trailingCoeff) < 1
  rw [h4, Valuation.map_neg]
  exact valuation_mul_lt_one_of_mem_right2 hWitness
    (eval₂_mem _ (fun r => aeval_mem_of_contains_coords3 hz r) _ ((O.valuation_le_one_iff c).mp hWitness.le))

end TrailingCoeffCriterion

open TrailingCoeffCriterion in
theorem small_derivative_criterion : TrailingCoeffCriterion := by
  intro hSAux hRefinement G G' hLift _ hDescent hSA g K _ _ O n z D c hSpan hD hz hc hcs hcSpec hStarEq
  have hG : Good G := hLift.1
  obtain ⟨H, hHSpec, hHBounded, hHNonneg3⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have hQNeZero : Q ≠ 0 := by
    rw [hQ]
    exact fun h => hHSpec ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLast, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) g g 0 0
  have hTrailingBounded : Bounded2 g Q.trailingCoeff := hQ ▸ (hLast H hHBounded).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp hQNeZero
  have hTrailingRel := trailing_coeff_valuation_lt hz hc hcSpec (hQ ▸ (aeval_option_eq_eval2 z c H).symm.trans hHNonneg3)
  obtain ⟨p, i, hpb, -, hpVal, hpu⟩ := hSAux K O n g z Q.trailingCoeff hz hc0 hTrailingBounded hTrailingRel
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have hJacEq : jacobianDet4 D z' = aeval z (pderiv i p) := by rw [hz', (hRefinement K n D z).1 hD i, derivation_aeval_eq_aeval_pderiv hD]
  have hJacValOne : O.valuation (jacobianDet4 D z') = 1 := hJacEq ▸ hpu
  have hJacNeZero : jacobianDet4 D z' ≠ 0 := fun h => by rw [h, map_zero] at hJacValOne; exact zero_ne_one hJacValOne
  obtain ⟨hDerivInput, D', hD', hchain⟩ := (hRefinement K n D z').2 hJacNeZero
  have hg1 : 2 * (g * g + g) + 3 ≤ G^[4] g := by
    have hB : g * g + g ≤ G^[2] g := hG.val_add_le (hG.val_prod_le_add le_rfl le_rfl) (hG.le_growth_iterate 1 g)
    have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
    exact hG.val_add_le (hG.val_prod_le_add (le_trans (by norm_num) h3) hB) (hG.up h3 (by norm_num))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have hG1Le : g₁ ≤ G' g := hLift.le (hg₁ ▸ hg1) (by norm_num)
  have hTripleLe : G (G (G g₁)) ≤ G' g := hLift.le (i := 3 + 4) (hG.iterate_mono_step 3 (hg₁ ▸ hg1)) (by norm_num)
  have hpz : AlgOfSize2 g₁ z (aeval z p) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z hpb)
  have hDerivSize : AlgOfSize2 g₁ z (aeval z (pderiv i p)) := alg_of_size_mono2 (by omega) (alg_of_size_aeval_of_bounded4 z (hpd hpb i))
  have hzSize : ∀ l, AlgOfSize2 g₁ z (z l) := fun l => alg_of_size_mono2 (by omega) (alg_of_size_two_coord2 z l)
  have hzPrimeSize : ∀ l, AlgOfSize2 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using hzSize l
  have hzPrimeMem : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aeval_mem_of_contains_coords3 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨hDescentBound, hDescentDeriv⟩ := hDescent g₁ K n z z' (generated_mono (by omega) hSpan) hDerivInput hzPrimeSize
  have hDerivMem : ∀ x ∈ O, AlgOfSize2 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize2 (G (G (G g₁))) z x := (hDescentDeriv (G (G g₁)) (hG.le_growth_iterate 2 g₁) x).2 hxs
    have hUpdateMem4 : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize2 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, alg_of_size_mono2 hTripleLe hxz⟩
      · simpa [Function.update_apply, hl] using ⟨hzPrimeMem l, alg_of_size_mono2 hG1Le (hzPrimeSize l)⟩
    have hmem : jacobianDet4 D (Function.update z' j x) ∈ O := derivative_det_mem D fun l k => hStarEq _ (hUpdateMem4 l).1 (hUpdateMem4 l).2 k
    have hinv : (jacobianDet4 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hJacValOne, inv_one])
    have h3 : D' j x = jacobianDet4 D (Function.update z' j x) * (jacobianDet4 D z')⁻¹ := by
      rw [← (hRefinement K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ hJacNeZero]
    rw [h3]
    exact mul_mem hmem hinv
  have hzPrimeValLt : O.valuation (z' i) < 1 := by simpa [hz'] using hpVal
  obtain ⟨O', hOPrimeProp, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i hDescentBound hD' ⟨hz.1, hzPrimeMem⟩ hzPrimeValLt hDerivMem
  have hto : ∀ x, AlgOfSize2 g₁ z x → AlgOfSize2 (G g₁) z' x := fun x hx => (hDescentDeriv g₁ le_rfl x).1 hx
  refine ⟨O', hOPrimeProp, fun j x hx => ?_, fun x hx => hdom x (hto x (alg_of_size_mono2 (by omega) hx))⟩
  have hzMemOPrime : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (hzSize l))).1 (hz.2 l)
  have hUpdateMem4 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using hzMemOPrime l
  have hmem : jacobianDet4 D' (Function.update z j x) ∈ O' := derivative_det_mem D' fun l k => hstab k _ (hUpdateMem4 l)
  have hJacMemOPrime : jacobianDet4 D z' ∈ O' := by rw [hJacEq]; exact (hdom _ (hto _ hDerivSize)).1 (aeval_mem_of_contains_coords3 hz _)
  rw [← (hRefinement K n D z).1 hD j x, hchain]
  exact mul_mem hmem hJacMemOPrime

end ArithmeticCore.ProofSteps
