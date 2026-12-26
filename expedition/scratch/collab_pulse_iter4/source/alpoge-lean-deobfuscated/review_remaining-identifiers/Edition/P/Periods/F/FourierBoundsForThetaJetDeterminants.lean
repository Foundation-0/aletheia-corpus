/- Reading edition
Rewrites weighted theta terms as Fourier monomials and combines coefficient bounds for
scaled jet entries to bound fourth powers of theta jet determinants.
-/

import P.AdditionalResults.F.FourierDependenceAndThetaExpansions
import P.Periods.T.ThetaJetChangesAndReducedPointBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem theta_term_uniform_bound (h : (Ω.map im).PosDef) (b : RealCoordinatePair (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (shiftedIndex3 b l)).prod * (expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := exists_term_exp_bound h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := norm_le_exp_bound2 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖shiftedIndex3 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, norm_exp_pi_i, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem thetaSeries_eq_tsum2 (z : Fin g → ℂ) (b : BoundedCoordinatePair (Fin g) M) :
    thetaSeries M Ω z b =
    characteristicPhase4 b * ∑' l, expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ z)) * term Ω
      (boundedToRealPair b) l := by
  rw [thetaSeries, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = shiftedIndex3 (boundedToRealPair b) l := by
    funext j; simp [shiftedIndex3, boundedToRealPair]
  have e' : 2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = complexifyVector (boundedToRealPair b).1 ⬝ᵥ complexifyVector
      (boundedToRealPair b).2 +
      2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (boundedToRealPair b).1 i) ⬝ᵥ complexifyVector (boundedToRealPair b).2 := by
    simp only [dotProduct, shiftedIndex3, complexifyVector, boundedToRealPair, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [characteristicPhase4, term, ← exp_pi_i_add, ← exp_pi_i_add, expPiI]
  congr 1
  linear_combination Real.pi * I * e'

private theorem hasDerivAt_thetaSeries_perturb (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : BoundedCoordinatePair (Fin g) M) : HasDerivAt (fun s : ℂ => thetaSeries M (Ω + s • D) (z + s • w) b)
      (characteristicPhase4 b * (Real.pi * I * ∑' l,
        (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ D *ᵥ shiftedIndex3 (boundedToRealPair b) l + 2 *
        (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ w)) *
        (expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ z)) * term Ω (boundedToRealPair b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := theta_term_uniform_bound h (boundedToRealPair b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (boundedToRealPair b) l =
      expPiI (s * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ D *ᵥ shiftedIndex3 (boundedToRealPair b) l + 2 *
        (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ w))) *
        (expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ z)) * term Ω
          (boundedToRealPair b) l) := by
    simp only [term, ← exp_pi_i_add, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [thetaSeries_eq_tsum2, e]
  refine (hasDerivAt_tsum_linear_twist (lt_min one_pos (div_pos hε h0))
    (summable_exp_neg_lattice_l1.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem deriv_thetaSeries_symmetricDirection (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : BoundedCoordinatePair (Fin g) M) (e : Bool)
    (p : SymmetricIndex g) :
      deriv (fun s : ℂ => thetaSeries M (Ω + s • symmetricDirection p) z b) 0 / (2 * Real.pi * I) =
      characteristicPhase4 b * weightedThetaJetSeries e Ω z (boundedToRealPair b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ symmetricDirection p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [symmetricDirection, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (hasDerivAt_thetaSeries_perturb h (symmetricDirection p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, weightedThetaJetSeries, thetaJetWeight]
  field_simp

theorem summable_weighted_theta_terms2 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : RealCoordinatePair (Fin g)) (t : ThetaColumnIndex g) :
    Summable fun l =>
      ‖thetaJetWeight e (shiftedIndex3 b l) t * (expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (shiftedIndex3 b l)).prod * (expPiI (2 * (shiftedIndex3 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := theta_term_uniform_bound h b m ‖z‖
    exact (summable_exp_neg_lattice_l1.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [thetaJetWeight, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [thetaJetWeight, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [thetaJetWeight]
    · simpa [thetaJetWeight] using key [j]
  · simpa [thetaJetWeight] using key [p.1.1, p.1.2]

theorem weighted_theta_sum_add_lattice2 (e : Bool) (z : Fin g → ℂ) (b : RealCoordinatePair (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    weightedThetaJetSeries e Ω z (b + integerToRealPair l) = expPiI ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 b
      (integerToRealPair l)) • weightedThetaJetSeries e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, weightedThetaJetSeries, weightedThetaJetSeries, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    thetaJetWeight e (shiftedIndex3 b n) t * (expPiI (2 * (shiftedIndex3 b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : shiftedIndex3 (b + integerToRealPair l) n = shiftedIndex3 b (n + l.1) := by
    funext i; simp [shiftedIndex3, integerToRealPair]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + integerToRealPair l).1 i) ⬝ᵥ complexifyVector
    (b + integerToRealPair l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 b (integerToRealPair l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ complexifyVector b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, symplecticPairing3, complexifyVector, integerToRealPair, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, exp_pi_i_add _ (2 * _),
    exp_pi_i_two_mul_int, mul_one,
    add_left_comm, exp_pi_i_add]
  ring

theorem thetaJetEntry_inl (h : IsPeriodMatrix P.1) (b : BoundedCoordinatePair (Fin g) M) :
    thetaJetEntry M P (.inl b) = characteristicPhase4 b • weightedThetaJetSeries false P.1 0 (boundedToRealPair b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [thetaJetEntry, combinedThetaValue, weightedThetaJetSeries, thetaJetWeight, thetaConstant, thetaSeries_eq_tsum2]
  · simp [thetaJetEntry, combinedThetaValue, weightedThetaJetSeries, thetaJetWeight]
  · exact deriv_thetaSeries_symmetricDirection h.2 0 b false p

theorem thetaJetEntry_inr (h : IsPeriodMatrix P.1) (b : BoundedCoordinatePair (Fin g) M) :
    thetaJetEntry M P (.inr b) = characteristicPhase4 b • weightedThetaJetSeries true P.1 P.2 (boundedToRealPair b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [thetaJetEntry, combinedThetaValue, weightedThetaJetSeries, thetaJetWeight, thetaSeries_eq_tsum2]
  · have h1 := (hasDerivAt_thetaSeries_perturb h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [thetaJetEntry, combinedThetaValue, Sum.elim_inr, h1, weightedThetaJetSeries, thetaJetWeight, ite_true]
    field_simp
  · exact deriv_thetaSeries_symmetricDirection h.2 P.2 b true p

theorem hasDerivAt_thetaSeries_translate (h : IsPeriodMatrix P.1) (b : BoundedCoordinatePair (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => thetaSeries M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, thetaJetEntry M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := hasDerivAt_thetaSeries_perturb h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (summable_weighted_theta_terms2 h.2 true P.2 (boundedToRealPair b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ w *
    (expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ P.2)) * term P.1 (boundedToRealPair b) l) =
      ∑ j, weightedThetaJetSeries true P.1 P.2 (boundedToRealPair b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [thetaJetWeight, ite_true]; ring
  simp only [h3, thetaJetEntry_inr h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2 BoundedFourierSystems

variable {g M : ℕ}

private noncomputable def shiftedThetaExponent (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (sym2SumSquares v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbs_le_theta_exponent_degree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (shiftedThetaExponent k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem theta_term_eq_phase_mul_monomial (e : Bool) (b : BoundedCoordinatePair (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * shiftedIndex3 (boundedToRealPair b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
      (expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ if e then (thetaPointOfCoords M ξ).2 else 0)) *
        term (thetaPointOfCoords M ξ).1 (boundedToRealPair b) l) =
      expPiI ((fun i => 2 * (l i : ℂ) + (boundedToRealPair b).1 i) ⬝ᵥ complexifyVector
        (boundedToRealPair b).2) *
        fourierMonomial (shiftedThetaExponent (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, shiftedThetaExponent k v s * ξ s =
      shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ periodMatrixOfCoords M (ξ ∘ .inl) *ᵥ shiftedIndex3
        (boundedToRealPair b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, quadratic_form_eq_exponent_sum h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ (thetaPointOfCoords M ξ).1 *ᵥ shiftedIndex3
    (boundedToRealPair b) l =
      shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ periodMatrixOfCoords M (ξ ∘ .inl) *ᵥ shiftedIndex3
        (boundedToRealPair b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [thetaPointOfCoords, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, fourierMonomial, fourierMonomial, h1]
  cases e with
  | false =>
    simp only [expPiI, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ (thetaPointOfCoords M ξ).2) + ∑ s,
          thetaCoordinateShiftExponent g M s * ξ s := by
      simp only [Fintype.sum_sum_type, thetaCoordinateShiftExponent, thetaPointOfCoords, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [expPiI, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem bounded_fourier_weighted_theta_sum (e : Bool) (b : BoundedCoordinatePair (Fin g) M) (t : ThetaColumnIndex g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * thetaJetWeight e x t = p v) :
    HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} (A + 2 * g) fun ξ =>
      (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (c * weightedThetaJetSeries e (thetaPointOfCoords M ξ).1 (if e then (thetaPointOfCoords M ξ).2 else 0)
          (boundedToRealPair b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hScaleEq : ∀ l i, (M : ℂ) * shiftedIndex3 (boundedToRealPair b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [shiftedIndex3, boundedToRealPair, v]
    push_cast
    field_simp
  have hExpSum : ∀ ξ l,
    p (v l) * expPiI ((fun i => 2 * (l i : ℂ) + (boundedToRealPair b).1 i) ⬝ᵥ complexifyVector
    (boundedToRealPair b).2) *
      fourierMonomial (shiftedThetaExponent (if e then M else 0) (v l)) ξ =
      (if e then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (c * (thetaJetWeight e (shiftedIndex3 (boundedToRealPair b) l) t *
        (expPiI (2 * (shiftedIndex3 (boundedToRealPair b) l ⬝ᵥ if e then (thetaPointOfCoords M ξ).2 else 0)) *
          term (thetaPointOfCoords M ξ).1 (boundedToRealPair b) l))) := fun ξ l => by
    rw [mul_assoc, ← theta_term_eq_phase_mul_monomial e b (hScaleEq l), ← hw _ _ (hScaleEq l)]
    ring
  simp only [weightedThetaJetSeries, ← tsum_mul_left, ← hExpSum]
  refine bounded_expansion_of_finite_fibres (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((IsSumOfRootsOfUnity.int_cast2 (p (v l))).mul (.of_finite_order (theta_phase_of_finite_order b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbs_le_theta_exponent_degree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := exists_finset_covering_lattice_box b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbs_le_theta_exponent_degree _ (v l) i⟩
  · simp only [hExpSum]
    exact ((summable_weighted_theta_terms2 hξ.2 e _ (boundedToRealPair b) t).of_norm.mul_left _).mul_left
      _

private theorem ThetaJetTransformation.bounded_fourier_weighted_jet_entry (hM : M ≠ 0) (s : ThetaJetTransformation g M)
    (r : ThetaRowIndex g M)
    (t : ThetaColumnIndex g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * thetaJetWeight r.isRight x t = p v) :
    HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (c * s.transformedJetRow (thetaPointOfCoords M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.phasePow r⟩
  have h2 (b : BoundedCoordinatePair (Fin g) M) : IsOfFinOrder (characteristicPhase4 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, characteristicPhase_pow_eq_one b⟩
  cases r with
  | inl b =>
    refine (((bounded_fourier_weighted_theta_sum false (s.left b) t hp hw).root_of_unity_mul (h2 (s.left b))).root_of_unity_mul
      h1).congr
      fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inl, thetaJetEntry_inl hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((bounded_fourier_weighted_theta_sum true (s.right b) t hp hw).root_of_unity_mul (h2 (s.right b))).root_of_unity_mul
      h1).congr
      fun ξ hξ => ?_
    simp only [transformedJetRow, Sum.map_inr, thetaJetEntry_inr hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem ThetaJetTransformation.hasBoundedFourierExpansion_jet (hM : M ≠ 0) (s : ThetaJetTransformation g M)
    (r : ThetaRowIndex g M) (e : Bool) :
    HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) * s.transformedJetRow (thetaPointOfCoords M ξ) r
        (.inl (.inl e)) := by
  have key := s.bounded_fourier_weighted_jet_entry hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [thetaJetWeight]
  simpa only [one_mul, zero_add] using key

private theorem ThetaJetTransformation.bounded_fourier_scaled_jet_entry (hM : M ≠ 0) (s : ThetaJetTransformation g M)
    (r : ThetaRowIndex g M)
    (t : ThetaColumnIndex g) :
      HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ else 1) *
        (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.bounded_fourier_weighted_jet_entry hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [thetaJetWeight]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.bounded_fourier_weighted_jet_entry hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [thetaJetWeight]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.bounded_fourier_weighted_jet_entry hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [thetaJetWeight, Int.cast_mul, ← h]
      ring

theorem ThetaJetTransformation.bounded_fourier_scaled_det_fourth (hM : M ≠ 0) (s : ThetaJetTransformation g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → ThetaRowIndex g M) (u : ι → ThetaColumnIndex g) :
    HasBoundedFourierExpansion {ξ | IsPeriodMatrix (thetaPointOfCoords M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      fourierMonomial (thetaCoordinateShiftExponent g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)).det ^ 4) := by
  have hDet := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then fourierMonomial (thetaCoordinateShiftExponent g M) ξ
    else 1) * (M ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j))) fun i j =>
      s.bounded_fourier_scaled_jet_entry hM (f i) (u j)
  refine (hDet.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end Reduction24

end
