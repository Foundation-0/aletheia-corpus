/- Reading edition
Relates theta values at rational characteristics to theta constants through a reindexing
equivalence and root-of-unity phases, then transfers frame-set conditions, cardinalities
and proportionality across the rescaling map.
-/

import P.Siegel.H.HalfCharacteristicThetaBases
import P.Siegel.H.HolomorphicFormsAndPolynomialDerivatives
import P.AbelianHeights.T.ThetaStructureRoadmapStatements

set_option autoImplicit false

noncomputable section
namespace Siegel2.Relations2
open ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial

variable {g : ℕ}

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl

theorem ex_intCast (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩

theorem ex_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _

theorem ex_int_mul2 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← exp_int_mul]; congr 1; ring

theorem characteristic_theta_eq_ex_mul_thetaConstant {M : ℕ} (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) (c : ThetaCharacteristic g M) (p q : Fin g → ℤ)
    (ha : ∀ j, -(y (.inr j) : ℂ) = ((c.1 j : ℕ) : ℂ) / M + p j)
    (hb : ∀ j, (y (.inl j) : ℂ) = ((c.2 j : ℕ) : ℂ) / M + q j) :
    exceptionRateNNReal τ y = ex (∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j)) *
      thetaConstant M τ c := by
  rw [exceptionRateNNReal, thetaConstant, thetaSeries, ← tsum_mul_left, ← (Equiv.addRight p).tsum_eq
    (fun n : Fin g → ℤ => ex _ * _)]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) =
      fun j => (((Equiv.addRight p n) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M := by
    ext j
    rw [ha j]; simp only [Equiv.coe_addRight, Pi.add_apply]; push_cast; ring
  simp only []
  rw [← hu, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j + p j) * q j, ?_⟩
  have e1 : ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) -
      ((fun j => -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (y (.inl j) : ℂ)) / 2 =
      ∑ j, ((y (.inr j) : ℂ) * (y (.inl j) : ℂ) / 2 + ((c.1 j : ℕ) : ℂ) / M * q j) +
      ((fun j => (n j : ℂ) + -(y (.inr j) : ℂ)) ⬝ᵥ fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) +
      ∑ j, ((n j : ℂ) + p j) * q j := by
    simp only [dotProduct, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((n j : ℂ) - (y (.inr j) : ℂ)) * hb j + (q j : ℂ) * ha j
  push_cast
  linear_combination (2 * Real.pi * I) * e1

section Level
variable {M : ℕ} [NeZero M]

def selectCoordinateBlock : LayeredIndex g M ≃ ThetaCharacteristic g M where
  toFun c := (fun j => -c (.inr j), fun j => c (.inl j))
  invFun c := Sum.elim c.2 fun j => -c.1 j
  left_inv c := by ext (j | j) <;> simp
  right_inv c := by ext j <;> simp

def logDeriv2 (c : LayeredIndex g M) : ℂ := ex ((∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) / (2 * M ^ 2))

omit [NeZero M] in
theorem blockVector_ne_zero (c : LayeredIndex g M) : logDeriv2 c ≠ 0 := ex_ne_zero _

theorem phase_pow_eq_one (c : LayeredIndex g M) : logDeriv2 c ^ (8 * M ^ 2) = 1 := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [logDeriv2, ← zpow_natCast, ← ex_int_mul2, ← ex_intCast (4 * (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ))]
  congr 1
  generalize (∑ j, (c (.inr j) : ℕ) * (c (.inl j) : ℕ) : ℕ) = S
  push_cast; field_simp; ring

theorem norm_phase_eq_one2 (c : LayeredIndex g M) : ‖logDeriv2 c‖ = 1 :=
  norm_eq_one_of_pow_eq_one (phase_pow_eq_one c) (by have := NeZero.ne M; positivity)

theorem fin_neg_zero_or_add_eq (a : Fin M) : ((a : ℕ) = 0 ∧ ((-a : Fin M) : ℕ) = 0) ∨ ((-a : Fin M) : ℕ) + a = M := by
  have h : ((-a : Fin M) : ℕ) = (M - a) % M := Fin.val_neg' a
  have := a.2
  rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
  · left; rw [h, h0]; simp
  · right; rw [h, Nat.mod_eq_of_lt (by omega)]; omega

theorem theta_eq_phase_mul_constant (τ : CoordinateFamily g) (c : LayeredIndex g M) : thetaConstantAtLevel M τ c = logDeriv2 c * thetaConstant M τ (selectCoordinateBlock c) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [thetaConstantAtLevel, characteristic_theta_eq_ex_mul_thetaConstant τ _ (selectCoordinateBlock c) (fun j => if (c (.inr j) : ℕ) = 0 then 0 else -1) 0]
  · congr 2
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    field_simp
  · intro j
    show _ = (((-c (.inr j) : Fin M) : ℕ) : ℂ) / M + _
    rcases fin_neg_zero_or_add_eq (c (.inr j)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr j) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr j)).2; omega
      have h' : (((-c (.inr j) : Fin M) : ℕ) : ℂ) + (c (.inr j) : ℕ) = M := by exact_mod_cast h
      rw [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  · intro j
    show _ = ((c (.inl j) : ℕ) : ℂ) / M + _
    simp

theorem dvd_four_mul_neg_parity (a : Fin M) (h : M ∣ 4 * (a : ℕ)) :
    M ∣ 4 * ((-a : Fin M) : ℕ) ∧ 4 * ((-a : Fin M) : ℕ) / M % 2 = 4 * (a : ℕ) / M % 2 := by
  have hM := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases fin_neg_zero_or_add_eq a with ⟨h1, h2⟩ | h1
  · simp [h1, h2]
  · obtain ⟨t, ht⟩ := h
    have htLtFour : t < 4 := by
      have := a.2
      by_contra hc
      have : M * 4 ≤ M * t := Nat.mul_le_mul_left _ (by omega)
      omega
    have e : 4 * ((-a : Fin M) : ℕ) = M * (4 - t) := by
      rw [Nat.mul_sub]; omega
    rw [e, ht, Nat.mul_div_cancel_left _ hM, Nat.mul_div_cancel_left _ hM]
    exact ⟨⟨_, rfl⟩, by omega⟩

theorem bij_on_transport_iff {α α' β β' : Type} (e : α ≃ α') (w : β ≃ β') {f : α → β} {f' : α' → β'} {T : Set α}
    {S : Set β} {S' : Set β'} (h : ∀ c ∈ T, f' (e c) = w (f c)) (hS : ∀ x, w x ∈ S' ↔ x ∈ S) :
    Set.BijOn f T S ↔ Set.BijOn f' (e '' T) S' := by
  constructor
  · rintro ⟨m, i, s⟩
    refine ⟨?_, ?_, fun y hy => ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [h c hc, hS]; exact m hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      rw [h c hc, h d hd] at hcd
      rw [i hc hd (w.injective hcd)]
    · obtain ⟨c, hc, e1⟩ := s ((hS (w.symm y)).1 (by simpa using hy))
      exact ⟨e c, ⟨c, hc, rfl⟩, by rw [h c hc, e1, w.apply_symm_apply]⟩
  · rintro ⟨m, i, s⟩
    refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_, fun y hy => ?_⟩
    · rw [← hS, ← h c hc]; exact m ⟨c, hc, rfl⟩
    · exact e.injective (i ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩ (by rw [h c hc, h d hd, hcd]))
    · obtain ⟨_, ⟨c, hc, rfl⟩, e1⟩ := s ((hS y).2 hy)
      exact ⟨c, hc, w.injective (by rw [← h c hc, e1])⟩

theorem frame_set_iff_map (T : Finset (LayeredIndex g M)) : isHalfCharacteristicSet T ↔ isCompleteCharacteristicSystem M (T.map selectCoordinateBlock.toEmbedding) := by
  have hq : (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ↔ ∀ c ∈ T.map selectCoordinateBlock.toEmbedding, isQuarterCharacteristic M c := by
    rw [Finset.forall_mem_map]
    refine forall₂_congr fun c _ => ⟨fun h j => ⟨(dvd_four_mul_neg_parity _ (h _)).1, h _⟩, fun h i => ?_⟩
    rcases i with j | j
    · exact (h j).2
    · have := (dvd_four_mul_neg_parity _ (h j).1).1
      rwa [show -(selectCoordinateBlock.toEmbedding c).1 j = c (.inr j) from neg_neg _] at this
  rw [isHalfCharacteristicSet, isCompleteCharacteristicSystem, ← hq]
  refine and_congr_right fun h => ?_
  rw [Finset.coe_map]
  refine bij_on_transport_iff selectCoordinateBlock ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodComm _ _)) (fun c hc => ?_)
    fun x => ⟨fun hx i => ?_, fun hx j => ⟨hx (.inr j), hx (.inl j)⟩⟩
  · exact Prod.ext (funext fun j => (dvd_four_mul_neg_parity _ (h c hc (.inr j))).2) rfl
  · rcases i with j | j
    · exact (hx j).2
    · exact (hx j).1

theorem frame_set_of_map_symm (T : Finset (ThetaCharacteristic g M)) (h : isCompleteCharacteristicSystem M T) :
    isHalfCharacteristicSet (T.map selectCoordinateBlock.symm.toEmbedding) ∧ (T.map selectCoordinateBlock.symm.toEmbedding).map selectCoordinateBlock.toEmbedding = T := by
  have e : (T.map (selectCoordinateBlock (g := g)).symm.toEmbedding).map selectCoordinateBlock.toEmbedding = T := by ext c; simp
  exact ⟨(frame_set_iff_map _).2 (by rwa [e]), e⟩

omit [NeZero M] in
theorem card_frame_set_eq {T : Finset (LayeredIndex g M)} (h : isHalfCharacteristicSet T) : T.card = 4 ^ g := by
  have h2 := h.2
  have e : {e : SymplecticIndex g → ℕ | ∀ i, e i < 2} = ↑(Fintype.piFinset fun _ : SymplecticIndex g => Finset.range 2) := by
    ext x; simp
  rw [e] at h2
  rw [Finset.card_nbij _ h2.1 h2.2.1 h2.2.2, Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
  rw [pow_add, ← mul_pow]; rfl

def toScaledCoord : (LayeredIndex g M → ℂ) →ₗ[ℂ] ThetaCharacteristic g M → ℂ :=
  LinearMap.pi fun c => (logDeriv2 (selectCoordinateBlock.symm c))⁻¹ • LinearMap.proj (selectCoordinateBlock.symm c)

theorem phase_mul_rescale_apply (x : LayeredIndex g M → ℂ) (i : LayeredIndex g M) : logDeriv2 i * toScaledCoord x (selectCoordinateBlock i) = x i := by
  simp [toScaledCoord, blockVector_ne_zero]

theorem rescale_theta_eq_constant (τ : CoordinateFamily g) : toScaledCoord (thetaConstantAtLevel M τ) = thetaConstant M τ := by
  ext c
  obtain ⟨i, rfl⟩ := selectCoordinateBlock.surjective c
  exact mul_left_cancel₀ (blockVector_ne_zero i) (by rw [phase_mul_rescale_apply, theta_eq_phase_mul_constant])

theorem rescale_injective : Function.Injective (toScaledCoord : (LayeredIndex g M → ℂ) → _) := fun x y h =>
  funext fun i => by rw [← phase_mul_rescale_apply x, ← phase_mul_rescale_apply y, h]

theorem prod_eq (x : LayeredIndex g M → ℂ) (T : Finset (LayeredIndex g M)) :
    ∏ i ∈ T, x i = (∏ i ∈ T, logDeriv2 i) * eval (toScaledCoord x) (characteristicMonomial (T.map selectCoordinateBlock.toEmbedding)) := by
  rw [characteristicMonomial, map_prod, Finset.prod_map, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_X]; exact (phase_mul_rescale_apply x i).symm

theorem orthogonal_iff_proportional_thetaConstant (τ τ' : CoordinateFamily g) : NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M τ') ↔
    ∃ κ : ℂ, κ ≠ 0 ∧ thetaConstant M τ' = κ • thetaConstant M τ := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← rescale_theta_eq_constant, ← rescale_theta_eq_constant, ← map_smul, rescale_injective.eq_iff]

end Level

theorem eval_homogeneous_component_eq_zero {ι : Type} (P : MvPolynomial ι ℂ) (v : ι → ℂ) (h : ∀ s : ℂ, eval (s • v) P = 0) (k : ℕ) :
    eval v (homogeneousComponent k P) = 0 := by
  by_cases hk : P.totalDegree < k
  · rw [homogeneousComponent_eq_zero _ _ hk, map_zero]
  have hq : (∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval v (homogeneousComponent j P))) = 0 := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_zero, ← h s, Polynomial.eval_finset_sum]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, ConeMap.eval_smul_of_isHomogeneous32 (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (fun q => Polynomial.coeff q k) hq
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hk] using this

end Siegel2.Relations2
