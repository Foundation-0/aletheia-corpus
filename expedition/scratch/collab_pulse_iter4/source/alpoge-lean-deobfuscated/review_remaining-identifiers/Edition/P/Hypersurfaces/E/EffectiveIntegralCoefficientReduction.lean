/- Reading edition
Combines lattice reduction, substitution estimates, and coefficient size bounds to obtain
a computable power bound for integral forms satisfying the Jacobian ideal condition.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
import P.Hypersurfaces.J.JacobianCertificatesAndLatticeReduction
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace SmoothHypersurfaces2.Vojta
open JacobianAndLatticeBounds

def hPowPos5.ex (c c₂ c₃ σ : ℕ) : ℕ := 2 ^ (c₃ + (c₂ * (1 + 1) + c + 1) + 1 + ((6 * σ + 13) ^ σ + (σ + 0 + 1 + (c₂ * (1 + 1) + c + 1) + 1) + 1 + σ) + 1)

theorem hPowPos5.computable_ex_of_computable (hComputable20 : ArithmeticComputability2) {c c₂ c₃ : ℕ → ℕ} (h : Computable c) (h₂ : Computable c₂) (h₃ : Computable c₃) : Computable fun σ => hPowPos5.ex (c σ) (c₂ σ) (c₃ σ) σ := by
  have ad := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((hComputable20 f g).2 p q).1
  have mu := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((hComputable20 f g).2 p q).2.1
  have hComputable := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((hComputable20 f g).2 p q).2.2.1
  have k : ∀ m : ℕ, Computable fun _ : ℕ => m := fun m => Computable.const m
  have i : Computable fun σ : ℕ => σ := Computable.id
  have a := ad (ad (mu h₂ (k (1 + 1))) h) (k 1)
  exact hComputable (k 2) (ad (ad (ad (ad h₃ a) (k 1)) (ad (ad (ad (hComputable (ad (mu (k 6) i) (k 13)) i) (ad (ad (ad (ad i (k 0)) (k 1)) a) (k 1))) (k 1)) i)) (k 1))

theorem hPowPos5.scaled_product_pow_upper_bound (hScaleEst : HeightScaleEstimates) {c c₂ c₃ n d σ : ℕ} {N E : ℝ} (hNPos4 : 1 ≤ N) (hENonneg7 : 0 ≤ E) (hE : E ≤ rowSchedule c₂ 1 (rowSchedule c 1 N)) (hn : n ≤ σ) (hd : d ≤ σ) :
    c₃ * rowSchedule c₂ 1 (rowSchedule c 1 N) * ((6 * n + 13) ^ n * (d * N * E)) ^ d ≤ (2 * N) ^ hPowPos5.ex c c₂ c₃ σ := by
  have hNNonneg : 0 ≤ N := zero_le_one.trans hNPos4
  have p : ∀ x, N ≤ rowSchedule x 1 N := fun x => (hScaleEst x 0 1 1 0 N N le_rfl hNPos4).1
  have mul : ∀ {u v : ℝ} {x y : ℕ}, 0 ≤ v → u ≤ rowSchedule x 1 N → v ≤ rowSchedule y 1 N → u * v ≤ rowSchedule (x + y + 1) 1 N := fun {_ _ x y} v0 hu hWitness =>
    (mul_le_mul hu hWitness v0 (hNNonneg.trans (p x))).trans (hScaleEst x y 1 1 0 N N le_rfl hNPos4).2.2.2.1
  have nat : ∀ {k K : ℕ}, k ≤ K → (k : ℝ) ≤ rowSchedule K 1 N := fun {_ K} h => (Nat.cast_le.2 h).trans (hScaleEst 0 0 1 1 K N N le_rfl hNPos4).2.1
  have a := ((hScaleEst c₂ c 1 1 1 N N le_rfl hNPos4).2.2.2.2.2.2.1 le_rfl).1
  have hPowLe : ((6 * n + 13) ^ n : ℝ) ≤ rowSchedule ((6 * σ + 13) ^ σ) 1 N := by
    have := nat ((Nat.pow_le_pow_left (by omega : 6 * n + 13 ≤ 6 * σ + 13) n).trans (Nat.pow_le_pow_right (by omega) hn))
    push_cast at this
    exact this
  have b := mul (by positivity) hPowLe (mul hENonneg7 (mul hNNonneg (nat hd) (p 0)) (hE.trans a))
  have b' := ((pow_le_pow_left₀ (by positivity) b d).trans (hScaleEst _ 0 1 1 d N N le_rfl hNPos4).2.2.2.2.1).trans
    ((hScaleEst _ _ 1 1 0 N N le_rfl hNPos4).2.2.1 (Nat.add_le_add_left hd _) le_rfl le_rfl)
  exact mul (by positivity) (mul (hENonneg7.trans hE) (nat (le_refl c₃)) a) b'

theorem second_effective_condition_of_bounds : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → ValuationIntegralityCriteria → ScaledFormChainBound → ValuationChangeOfVariablesBounds → ComplexSubstitutionBounds2 → LatticeBasisCoordinateBound2 → FormSizeBoundOverBase → IntegerFormCoefficientBound := by
  rintro hComputable20 hScaleEst symplecticForm hValCriteria ⟨f₂, k₂, tm⟩ binaryEncode ⟨f₃, k₃, hAbsSum⟩ hLatticeBound ⟨f, k₁, ms⟩
  refine ⟨_, hPowPos5.computable_ex_of_computable hComputable20 k₁ k₂ k₃, fun n d hd F D hF hDNeZero hD => ?_⟩
  have hc : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 → ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → GoodReductionAwayFrom N F →
      ∃ g : GL (Fin n) K, ∀ α, IntegralSize (rowSchedule (f (n + d)) 1 (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α) := fun K _ _ e N F p q r => by
    have := ms (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) hd K N F p q r
    rwa [e] at this
  have h₂ : ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) (H : ℝ), finrank ℚ L = 1 → 1 ≤ H → F.IsHomogeneous d → IsSmoothForm2 F → (∀ α, Size2 H (F.coeff α)) →
      ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ rowSchedule (f₂ (n + d)) 1 H ∧ ShiftChainCondition d D (rowSchedule (f₂ (n + d)) 1 H) (C ((b : L) ^ d) * F) := fun L _ _ F H e p q r t => by
    obtain ⟨b, D, hbPos, hDNeZero, l, u⟩ := tm (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) (by omega) L F H p q r t
    have u' := u L
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at u'
    rw [e] at l u'
    exact ⟨b, D, hbPos, hDNeZero, l, u'⟩
  have h₃ := hAbsSum (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _)
  have h₄ := hLatticeBound n
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, ofThreeMoreIterates, substSmul, doubleAckScale, dominatesAckSix, -⟩ := symplecticForm n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 hDNeZero) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    eq_zero_of_jacobian_certificate hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have hNPos4 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hDNeZero
  have H1 : 1 ≤ rowSchedule (f (n + d)) 1 |(D : ℝ)| := hNPos4.trans (hScaleEst _ 0 1 1 0 _ 0 le_rfl hNPos4).1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, hbPos, hENonneg7, hE, t1, t2, hHeightBound⟩ := h₂ ℚ _ _ (finrank_self ℚ) H1 (ofThreeMoreIterates g.val d hQ) (doubleAckScale g (eq_zero_of_jacobian_certificate hD (Int.cast_ne_zero.2 hDNeZero).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, (hg α).2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 hbPos.ne') • g, rfl⟩
  rw [← substSmul _ _ d hQ, ← hγ] at t1 t2 hHeightBound
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using hValCriteria.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) hDNeZero) (by omega)
  have hValBound (O : ValuationSubring ℚ) := (binaryEncode n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (binaryEncode n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (binaryEncode n d ℚ O _ (ofThreeMoreIterates γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, hQ2, hQSpec⟩ := exists_lattice_map_of_integral_denominators t0 fun i j => ⟨(io _).1 fun O => (hValBound O i j).1, (io _).1 fun O => (hValBound O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) hQ2
  obtain ⟨u, hu⟩ := hQSpec _ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have hOneLePow : (1 : ℝ) ≤ (6 * n + 13) ^ n := one_le_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have k := (h₃ _ _ ((ofThreeMoreIterates γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 hENonneg7).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (hHeightBound _).1
    (one_le_mul_of_one_le_of_one_le hOneLePow T1) hu α
  rw [← ((symplecticForm n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((symplecticForm n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at k
  have := k.trans (hPowPos5.scaled_product_pow_upper_bound hScaleEst hNPos4 (Nat.cast_nonneg E) hE (Nat.le_add_right n d) (Nat.le_add_left d n))
  exact_mod_cast this
end SmoothHypersurfaces2.Vojta
