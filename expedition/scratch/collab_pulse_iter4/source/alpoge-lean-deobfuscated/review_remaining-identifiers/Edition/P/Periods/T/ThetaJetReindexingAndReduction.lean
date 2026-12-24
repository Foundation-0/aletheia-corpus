/- Reading edition
Constructs torsion index permutations with root-of-unity phases and combines compatible
theta jet changes with fractional lattice minimization to reduce evaluation points.
-/

import P.Periods.T.ThetaJetBoundsAndDerivativeRigidityPart2
import P.Periods.R.ReducedSiegelThetaBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

private theorem exists_jet_reindexing_and_phases (hM : M ≠ 0) (f : RealCoordinatePair (Fin g) → RealCoordinatePair (Fin g))
    (h₁ : ∀ b : BoundedCoordinatePair (Fin g) M, TorsionCongruent M (f (boundedToRealPair b)) 0)
    (h₂ : ∀ b : BoundedCoordinatePair (Fin g) M, ∃ b' : BoundedCoordinatePair (Fin g) M,
      TorsionCongruent 1 (f (boundedToRealPair b')) (boundedToRealPair b)) :
    ∃ (σ : BoundedCoordinatePair (Fin g) M → BoundedCoordinatePair (Fin g) M) (η : BoundedCoordinatePair (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, TorsionCongruent 1 (f (boundedToRealPair b)) (boundedToRealPair (σ b))) ∧ ∀ e Ω z b,
        characteristicPhase4 b • weightedThetaJetSeries e Ω z (f (boundedToRealPair b)) = η b • characteristicPhase4
          (σ b) • weightedThetaJetSeries e Ω z (boundedToRealPair (σ b)) := by
  have h₃ (b : BoundedCoordinatePair (Fin g) M) :
    ∃ (b' : BoundedCoordinatePair (Fin g) M) (l : _),
    f (boundedToRealPair b) = boundedToRealPair b' + integerToRealPair l := by
    obtain ⟨b', l, e⟩ := (h₁ b).exists_torsion_translate_mod_lattice hM
    exact ⟨b', l, by simpa [scaledLatticePoint, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : TorsionCongruent 1 (f (boundedToRealPair b)) (boundedToRealPair (σ b)) :=
    ⟨l b, by simp [hσ, scaledLatticePoint]⟩
  refine ⟨σ, fun b =>
    characteristicPhase4 b * expPiI (((l b).1 ⬝ᵥ (l b).2 : ℤ) + symplecticPairing3 (boundedToRealPair (σ b))
      (integerToRealPair (l b))) / characteristicPhase4 (σ b),
    fun b => (h₂ b).imp fun b' e => eq_of_characteristics_reduce_mod_one ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, characteristicPhase_pow_eq_one, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, lattice_phase_pow_two_mul_level hM]
    simp
  · rw [hσ, weighted_theta_sum_add_lattice2, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show characteristicPhase4 (σ b) ≠ 0 from exp_pi_i_ne_zero _)]

theorem SymplecticAutomorphism.exists_thetaJetTransformation (T : SymplecticAutomorphism (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : ThetaJetTransformation g M, ∀ Ω W κ a, IsPeriodMatrix Ω → IsPeriodMatrix W → T.ThetaTransforms Ω W κ →
      s.AffineCompatible (Ω, periodMap Ω a) (W, periodMap W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_shifted_phase_change
  obtain ⟨σ, η, hσ, hη, hc, hPhaseSpec⟩ := exists_jet_reindexing_and_phases hM γ.map (fun b => ((γ.reducesIff M _ _).2
    (torsion_reduces_to_zero_of_dvd hM dvd_rfl b)).trans (γ.map_zero.of_two_of_even h₂ hM))
    fun b => γ.exists_torsion_preimage_mod_lattice2 hM h₂ (torsion_reduces_to_zero_of_dvd hM dvd_rfl b)
  have k (b : BoundedCoordinatePair (Fin g) M) : (γ.phase (boundedToRealPair b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, torsion_point_eq_inv_smul_lattice, ← scaledLatticePoint, γ.phasePow M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (boundedToRealPair b) * η b) fun b =>
    γ.phase (boundedToRealPair b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a hPeriod12 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.reducesIff 4 _ _).1 (hq.trans (γ.map_zero.of_two_of_even (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ((γ.reducesIff 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := exists_thetaJetSeries_translate hPeriod12 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.exists_thetaJetSeries_transform hPeriod12 hW
  obtain ⟨d₃, B₃, hBSpec, t₃, e₃⟩ := exists_thetaJetSeries_translate hW (periodMap W (T.map a)) (-T.map a)
  have z₃ : periodMap W (T.map a) + periodMap W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), period_map_smul]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) hBSpec, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (boundedToRealPair b) * η b) • thetaJetEntry M _ (.inl (σ b))) ᵥ* _
    rw [thetaJetEntry_inl hPeriod12, thetaJetEntry_inl hW, mul_smul, ← hPhaseSpec, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (boundedToRealPair b) * η b) • thetaJetEntry M _ (.inr (σ b)))
      ᵥ* _
    rw [thetaJetEntry_inr hPeriod12, thetaJetEntry_inr hW, mul_smul (γ.phase _), ← hPhaseSpec, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : expPiI (symplecticPairing3 (boundedToRealPair b) a) * expPiI
      (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map a + T.map (boundedToRealPair b))) *
        expPiI (symplecticPairing3 (T.map a + (T.map (boundedToRealPair b) + scaledLatticePoint 2 T.unitCharacteristic))
          (-T.map a)) =
        expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map (boundedToRealPair b))) := by
      rw [← exp_pi_i_add, ← exp_pi_i_add, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (boundedToRealPair b)]
      congr 2
      simp only [symplecticPairing3, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination characteristicPhase4 b * d₁ * κ * d₃ * e

theorem exists_thetaJetTransformation_translate (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : ThetaJetTransformation g M,
    ∀ Ω z, IsPeriodMatrix Ω → s.AffineCompatible (Ω, z + periodMap Ω (scaledLatticePoint M l)) (Ω, z) := by
  have h₀ : TorsionCongruent M (scaledLatticePoint M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, hPhaseSpec⟩ :=
    exists_jet_reindexing_and_phases hM (scaledLatticePoint M l + ·) (fun b => (add_torsion_point_reduces_to2 _ b).trans h₀)
    fun b => (((torsion_reduces_to_zero_of_dvd hM dvd_rfl b).trans
      h₀.symm).exists_torsion_translate_mod_lattice hM).imp fun _ => TorsionCongruent.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    expPiI (symplecticPairing3 (boundedToRealPair b) (scaledLatticePoint M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z hPeriod12 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, torsion_point_eq_inv_smul_lattice, scaledLatticePoint,
      symplectic_smul_left, symplectic_smul_right, symplectic_lattice_pair]
    generalize (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 = k
    rw [expPiI, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := exists_thetaJetSeries_translate hPeriod12 z (scaledLatticePoint M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • thetaJetEntry M _ (.inl b)) ᵥ* _
    rw [thetaJetEntry_inl hPeriod12, thetaJetEntry_inl hPeriod12, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((expPiI (symplecticPairing3 (boundedToRealPair b) (scaledLatticePoint M l)) * η b) • thetaJetEntry
      M _ (.inr (σ b))) ᵥ* _
    rw [thetaJetEntry_inr hPeriod12, thetaJetEntry_inr hPeriod12, mul_smul, ← hPhaseSpec, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

theorem ThetaJetTransformation.exists_identity_change :
    ∃ s : ThetaJetTransformation g M, s.IsBijectiveOnPeriods ∧ s.transformedJetRow = thetaJetEntry M := by
  let s : ThetaJetTransformation g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.transformedJetRow = thetaJetEntry M := by
    funext P r
    simp [ThetaJetTransformation.transformedJetRow, s]
  have k (P) : s.AffineCompatible P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, HasBlockDeterminantShape.one2, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem ThetaJetTransformation.exists_composite_change (r s : ThetaJetTransformation g M) :
    ∃ u : ThetaJetTransformation g M, ∀ P Q R, r.AffineCompatible P Q → s.AffineCompatible Q R → u.AffineCompatible P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.leftSurj2.comp r.leftSurj2, s.rightSurj2.comp r.rightSurj2,
    fun x => by rw [mul_pow, r.phasePow, s.phasePow,
      one_mul], fun χ h => s.map_covers _ (r.map_covers χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', hcPrimePos, hdPrimePos, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero hcPrimePos c0, mul_ne_zero hdPrimePos d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, ThetaJetTransformation.transformedJetRow, h', ThetaJetTransformation.transformedJetRow, ThetaJetTransformation.transformedJetRow, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem ThetaJetTransformation.IsBijectiveOnPeriods.exists_composite_change {r s : ThetaJetTransformation g M} (hr : r.IsBijectiveOnPeriods)
    (hs : s.IsBijectiveOnPeriods) :
    ∃ u : ThetaJetTransformation g M, u.IsBijectiveOnPeriods ∧ ∀ P Q R, r.AffineCompatible P Q → s.AffineCompatible Q R →
      u.AffineCompatible P R := by
  obtain ⟨u, hu⟩ := r.exists_composite_change s
  refine ⟨u, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, hDataZ, e'⟩ := hs.1 Y hY
    exact ⟨Z, hDataZ, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z hDataZ
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_fractional_grid_minimizer {K : ℕ} (h : RationalPairAbove K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, shiftedImaginaryQuadraticForm P (fun i => n i / M) ≤ shiftedImaginaryQuadraticForm P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | shiftedImaginaryQuadraticForm P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * shiftedImaginaryQuadraticForm P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [shiftedImaginaryQuadraticForm, mul_add] at h2
    have hXiAbs : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at hXiAbs
      exact hXiAbs.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : shiftedImaginaryQuadraticForm P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [shiftedImaginaryQuadraticForm, imaginaryQuadForm]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => shiftedImaginaryQuadraticForm P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : shiftedImaginaryQuadraticForm P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem quadratic_weight_translate2 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : RealCoordinatePair (Fin g))
    (x : Fin g → ℝ) :
    shiftedImaginaryQuadraticForm (Ω, z + periodMap Ω a) x = shiftedImaginaryQuadraticForm (Ω, z) (x + a.1) - shiftedImaginaryQuadraticForm (Ω,
      z) a.1 := by
  have e (i) : (periodMap Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← im_mul_vec_complexify]; simp [periodMap, complexifyVector]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem IsSiegelReduced3.exists_reduced_thetaPoint (h : IsSiegelReduced3 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, IsReducedThetaPoint M (Ω, w) ∧ z = w + periodMap Ω (scaledLatticePoint M l) := by
  obtain ⟨n, hn⟩ := exists_fractional_grid_minimizer (P := (Ω, z)) h.four_point_height_bound hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ complexifyVector x) i).re
  refine ⟨(-n, fun i => M * m i), z + periodMap Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + periodMap Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ complexifyVector x) i).re - m
      i := by
      simp [periodMap, complexifyVector]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [quadratic_weight_translate2 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : scaledLatticePoint M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [scaledLatticePoint, integerToRealPair, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.isPeriodMatrix.exists_period_map_equiv
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem exists_thetaJetTransformation (hM : M ≠ 0) (h₂ : Even M) (h : IsPeriodMatrix Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen ForwardStep Ω W) (z : Fin g → ℂ) :
    ∃ (s : ThetaJetTransformation g M) (w : Fin g → ℂ), s.IsBijectiveOnPeriods ∧ s.AffineCompatible (Ω, z) (W, w) := by
  have hKernel {Z : Matrix (Fin g) (Fin g) ℂ} (k : IsPeriodMatrix Z) (w) :
    ∃ a, periodMap Z a = w := by
    obtain ⟨E, hE⟩ := k.exists_period_map_equiv
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := ThetaJetTransformation.exists_identity_change (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, HasBlockDeterminantShape.one2, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_surjective_theta_transform
    obtain ⟨s, hs⟩ := T.exists_thetaJetTransformation hM h₂
    have k (Z) (hDataZ : IsPeriodMatrix Z) (a) :
      s.AffineCompatible (Z, periodMap Z a) (f Z, periodMap (f Z) (T.map a)) :=
      (hf Z hDataZ).2.2.elim fun κ => hs _ _ κ a hDataZ (hf Z hDataZ).1
    have mod : s.IsBijectiveOnPeriods := by
      constructor
      · rintro ⟨Z, v⟩ hDataZ
        obtain ⟨a, rfl⟩ := hKernel (Z := Z) hDataZ v
        exact ⟨_, (hf Z hDataZ).1, k Z hDataZ a⟩
      · rintro ⟨Z, v⟩ hDataZ
        obtain ⟨a, rfl⟩ := hKernel (Z := Z) hDataZ v
        obtain ⟨Y, hY, rfl⟩ := (hf Z hDataZ).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.exists_composite_change mod
    obtain ⟨a, rfl⟩ := hKernel (siegel_of_forward_steps c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (siegel_of_forward_steps c h) a)⟩

theorem exists_reduced_thetaPoint (hM : M ≠ 0) (h₂ : Even M) (h : IsPeriodMatrix P.1) :
    ∃ (s : ThetaJetTransformation g M) (Q : ThetaEvaluationPoint g), s.IsBijectiveOnPeriods ∧ IsReducedThetaPoint M Q ∧
      s.AffineCompatible P Q := by
  obtain ⟨W, hW, c⟩ := exists_forwardStep_reduced h
  obtain ⟨r, v, r₁, r₂⟩ := exists_thetaJetTransformation hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.exists_reduced_thetaPoint hM v
  obtain ⟨s, hs⟩ := exists_thetaJetTransformation_translate (g := g) hM l
  have mod : s.IsBijectiveOnPeriods := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - periodMap X.1 (scaledLatticePoint M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + periodMap X.1 (scaledLatticePoint M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - periodMap X.1 (scaledLatticePoint M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.exists_composite_change mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.isPeriodMatrix)⟩

end Reduction24

end
