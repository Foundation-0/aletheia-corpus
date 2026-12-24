/- Reading edition
Expresses logarithmic derivatives as linear forms and combines their coordinate
decomposition with local norm bounds to establish the matching condition for rational
tangent directions.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.MatchedTangentDirections
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem exists_residue_ratio_eq_sum_mul {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.residueRatio c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => evalCoeffPoly c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    evalCoeffPoly c t ϑ (Polynomial.derivative f) * evalCoeffPoly c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [ScaledEmbedding.residueRatio, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem exists_log_deriv_direction_eq_sum_mul2 {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.logDeriv4 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := exists_residue_ratio_eq_sum_mul 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := exists_residue_ratio_eq_sum_mul 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / evalCoeffPoly c t ϑ (𝒮.A l) - D' k / evalCoeffPoly c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [ScaledEmbedding.logDeriv4, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_elim_mul_eq_add {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem place_norm_pos_of_ne_zero3 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < placeNorm w q := by
  rcases w with _ | p
  · simpa [placeNorm] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [placeNorm, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem place_norm_zero (w : Option Nat.Primes) : placeNorm w 0 = 0 := by
  rcases w with _ | p <;> simp [placeNorm]

theorem matched_generated_of_local_bounds (𝓛 : RationalPolynomialData σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (hAdmissibleMatrix : 𝓛.FieldInequalityAt x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (hRecon : 𝒮.coord2 c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (hAdmissible51 : 𝒮.TangentDirectionsSpan c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.isScaledTangentDirection ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.logDerivMinor c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', placeNorm w (𝒮.logDerivMinor c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          placeNorm w (𝒮.logDerivMinor c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          placeNorm w (m₀ * 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.MatchedGenerated x A (fun b l => x l * 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => exists_log_deriv_direction_eq_sum_mul2 𝒮 c t ϑ l
  have hx := hAdmissibleMatrix.ne_zero
  have hAFactor : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_elim_mul_eq_add] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_elim_mul_eq_add, hAFactor, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMinorEq : ∀ I, 𝒮.logDerivMinor c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [ScaledEmbedding.logDerivMinor]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.logDerivMinor c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have hIdentityMinor : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, hAdmissibleMatrix.A_inl]
    rw [hMinorEq, hIdentityMinor, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun hInput => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hRecon] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [ArithmeticCore.V.evaluationHom2, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hySpec⟩ := hAdmissible51 fun i => hInput i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hySpec i
    rw [hL, sum_elim_mul_eq_add, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_elim_mul_eq_add, hAFactor, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, hIMax⟩ := Finset.exists_max_image Finset.univ (fun I => placeNorm w (𝒮.logDerivMinor c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.logDerivMinor c t ϑ I ≠ 0 := by
      intro hZeroTerm
      have h := hIMax _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [hZeroTerm, place_norm_zero] at h
      exact absurd h (not_le.2 (place_norm_pos_of_ne_zero3 w hI₀))
    refine ⟨I, fun hZero => hI (by rw [hMinorEq, hZero, mul_zero]), fun b y hZeroTerm l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => hIMax I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := hZeroTerm j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.MatchedTangentDirections
