import ZilberPink.MumfordTateComplexity.Descent.ConjugatePoints

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem app_mul (a b : MatrixTensorSquare₂ g R) (Y : Mat g R) : app (a * b) Y = app a (app b Y) := by
  ext i j
  simp only [app, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem app_kron (P Q Y : Mat g R) : app (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [app, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem app_single (v : MatrixTensorSquare₂ g R) (p q : SymplecticIndex g × SymplecticIndex g) : app v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [app, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem tensor_eq_transpose_of_trace_eq {a b : MatrixTensorSquare₂ g R} (h : ∀ Y Z : Mat g R, (Yᵀ * app a Z).trace = (Zᵀ * app b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    app_single, app_single] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem intMatrixToReal_mul (A B : Matrix κ κ ℤ) : intMatrixToReal (A * B) = intMatrixToReal A * intMatrixToReal B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem idem {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem exists_entry_bound_of_trace_sq_le (s1 : S1) (s5 : S5) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), ComparableToWeights c Q χ → 0 < ν → (intMatrixToReal A)ᵀ * Q = ε • (Q * intMatrixToReal A) →
    ε * (intMatrixToReal A * intMatrixToReal A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := s5 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem pair (s1 : S1) (s3 : S3) (s5 : S5) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), ComparableToWeights c Q χ → ComparableToWeights c Q' χ' → 0 < ν → Q * intMatrixToReal B' = (Q' * intMatrixToReal B)ᵀ →
    2 * (intMatrixToReal B' * intMatrixToReal B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := exists_entry_bound_of_trace_sq_le (κ := κ ⊕ κ) s1 s5 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : intMatrixToReal (fromBlocks 0 B' B 0) = fromBlocks 0 (intMatrixToReal B') (intMatrixToReal B) 0 := by
    simp [intMatrixToReal, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((s3 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (intMatrixToReal B), two_mul] using h2

end

theorem wt (s1 : S1) (s3 : S3) (s4 : S4) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : Pt g,
    Reduced c τ → ∃ χ, ComparableToWeights c' (qf τ ⊗ₖ (qf τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := s4 g c hc
  obtain ⟨b, hb, H'⟩ := s1 (SymplecticIndex g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((s3 _ _ _ _ _ this ((s3 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((s3 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem inv_mulR (γ : Sp g) : intMatrixToReal γ⁻¹.1 * intMatrixToReal γ.1 = 1 := by
  rw [← intMatrixToReal_mul, inv_mul]
  exact Matrix.map_one _ (by simp) (by simp)

theorem cx_act_eq_conj (h2 : L2) (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    cx (act γ.1 τ) = intMatrixToReal γ.1 * cx τ * intMatrixToReal γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, toR_toQ_eq_intMatrixToReal, inv_eq_left_inv (inv_mulR γ)]

theorem isSymplecticLie_conj₂ (γ : Sp g) {W : Mat g ℝ} (h : IsSymplecticLie W) : IsSymplecticLie (intMatrixToReal γ.1 * W * intMatrixToReal γ⁻¹.1) := by
  have k : ∀ γ : Sp g, (intMatrixToReal γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * intMatrixToReal γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg intMatrixToReal this
    rwa [intMatrixToReal_mul, intMatrixToReal_mul, ← toR_toQ_eq_intMatrixToReal (J _ _), toQ_J, toR_J] at this
  have k1 := k γ⁻¹
  rw [inv_inv] at k1
  rw [IsSymplecticLie] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (intMatrixToReal γ⁻¹.1)ᵀ * (h * intMatrixToReal γ⁻¹.1 + Wᵀ * k γ) -
    k1 * (W * intMatrixToReal γ⁻¹.1)

theorem adj (h1 : L1) {τ : Pt g} (h : τ ∈ siegel g) {W : Mat g ℝ} (hW : IsSymplecticLie W) (Y : Mat g ℝ) :
    (Yᵀ * (qf τ * W * (qf τ)⁻¹ᵀ)).trace = (cx τ * W * cx τ * Y).trace := by
  obtain ⟨j1, j2, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : Mat g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : Mat g ℝ, IsSymplecticLie A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(cx τ * J (Fin g) ℝ)) (by
    rw [qf]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * j1 * J (Fin g) ℝ - w), qf]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ j2, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem t3a (h1 : L1) (h2 : L2) (_h3 : L3) (h5 : L5) (s1 : S1) (s3 : S3) (s4 : S4) (s5 : S5)
    (_s8 : S8) : T3a := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 s3 s4 hc
  obtain ⟨C, H⟩ := pair (κ := SymplecticIndex g × SymplecticIndex g) s1 s3 s5 hc'
  refine ⟨C * (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, w1⟩ := w τ r
  obtain ⟨χ', w2⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q1, q2, q3, -⟩ : (∀ Y, app (intMatrixToReal v) Y ∈ rs 𝔷) ∧ (∀ Y ∈ rs 𝔷, app (intMatrixToReal v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (app (intMatrixToReal v) Y * Z).trace = (Y * app (intMatrixToReal v) Z).trace) ∧ _ := q D v p
  have D0 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have kr : ∀ P Q : Mat g ℤ, intMatrixToReal (P ⊗ₖ Qᵀ) = intMatrixToReal P ⊗ₖ (intMatrixToReal Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have i1 := inv_mulR γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (SymplecticIndex g × SymplecticIndex g) + 1) * D ^ 2) w1 w2 (by positivity) (tensor_eq_transpose_of_trace_eq fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← app_single (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), app_mul, app_kron, transpose_transpose, ← mul_assoc C] at this
  · simp only [intMatrixToReal_mul, kr, app_mul, app_kron, transpose_transpose]
    rw [adj h1 r.1 (isSp_of_mem_realSpan₂ hz.2.1 (q1 _)), adj h1 r'.1 (isSymplecticLie_conj₂ γ (isSp_of_mem_realSpan₂ hz.2.1 (q1 _))), cx_act_eq_conj h2 γ hw.1]
    have k : ∀ W ∈ rs 𝔷, (cx τ' - cx τ) * W = W * (cx τ' - cx τ) := fun W hW => commute_of_mem_rs (fun B hB =>
      (commute_of_mem_rs (fun A hA => by rw [← toR_mul, ← toR_mul, hc A hA B hB]) hw.2).symm) hW
    have k1 : ∀ W ∈ rs 𝔷, cx τ' * W * cx τ' = cx τ * W * cx τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - cx τ' * k W hW +
        k W hW * cx τ' - k _ (commutator_mem_realSpan hz hW)
    have k2 : ∀ Y Z, D * (cx τ * app (intMatrixToReal v) Y * cx τ * Z).trace =
        (cx τ * app (intMatrixToReal v) Y * (cx τ * app (intMatrixToReal v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← q3, q2 _ (q0 _ (q1 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ D0.ne' ?_
    rw [k2, trace_mul_comm, ← k2, ← k1 _ (q1 Y), ← mul_assoc _ _ (intMatrixToReal γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * intMatrixToReal γ⁻¹.1 * intMatrixToReal γ.1 = x from fun x => by
      rw [mul_assoc, i1, mul_one]]
  · have e : intMatrixToReal v * intMatrixToReal v = (D : ℝ) • intMatrixToReal v := Matrix.ext fun p q => by
      rw [← app_single (intMatrixToReal v * intMatrixToReal v), app_mul, q2 _ (q1 _), Matrix.smul_apply, app_single, Matrix.smul_apply]
    have := idem (P := (D : ℝ)⁻¹ • intMatrixToReal v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ D0.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D0] at this
    rw [intMatrixToReal_mul, intMatrixToReal_mul, kr, kr, mul_assoc (intMatrixToReal v), ← mul_assoc _ _ (intMatrixToReal v), ← mul_kronecker_mul,
      ← transpose_mul, i1, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this D0.le]

end SiegelZilberPink.MumfordTateComplexityBound.T
