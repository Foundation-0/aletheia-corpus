module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ThetaJet

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def jetFrameMatrix (I : Option (Fin g) → Characteristic g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ThetaJetVariable g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def canonicalJetPolynomial (I : Option (Fin g) → Characteristic g M)
    (b : Characteristic g M) (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    MvPolynomial (ThetaJetVariable g M) ℂ :=
  rename Sum.inl B * (jetFrameMatrix I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma canonicalJetPolynomial_map (φ : ℂ →+* ℂ) (I : Option (Fin g) → Characteristic g M)
    (b : Characteristic g M) (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    (canonicalJetPolynomial I b A B).map φ = canonicalJetPolynomial I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (jetFrameMatrix (M := M) I) = jetFrameMatrix I := by
    ext s t
    cases t <;> simp [jetFrameMatrix]
  simp only [canonicalJetPolynomial, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma eval_det_jetFrameMatrix (x : ThetaJetVariable g M → ℂ)
    (I : Option (Fin g) → Characteristic g M) :
    eval x (jetFrameMatrix I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [jetFrameMatrix]

private lemma eval_canonicalJetPolynomial (x : ThetaJetVariable g M → ℂ)
    (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M)
    (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    eval x (canonicalJetPolynomial I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [canonicalJetPolynomial, eval_rename, eval_det_jetFrameMatrix]

private lemma zJacobian_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Characteristic g M) :
    zJacobian M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (thetaFunction M τ z (I s)) fun j => thetaFunctionDeriv M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (thetaFunction M τ z (I s)) fun j => thetaFunctionDeriv M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hv : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have hJ : zJacobian M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [zJacobian]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, thetaFunctionDeriv]
      field_simp
  rw [hJ, Matrix.det_mul_row, hv]

private lemma twisted_zJacobian_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (I : Option (Fin g) → Characteristic g M) :
    (∏ s, ε (I s)) * zJacobian M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * thetaFunction M τ z (σ (I s))) fun j =>
          ε (I s) * thetaFunctionDeriv M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (thetaFunction M τ z (σ (I s))) fun j => thetaFunctionDeriv M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * thetaFunction M τ z (σ (I s))) fun j =>
        ε (I s) * thetaFunctionDeriv M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [zJacobian_eq, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma canonicalJetPolynomial_eval_eq_zero {I : Option (Fin g) → Characteristic g M}
    {b : Characteristic g M} {A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    (h : IsCanonicalIdentity M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : Siegel τ)
    (z : Fin g → ℂ) : eval (thetaJetValue M τ z) (canonicalJetPolynomial I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hτz := h τ hτ z
  rw [zJacobian_eq] at hτz
  rw [eval_canonicalJetPolynomial]
  apply mul_left_cancel₀ h2
  simp only [thetaJetValue, Function.comp_def, Sum.elim_inl, Sum.elim_inr, biconeValue,
    thetaConstant] at hτz ⊢
  linear_combination hτz

theorem canonicalIdentityTwistOf_holds : CanonicalIdentityTwistOf := by
  intro g M hM hjet φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have hv := hjet φ k hk hφ σ hσ (canonicalJetPolynomial I b A B)
    (canonicalJetPolynomial_eval_eq_zero hAB) τ' hτ' z
  rw [canonicalJetPolynomial_map, eval_canonicalJetPolynomial] at hv
  rw [twisted_zJacobian_eq]
  simp only [twistedThetaJetValue, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    twistedBiconeValue] at hv ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * hv
private lemma jetFourierCoeff_eq_zero {g M : ℕ} (hM : 0 < M) (hexp : JetFourierExpansion g M)
    (hlat : JetFourierLattice g M) (huniq : FourierUniquenessSiegel g)
    (Q : MvPolynomial (ThetaJetVariable g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z, eval (thetaJetValue M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : jetFourierCoeff Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun Av => jetFourierCoeff Q Av.1 Av.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro Av hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (hlat hM m Av.1 Av.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := hexp hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem thetaJetTwistOf_holds : ThetaJetTwistOf := by
  intro g M hM hexp hlat huniq htw φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := htw φ k hk hφ σ hσ Q τ' z hτ'
  simp only [jetFourierCoeff_eq_zero hM hexp hlat huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end AbcNumberFields.ThetaHeights
