import Ising.Shared.Anisotropic.Domain.SlopeDefinitions

/-!
# The spectrum of a perturbed rank-one projection: resolvent bound and characteristic polynomial

Combined manuscript, proof of Lemma `aniso:rationality`: "on a sufficiently small closed
polydisc, its spectrum therefore lies in `|ξ - 1| < 1/8` or `|ξ| < 1/8`, with a unique eigenvalue
in the first disc, and its resolvent is uniformly bounded on the circles `|ξ - 1| = 1/4` and
`|ξ| = 1/4`".

Two independent statements about a square complex matrix `T`:

* `combRZ_resolvent_bound`: if `‖T - |e⟩⟨e|‖ ≤ 1/64` in the `ℓ∞` operator norm, then for every
  `ξ` outside the two open discs `ξ - T` is invertible and `‖(ξ - T)⁻¹‖ ≤ 16` (Neumann series
  around the diagonal matrix `ξ - |e⟩⟨e|`, whose inverse has norm at most `8`; the sharp constant
  is `8 / (1 - 8/64) = 64/7`).
* `combRZ_charpoly_of_split`: if `T v = λ v`, `wᵀ T = λ wᵀ`, `wᵀ v = 1` and
  `‖T - λ v wᵀ‖ ≤ 1/8`, with `|λ - 1| ≤ 1/32`, then `λ` is a simple root of the characteristic
  polynomial of `T` and every other root has modulus at most `1/8`
  (`X · χ_T = (X - λ) · χ_Q` for `Q = T - λ v wᵀ`).
-/

set_option autoImplicit false

open scoped Matrix.Norms.Operator

namespace Ising3D

/-- **Resolvent bound.** If `‖T - |e⟩⟨e|‖ ≤ 1/64` (`ℓ∞` operator norm), then for every `ξ` with
`|ξ - 1| ≥ 1/8` and `|ξ| ≥ 1/8` the matrix `ξ - T` is invertible and `‖(ξ - T)⁻¹‖ ≤ 16`. In
particular the resolvent is uniformly bounded on the circles `|ξ - 1| = 1/4` and
`|ξ| = 1/4`. -/
theorem combRZ_resolvent_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι)
    (T : Matrix ι ι ℂ) (hT : combRZ_opNorm (T - Matrix.single e e 1) ≤ 1 / 64) (ξ : ℂ)
    (h1 : 1 / 8 ≤ ‖ξ - 1‖) (h0 : 1 / 8 ≤ ‖ξ‖) :
    IsUnit (ξ • (1 : Matrix ι ι ℂ) - T) ∧ combRZ_opNorm (combRZ_res T ξ) ≤ 16 := by
  have hξ1 : ξ - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h0
    linarith
  set a : ι → ℂ := fun i ↦ if i = e then ξ - 1 else ξ with ha
  set b : ι → ℂ := fun i ↦ if i = e then (ξ - 1)⁻¹ else ξ⁻¹ with hb
  have hA : ξ • (1 : Matrix ι ι ℂ) - Matrix.single e e 1 = Matrix.diagonal a := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hie : i = e
      · subst hie
        simp [ha]
      · simp [ha, hie, Ne.symm hie]
    · have hne : ¬(e = i ∧ e = j) := fun h ↦ hij (h.1.symm.trans h.2)
      simp [hij, hne]
  have hab : ∀ i, a i * b i = 1 := by
    intro i
    by_cases hie : i = e <;> simp [ha, hb, hie, hξ1, hξ0]
  have hAB : Matrix.diagonal a * Matrix.diagonal b = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [hab]
    exact Matrix.diagonal_one
  have hBA : Matrix.diagonal b * Matrix.diagonal a = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_comm (b _) (a _), hab]
    exact Matrix.diagonal_one
  have hBn : ‖Matrix.diagonal b‖ ≤ 8 := by
    rw [Matrix.linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    by_cases hie : i = e
    · simp only [hb, hie, ↓reduceIte, norm_inv]
      rw [inv_le_comm₀ (norm_pos_iff.mpr hξ1) (by norm_num)]
      linarith
    · simp only [hb, hie, ↓reduceIte, norm_inv]
      rw [inv_le_comm₀ (norm_pos_iff.mpr hξ0) (by norm_num)]
      linarith
  have hDn : ‖T - Matrix.single e e 1‖ ≤ 1 / 64 := hT
  have hBD : ‖Matrix.diagonal b * (T - Matrix.single e e 1)‖ ≤ 1 / 8 := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖Matrix.diagonal b‖ * ‖T - Matrix.single e e 1‖ ≤ 8 * (1 / 64) :=
          mul_le_mul hBn hDn (norm_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hfact : ξ • (1 : Matrix ι ι ℂ) - T =
      Matrix.diagonal a * (1 - Matrix.diagonal b * (T - Matrix.single e e 1)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hAB, one_mul, ← hA]
    abel
  have hunit : IsUnit (ξ • (1 : Matrix ι ι ℂ) - T) := by
    rw [hfact]
    exact (IsUnit.of_mul_eq_one _ hAB).mul
      (isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt hBD (by norm_num)))
  refine ⟨hunit, ?_⟩
  have hRR : (ξ • (1 : Matrix ι ι ℂ) - T) * combRZ_res T ξ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hReq : combRZ_res T ξ - Matrix.diagonal b * (T - Matrix.single e e 1) * combRZ_res T ξ =
      Matrix.diagonal b := by
    have h := congrArg (fun X ↦ Matrix.diagonal b * X) hRR
    simp only [mul_one] at h
    rw [hfact, ← mul_assoc, ← mul_assoc, hBA, one_mul, sub_mul, one_mul] at h
    exact h
  have hn : combRZ_opNorm (combRZ_res T ξ) ≤ 8 + 1 / 8 * combRZ_opNorm (combRZ_res T ξ) := by
    have e1 : combRZ_res T ξ = Matrix.diagonal b +
        Matrix.diagonal b * (T - Matrix.single e e 1) * combRZ_res T ξ :=
      sub_eq_iff_eq_add.mp hReq
    calc combRZ_opNorm (combRZ_res T ξ)
        = ‖Matrix.diagonal b +
            Matrix.diagonal b * (T - Matrix.single e e 1) * combRZ_res T ξ‖ :=
          congrArg norm e1
      _ ≤ ‖Matrix.diagonal b‖ +
            ‖Matrix.diagonal b * (T - Matrix.single e e 1)‖ * ‖combRZ_res T ξ‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 8 + 1 / 8 * combRZ_opNorm (combRZ_res T ξ) :=
          add_le_add hBn (mul_le_mul_of_nonneg_right hBD (norm_nonneg _))
  linarith

/-- **Simple eigenvalue from a rank-one splitting.** Let `T v = λ v`, `wᵀ T = λ wᵀ`,
`wᵀ v = 1`, `|λ - 1| ≤ 1/32` and `‖T - λ v wᵀ‖ ≤ 1/8`. Then `λ` is a root of multiplicity one of
the characteristic polynomial of `T`, and every root `ξ ≠ λ` satisfies `|ξ| ≤ 1/8`. The proof
uses `Q P = 0` for `P = v wᵀ`, `Q = T - λ P` (so the left-eigenvector hypothesis is not needed),
`ξ - T = (ξ - Q)(1 - (λ/ξ) P)` and `det (1 - c P) = 1 - c`. -/
theorem combRZ_charpoly_of_split {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ)
    (lam : ℂ) (v w : ι → ℂ) (hlam : ‖lam - 1‖ ≤ 1 / 32) (hv : T.mulVec v = lam • v)
    (_hw : Matrix.vecMul w T = lam • w) (hwv : w ⬝ᵥ v = 1)
    (hQ : combRZ_opNorm (T - lam • Matrix.vecMulVec v w) ≤ 1 / 8) :
    T.charpoly.IsRoot lam ∧ T.charpoly.rootMultiplicity lam = 1 ∧
      ∀ ξ : ℂ, T.charpoly.IsRoot ξ → ξ = lam ∨ ‖ξ‖ ≤ 1 / 8 := by
  set P : Matrix ι ι ℂ := Matrix.vecMulVec v w with hP
  set Q : Matrix ι ι ℂ := T - lam • P with hQdef
  have hQn : ‖Q‖ ≤ 1 / 8 := hQ
  have hlam_ge : 31 / 32 ≤ ‖lam‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) lam
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hlam0 : lam ≠ 0 := by
    intro h
    rw [h, norm_zero] at hlam_ge
    linarith
  have hPP : P * P = P := by
    rw [hP, Matrix.vecMulVec_mul_vecMulVec, hwv, one_smul]
  have hTP : T * P = lam • P := by
    rw [hP, Matrix.mul_vecMulVec, hv, Matrix.smul_vecMulVec]
  have hQP : Q * P = 0 := by
    rw [hQdef, sub_mul, hTP, Matrix.smul_mul, hPP, sub_self]
  have hdetP : ∀ c : ℂ, (1 - c • P).det = 1 - c := by
    intro c
    have h : 1 - c • P =
        1 + Matrix.replicateCol Unit (-c • v) * Matrix.replicateRow Unit w := by
      rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec, hP, neg_smul, sub_eq_add_neg]
    rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hwv,
      smul_eq_mul, mul_one, ← sub_eq_add_neg]
  have hdetQ : ∀ ξ : ℂ, 1 / 8 < ‖ξ‖ → (ξ • (1 : Matrix ι ι ℂ) - Q).det ≠ 0 := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hξ
      linarith
    have hsmall : ‖ξ⁻¹ • Q‖ < 1 := by
      calc ‖ξ⁻¹ • Q‖ ≤ ‖ξ⁻¹‖ * ‖Q‖ := norm_smul_le _ _
        _ ≤ ‖ξ⁻¹‖ * (1 / 8) := mul_le_mul_of_nonneg_left hQn (norm_nonneg _)
        _ < 1 := by
          rw [norm_inv, inv_mul_eq_div, div_lt_one (by positivity)]
          exact hξ
    have hfac : ξ • (1 : Matrix ι ι ℂ) - Q = ξ • (1 - ξ⁻¹ • Q) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hξ0, one_smul]
    rw [hfac, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hξ0)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hsmall)).ne_zero
  have hfacT : ∀ ξ : ℂ, ξ ≠ 0 →
      ξ • (1 : Matrix ι ι ℂ) - T = (ξ • (1 : Matrix ι ι ℂ) - Q) * (1 - (lam / ξ) • P) := by
    intro ξ hξ
    have h1 : ξ • (1 : Matrix ι ι ℂ) * ((lam / ξ) • P) = lam • P := by
      rw [Matrix.smul_mul, one_mul, smul_smul, mul_div_cancel₀ _ hξ]
    have h2 : Q * ((lam / ξ) • P) = 0 := by
      rw [Matrix.mul_smul, hQP, smul_zero]
    rw [mul_sub, mul_one, sub_mul, h1, h2, sub_zero, hQdef]
    abel
  have hev : ∀ (M : Matrix ι ι ℂ) (ξ : ℂ),
      M.charpoly.eval ξ = (ξ • (1 : Matrix ι ι ℂ) - M).det := by
    intro M ξ
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hpoly : (Polynomial.X * T.charpoly : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C lam) * Q.charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ
    show Polynomial.eval ξ (Polynomial.X * T.charpoly) =
      Polynomial.eval ξ ((Polynomial.X - Polynomial.C lam) * Q.charpoly)
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hev, hev, hfacT ξ hξ0, Matrix.det_mul, hdetP]
    field_simp
  have hnotQ : ¬ Q.charpoly.IsRoot lam := by
    rw [Polynomial.IsRoot.def, hev]
    exact hdetQ lam (by linarith)
  have hχ0 : T.charpoly ≠ 0 := (Matrix.charpoly_monic T).ne_zero
  have hχQ0 : Q.charpoly ≠ 0 := (Matrix.charpoly_monic Q).ne_zero
  have hmult : T.charpoly.rootMultiplicity lam = 1 := by
    have h := congrArg (Polynomial.rootMultiplicity lam) hpoly
    have hX : Polynomial.rootMultiplicity lam (Polynomial.X : Polynomial ℂ) = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero]
      simp [hlam0]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hχ0),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero lam) hχQ0),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero hnotQ,
      hX] at h
    omega
  have hroot : T.charpoly.IsRoot lam := by
    rw [← Polynomial.rootMultiplicity_pos hχ0, hmult]
    exact Nat.one_pos
  refine ⟨hroot, hmult, ?_⟩
  intro ξ hξ
  by_cases hξl : ξ = lam
  · exact Or.inl hξl
  right
  by_contra hlt
  have h := congrArg (Polynomial.eval ξ) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, hξ.eq_zero, mul_zero, hev] at h
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · exact hξl (sub_eq_zero.mp h0)
  · exact hdetQ ξ (not_le.mp hlt) h0

end Ising3D
