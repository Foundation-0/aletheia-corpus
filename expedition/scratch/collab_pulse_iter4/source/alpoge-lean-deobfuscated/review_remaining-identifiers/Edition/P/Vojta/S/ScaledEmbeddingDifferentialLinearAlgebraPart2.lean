/- Reading edition
Proves linearity and scalar compatibility of scaled embedding differentials, solves
selected vanishing equations uniquely under a nonzero determinant, and characterizes
spanning by differential vectors.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial Module

namespace ScaledEmbeddingDifferentials

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem eval_coeff_poly_comp (f : S →+* S') (c : γ → S) (x : Fin s → S) (ϑ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : evalCoeffPoly (f ∘ c) (f ∘ x) (f ϑ) a = f (evalCoeffPoly c x ϑ a) := by
  unfold evalCoeffPoly evaluationHom2
  rw [Polynomial.hom_eval₂, MvPolynomial.comp_eval₂Hom, ← Sum.comp_elim]
  congr 2
  exact RingHom.ext_int _ _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem coord_map (f : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    𝒮.coord2 (f ∘ c) (f ∘ t) (f ϑ) l = f (𝒮.coord2 c t ϑ l) := by
  simp only [ScaledEmbedding.coord2, eval_coeff_poly_comp, map_div₀]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem regular_map2 (f : S →+* S') {c : γ → S} {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular2 c t ϑ) :
    𝒮.Regular2 (f ∘ c) (f ∘ t) (f ϑ) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by rw [eval_coeff_poly_comp, h₁, map_zero], by rw [eval_coeff_poly_comp]; exact (map_ne_zero f).2 h₂, fun l => ?_⟩
  rw [coord_map]
  exact (map_ne_zero f).2 (h₃ l)

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_map (f : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (f ∘ c) (f ∘ t) (f ϑ) (f ∘ z) l = f (𝒮.logDeriv4 c t ϑ z l) := by
  simp only [ScaledEmbedding.logDeriv4, ScaledEmbedding.residueRatio, eval_coeff_poly_comp, map_sub, map_div₀, map_mul, map_sum, Function.comp_apply]

omit [Fintype γ] in
theorem map_variable_basis_direction (f : S →+* S') (j : Fin s) :
    f ∘ Sum.elim (0 : γ → S) (Pi.single j 1) = Sum.elim (0 : γ → S') (Pi.single j 1) := by
  funext k
  cases k <;> simp [Pi.single_apply, apply_ite f]

omit [Fintype σ] [DecidableEq σ] in
theorem minor_map2 (f : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.logDerivMinor (f ∘ c) (f ∘ t) (f ϑ) I = f (𝒮.logDerivMinor c t ϑ I) := by
  unfold ScaledEmbedding.logDerivMinor
  rw [RingHom.map_det]
  congr 1
  ext j i
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← log_deriv_map, map_variable_basis_direction]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem sub_quotients_eq_sum_weighted_sub_quotients {ι : Type} [Fintype ι] (z dA dB dW : ι → S) (a b p q w : S) :
    (∑ k, z k * dA k - p * (∑ k, z k * dW k) / w) / a - (∑ k, z k * dB k - q * (∑ k, z k * dW k) / w) / b =
      ∑ k, z k * ((dA k - p * dW k / w) / a - (dB k - q * dW k / w) / b) := by
  have h : ∀ k, z k * ((dA k - p * dW k / w) / a - (dB k - q * dW k / w) / b) =
      z k * dA k / a - p / w / a * (z k * dW k) - (z k * dB k / b - q / w / b * (z k * dW k)) := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => h k]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_eq_sum_single2 [DecidableEq γ] (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (l : σ ⊕ Fin r) : 𝒮.logDeriv4 c t ϑ z l = ∑ k, z k * 𝒮.logDeriv4 c t ϑ (Pi.single k 1) l := by
  simp only [ScaledEmbedding.logDeriv4, ScaledEmbedding.residueRatio, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact sub_quotients_eq_sum_weighted_sub_quotients _ _ _ _ _ _ _ _ _

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_sum_elim_eq_add_sum [DecidableEq γ] (c : γ → S) (t : Fin s → S) (ϑ : S) (w : γ → S) (y : Fin s → S)
    (l : σ ⊕ Fin r) : 𝒮.logDeriv4 c t ϑ (Sum.elim w y) l =
      𝒮.logDeriv4 c t ϑ (Sum.elim w 0) l + ∑ j, y j * 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  rw [log_deriv_eq_sum_single2, log_deriv_eq_sum_single2 (z := Sum.elim w 0), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext k
  cases k <;> simp [Pi.single_apply]

omit [Fintype σ] [DecidableEq σ] in
theorem linear_map_log_deriv_direction [DecidableEq γ] {E : Type} [Field E] [Algebra ℚ E] (π : E →ₗ[ℚ] ℚ) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (w : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    π (𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) w l) =
      𝒮.logDeriv4 c t ϑ (π ∘ w) l := by
  rw [log_deriv_eq_sum_single2, log_deriv_eq_sum_single2 (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap ℚ E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap ℚ E)]
  rw [h, log_deriv_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm, Function.comp_apply]

omit [DecidableEq σ] in
theorem tangent_equations_of_projection [DecidableEq γ] {E : Type} [Field E] [Algebra ℚ E] (π : E →ₗ[ℚ] ℚ)
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → ℚ} {t : Fin s → ℚ} {ϑ : ℚ} (w : γ → E)
    (h : 𝒮.isScaledTangentDirection ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) w) :
    𝒮.isScaledTangentDirection ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coord2 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) =
      fun l => (algebraMap ℚ E).toIntAlgHom (𝒮.coord2 c t ϑ l) := funext fun l => coord_map 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.coord2 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ))
      (pderiv l (ρ i)) = algebraMap ℚ E (MvPolynomial.aeval (𝒮.coord2 c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim w 0) l) =
      𝒮.logDeriv4 c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [linear_map_log_deriv_direction, hw]
  rw [hA, coord_map, ← mul_assoc ((algebraMap ℚ E) _), ← map_mul, ← Algebra.smul_def, map_smul, hL, smul_eq_mul, mul_assoc]

omit [Fintype σ] [DecidableEq σ] in
private theorem log_deriv_eq_add_vec_mul [DecidableEq γ] {c : γ → S} {t : Fin s → S} {ϑ : S} (I : Fin s → σ ⊕ Fin r)
    (w : γ → S) (y : Fin s → S) (j : Fin s) : 𝒮.logDeriv4 c t ϑ (Sum.elim w y) (I j) =
      𝒮.logDeriv4 c t ϑ (Sum.elim w 0) (I j) +
        Matrix.vecMul y (Matrix.of fun j i => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)) j := by
  rw [log_deriv_sum_elim_eq_add_sum]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem exists_jacobian_solution [DecidableEq γ] {c : γ → S} {t : Fin s → S} {ϑ : S} {I : Fin s → σ ⊕ Fin r}
    (hI : 𝒮.logDerivMinor c t ϑ I ≠ 0) (w : γ → S) : ∃ y : Fin s → S, ∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim w y) (I j) = 0 := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.2 hI
  set a : Fin s → S := fun i => 𝒮.logDeriv4 c t ϑ (Sum.elim w 0) (I i)
  refine ⟨Matrix.vecMul (-a) M⁻¹, fun j => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul (-a) M⁻¹) M = -a := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one]
  rw [log_deriv_eq_add_vec_mul, h]
  simp [a]

omit [Fintype σ] [DecidableEq σ] in
theorem tangent_solution_unique_of_minor_ne_zero [DecidableEq γ] {c : γ → S} {t : Fin s → S} {ϑ : S} {I : Fin s → σ ⊕ Fin r}
    (hI : 𝒮.logDerivMinor c t ϑ I ≠ 0) (w : γ → S) {y₁ y₂ : Fin s → S}
    (h₁ : ∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim w y₁) (I j) = 0) (h₂ : ∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim w y₂) (I j) = 0) :
    y₁ = y₂ := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hI)
  refine Matrix.vecMul_injective_iff_isUnit.2 hM (funext fun j => ?_)
  have e₁ := h₁ j
  have e₂ := h₂ j
  rw [log_deriv_eq_add_vec_mul] at e₁ e₂
  exact (add_left_cancel (e₁.trans e₂.symm) :)

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_sum_elim_zero [DecidableEq γ] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim 0 0) l = 0 := by
  rw [log_deriv_eq_sum_single2]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_sum_smul_eq_add_sums [DecidableEq γ] {ι : Type} [Fintype ι] (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : ι → γ → S) (y' : ι → S) (y : Fin s → S) (l : σ ⊕ Fin r) : 𝒮.logDeriv4 c t ϑ (Sum.elim (∑ b, y' b • z b) y) l =
      ∑ j, y j * 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l +
        ∑ b, y' b * 𝒮.logDeriv4 c t ϑ (Sum.elim (z b) 0) l := by
  rw [log_deriv_sum_elim_eq_add_sum, add_comm]
  congr 1
  simp only [log_deriv_eq_sum_single2 𝒮 c t ϑ (Sum.elim _ 0), Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [Fintype σ] [DecidableEq σ] in
theorem tangent_directions_span_iff_mem_sup [DecidableEq γ] {r' : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin r' → γ → S) :
    𝒮.TangentDirectionsSpan c t ϑ z ↔ ∀ v : σ → S,
      v ∈ Submodule.span S (Set.range fun (j : Fin s) (i : σ) => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) (.inl i)) ⊔
        Submodule.span S (Set.range fun (b : Fin r') (i : σ) => 𝒮.logDeriv4 c t ϑ (Sum.elim (z b) 0) (.inl i)) := by
  constructor
  · intro h v
    obtain ⟨y, y', hDecomp⟩ := h v
    refine Submodule.mem_sup.2 ⟨_, (Submodule.mem_span_range_iff_exists_fun S).2 ⟨y, rfl⟩, _,
      (Submodule.mem_span_range_iff_exists_fun S).2 ⟨y', rfl⟩, funext fun i => ?_⟩
    simp [hDecomp i, log_deriv_sum_smul_eq_add_sums, Finset.sum_apply]
  · intro h v
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h v)
    obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 ha
    obtain ⟨y', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hb
    refine ⟨y, y', fun i => ?_⟩
    rw [log_deriv_sum_smul_eq_add_sums, ← hab]
    simp [Finset.sum_apply]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem exists_padded_spanning_subfamily {V J : Type} [AddCommGroup V] [Module S V] [FiniteDimensional S V] [Fintype J] {m : ℕ}
    (hm : finrank S V ≤ m) (f : J → V) :
    ∃ selectionMatrix : Fin m → Option J, Submodule.span S (Set.range fun b => (selectionMatrix b).elim 0 f) = Submodule.span S (Set.range f) := by
  classical
  obtain ⟨κ, a, ha, hSpanEq, hli⟩ := exists_linearIndependent' S f
  have : Finite κ := Finite.of_injective a ha
  let _ := Fintype.ofFinite κ
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hli.fintype_card_le_finrank.trans hm)
  refine ⟨fun b => if h : ∃ k, e k = b then some (a h.choose) else none, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : ∃ k, e k = b
    · simp only [h, dite_true, Option.elim_some]
      exact Submodule.subset_span ⟨_, rfl⟩
    · simp only [h, dite_false, Option.elim_none]
      exact zero_mem _
  · rw [← hSpanEq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have h : ∃ k', e k' = e k := ⟨k, rfl⟩
    refine Submodule.subset_span ⟨e k, ?_⟩
    simp only [h, dite_true, Option.elim_some, Function.comp_apply, e.injective h.choose_spec]

end ScaledEmbeddingDifferentials
end ArithmeticCore.V.FourPointHypotheses
