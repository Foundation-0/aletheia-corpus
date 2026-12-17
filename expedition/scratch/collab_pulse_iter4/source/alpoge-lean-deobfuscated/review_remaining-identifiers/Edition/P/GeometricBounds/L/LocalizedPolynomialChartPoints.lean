/- Reading edition
Identifies complex points of a localized polynomial algebra with the prescribed equation
locus and constructs polynomial representatives after clearing sufficiently large
denominator powers.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set Topology Polynomial

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open ArithmeticCore.Hyperbolic2 (ComplexVec PeriodRepresentation IsPrimitiveElementRepresentation evalPolynomialAtParams evalAt4 complexifyPolynomial)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def fractionEvalHom2 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma fraction_value_eq_fraction_eval_hom (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t S = fractionEvalHom2 ξ t S := rfl

private lemma fraction_eval_hom_const (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    fractionEvalHom2 ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [fractionEvalHom2]

variable [Algebra k ℂ]

private def complexEvalHom (p : ComplexVec n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma complex_eval_C (p : ComplexVec n × ℂ) (c : MvPolynomial (Fin n) k) :
    complexEvalHom p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [complexEvalHom, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma eval_mapped_eq_complex_eval (S : Polynomial (MvPolynomial (Fin n) k)) (p : ComplexVec n × ℂ) :
    evalAt4 (complexifyPolynomial S) p = complexEvalHom p S := by
  simp only [evalAt4, complexifyPolynomial, complexEvalHom, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma continuous_eval_params_vars (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (evalAt4 T) := by
  unfold evalAt4
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuous_complex_eval (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : ComplexVec n × ℂ => complexEvalHom p S := by
  exact (continuous_eval_params_vars (complexifyPolynomial S)).congr fun p => eval_mapped_eq_complex_eval S p

section Points

variable {R : Subalgebra k K}

private def ComplexPoint.toAlgHom3 (φ : ComplexPoint R) : R →ₐ[k] ℂ := φ

private lemma ComplexPoint.val_eq_apply_of_mem6 (φ : ComplexPoint R) {s : K} (h : s ∈ R) : φ.val s = φ.toAlgHom3 ⟨s, h⟩ := by
  simp only [ComplexPoint.val, h, ↓reduceDIte]
  rfl

private lemma ComplexPoint.val_eq_zero_of_not_mem (φ : ComplexPoint R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [ComplexPoint.val, h, ↓reduceDIte]

private lemma ComplexPoint.val_add15 (φ : ComplexPoint R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.val_eq_apply_of_mem6 hs, φ.val_eq_apply_of_mem6 hs', φ.val_eq_apply_of_mem6 (add_mem hs hs'), ← map_add]
  rfl

private lemma ComplexPoint.val_mul45 (φ : ComplexPoint R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.val_eq_apply_of_mem6 hs, φ.val_eq_apply_of_mem6 hs', φ.val_eq_apply_of_mem6 (mul_mem hs hs'), ← map_mul]
  rfl

private lemma ComplexPoint.val_pow2 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.val_eq_apply_of_mem6 hs, φ.val_eq_apply_of_mem6 (pow_mem hs m), ← map_pow]
  rfl

private lemma ComplexPoint.val_algebra_map2 (φ : ComplexPoint R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.val_eq_apply_of_mem6 (R.algebraMap_mem c), ← φ.toAlgHom3.commutes c]
  rfl

private lemma ComplexPoint.val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  simpa using φ.val_algebra_map2 1

private lemma ComplexPoint.val_zero2 (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  simpa using φ.val_algebra_map2 0

omit [Algebra k ℂ] in
private lemma aeval_mem_of_forall_mem2 {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma ComplexPoint.val_aeval4 (φ : ComplexPoint R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.evalFamily ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.val_algebra_map2 a
  | add p q hp hq => rw [map_add, φ.val_add15 (aeval_mem_of_forall_mem2 hξ p) (aeval_mem_of_forall_mem2 hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.val_mul45 (aeval_mem_of_forall_mem2 hξ p) (aeval_mem_of_forall_mem2 hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma polynomial_eval_mem {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : fractionEvalHom2 ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [fractionEvalHom2, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (aeval_mem_of_forall_mem2 hξ a) (pow_mem ht m)

private lemma ComplexPoint.val_polynomial_eval (φ : ComplexPoint R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (fractionEvalHom2 ξ t S) = complexEvalHom (φ.evalFamily ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.val_add15 (polynomial_eval_mem hξ ht p) (polynomial_eval_mem hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [fractionEvalHom2, complexEvalHom, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.val_mul45 (aeval_mem_of_forall_mem2 hξ a) (pow_mem ht m), φ.val_pow2 ht, φ.val_aeval4 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma coord_mem_localized_algebra (i : Fin n) : ξ i ∈ primitiveAlgebra ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma generator_mem_localized_algebra : t ∈ primitiveAlgebra ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma inv_discriminant_mem_localized_algebra : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ primitiveAlgebra ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : PeriodRepresentation n}

private lemma aeval_delta_ne_zero (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hKernelEq⟩, -⟩ := hDataZ
  intro h0
  have hdvd : P ∣ C Δ := (hKernelEq _).1 (by rw [fraction_value_eq_fraction_eval_hom, fraction_eval_hom_const, h0])
  have h1 : Z.eqn ∣ C Z.additional_joint_input_proof := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.hDisc7)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma exists_discriminant_power_repr (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {s : K} (hs : s ∈ primitiveAlgebra ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), fractionEvalHom2 ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := aeval_delta_ne_zero hDataZ
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [fractionEvalHom2]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [fractionEvalHom2]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [fractionEvalHom2]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, fraction_eval_hom_const] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma eventually_discriminant_power_repr (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {s : K} (hs : s ∈ primitiveAlgebra ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      evalPolynomialAtParams ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := exists_discriminant_power_repr hDataZ hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [fraction_value_eq_fraction_eval_hom, map_mul, map_pow, fraction_eval_hom_const, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}

open Classical in
private def localizedEval2 (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (q : ComplexVec n × ℂ) (s : K) : ℂ :=
  if h : s ∈ primitiveAlgebra ξ t Δ then
    complexEvalHom q (Classical.choose (exists_discriminant_power_repr hDataZ h)).2 / complexEvalHom q (C Δ) ^ (Classical.choose (exists_discriminant_power_repr hDataZ h)).1
  else 0

omit [Algebra k ℂ] in
private lemma eval_cross_difference_eq_zero {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : fractionEvalHom2 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : fractionEvalHom2 ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    fractionEvalHom2 ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, fraction_eval_hom_const, h, h']
  ring

private lemma point_value_eq_of_repr (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) {q : ComplexVec n × ℂ}
    (hKernelEq : ∀ S : Polynomial (MvPolynomial (Fin n) k), fractionEvalHom2 ξ t S = 0 → complexEvalHom q S = 0) (hd : complexEvalHom q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ primitiveAlgebra ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : fractionEvalHom2 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    localizedEval2 hDataZ q s = complexEvalHom q S / complexEvalHom q (C Δ) ^ e := by
  have hc := Classical.choose_spec (exists_discriminant_power_repr hDataZ hs)
  simp only [localizedEval2, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := hKernelEq _ (eval_cross_difference_eq_zero hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def localizedEvalAlgHom (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (q : ComplexVec n × ℂ)
    (hKernelEq : ∀ S : Polynomial (MvPolynomial (Fin n) k), fractionEvalHom2 ξ t S = 0 → complexEvalHom q S = 0) (hd : complexEvalHom q (C Δ) ≠ 0) :
    primitiveAlgebra ξ t Δ →ₐ[k] ℂ where
  toFun r := localizedEval2 hDataZ q r
  map_one' := by
    rw [point_value_eq_of_repr hDataZ hKernelEq hd (1 : primitiveAlgebra ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_discriminant_power_repr hDataZ r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_discriminant_power_repr hDataZ r'.2
    rw [point_value_eq_of_repr hDataZ hKernelEq hd r.2 h, point_value_eq_of_repr hDataZ hKernelEq hd r'.2 h',
      point_value_eq_of_repr hDataZ hKernelEq hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [point_value_eq_of_repr hDataZ hKernelEq hd (0 : primitiveAlgebra ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := exists_discriminant_power_repr hDataZ r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := exists_discriminant_power_repr hDataZ r'.2
    rw [point_value_eq_of_repr hDataZ hKernelEq hd r.2 h, point_value_eq_of_repr hDataZ hKernelEq hd r'.2 h',
      point_value_eq_of_repr hDataZ hKernelEq hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, fraction_eval_hom_const, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [point_value_eq_of_repr hDataZ hKernelEq hd (algebraMap k (primitiveAlgebra ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [fractionEvalHom2])]
    simp [complexEvalHom]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}

private lemma ComplexPoint.val_localized_polynomial_eval (φ : ComplexPoint (primitiveAlgebra ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (fractionEvalHom2 ξ t S) = complexEvalHom (φ.evalFamily ξ, φ.val t) S :=
  φ.val_polynomial_eval coord_mem_localized_algebra generator_mem_localized_algebra S

private lemma ComplexPoint.val_discriminant_eq_complex_eval (φ : ComplexPoint (primitiveAlgebra ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = complexEvalHom (φ.evalFamily ξ, φ.val t) (C Δ) := by
  rw [← φ.val_localized_polynomial_eval, fraction_eval_hom_const]

private lemma ComplexPoint.complex_eval_discriminant_ne_zero (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (φ : ComplexPoint (primitiveAlgebra ξ t Δ)) :
    complexEvalHom (φ.evalFamily ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ primitiveAlgebra ξ t Δ := aeval_mem_of_forall_mem2 coord_mem_localized_algebra Δ
  have h := φ.val_mul45 hm inv_discriminant_mem_localized_algebra
  rw [mul_inv_cancel₀ (aeval_delta_ne_zero hDataZ), φ.val_one2, φ.val_discriminant_eq_complex_eval] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma ComplexPoint.complex_eval_zero_of_eval_zero (φ : ComplexPoint (primitiveAlgebra ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : fractionEvalHom2 ξ t S = 0) : complexEvalHom (φ.evalFamily ξ, φ.val t) S = 0 := by
  rw [← φ.val_localized_polynomial_eval, hS, φ.val_zero2]

private lemma ComplexPoint.val_eq_point_value (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) (φ : ComplexPoint (primitiveAlgebra ξ t Δ)) (s : K) :
    φ.val s = localizedEval2 hDataZ (φ.evalFamily ξ, φ.val t) s := by
  by_cases hs : s ∈ primitiveAlgebra ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := exists_discriminant_power_repr hDataZ hs
    have hd := φ.complex_eval_discriminant_ne_zero hDataZ
    rw [point_value_eq_of_repr hDataZ (fun _ => φ.complex_eval_zero_of_eval_zero) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.val_localized_polynomial_eval, φ.val_mul45 (pow_mem (aeval_mem_of_forall_mem2 coord_mem_localized_algebra Δ) _) hs,
      φ.val_pow2 (aeval_mem_of_forall_mem2 coord_mem_localized_algebra Δ), φ.val_discriminant_eq_complex_eval] at h'
    rw [h', mul_comm]
  · simp [localizedEval2, hs, φ.val_eq_zero_of_not_mem hs]

private lemma is_embedding_point_coordinates (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) :
    IsEmbedding fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => (φ.evalFamily ξ, φ.val t) := by
  let D : Set (ComplexVec n × ℂ) := {q | complexEvalHom q (C Δ) ≠ 0}
  let F : ComplexPoint (primitiveAlgebra ξ t Δ) → D := fun φ => ⟨(φ.evalFamily ξ, φ.val t), φ.complex_eval_discriminant_ne_zero hDataZ⟩
  let H : D → K → ℂ := fun q s => localizedEval2 hDataZ q.1 s
  have hG : (fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.val_eq_point_value hDataZ s
  have hind : IsInducing fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ primitiveAlgebra ξ t Δ
    · simp only [H, localizedEval2, h, ↓reduceDIte]
      exact ((continuous_complex_eval _).comp continuous_subtype_val).div
        (((continuous_complex_eval _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, localizedEval2, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have hValEq : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := hValEq r
    rwa [φ.val_eq_apply_of_mem6 r.2, φ'.val_eq_apply_of_mem6 r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : PeriodRepresentation n}

private lemma range_point_coordinates (hDataZ : IsPrimitiveElementRepresentation ξ t Δ Z) :
    range (fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => (φ.evalFamily ξ, φ.val t)) = Z.periodPoints2 := by
  obtain ⟨hdisc, ⟨P, hP, -, hKernelEq⟩, -⟩ := id hDataZ
  have hEvalEq : ∀ q : ComplexVec n × ℂ, MvPolynomial.eval q.1 Z.additional_joint_input_proof = complexEvalHom q (C Δ) := fun q => by
    rw [hdisc, complex_eval_C]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, eval_mapped_eq_complex_eval]
      exact φ.complex_eval_zero_of_eval_zero ((hKernelEq P).2 dvd_rfl)
    · rw [hEvalEq]
      exact φ.complex_eval_discriminant_ne_zero hDataZ
  · rintro ⟨h0, hd⟩
    rw [hEvalEq] at hd
    have hEvalKernel : ∀ S : Polynomial (MvPolynomial (Fin n) k), fractionEvalHom2 ξ t S = 0 → complexEvalHom q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (hKernelEq S).1 hS
        rw [map_mul, ← eval_mapped_eq_complex_eval, ← hP, h0, zero_mul]
    let φ : ComplexPoint (primitiveAlgebra ξ t Δ) := localizedEvalAlgHom hDataZ q hEvalKernel hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.val_eq_apply_of_mem6 (coord_mem_localized_algebra i)]
      change localizedEval2 hDataZ q (ξ i) = q.1 i
      rw [point_value_eq_of_repr hDataZ hEvalKernel hd (coord_mem_localized_algebra i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [fractionEvalHom2])]
      simp [complexEvalHom]
    · change φ.val t = q.2
      rw [φ.val_eq_apply_of_mem6 generator_mem_localized_algebra]
      change localizedEval2 hDataZ q t = q.2
      rw [point_value_eq_of_repr hDataZ hEvalKernel hd generator_mem_localized_algebra (e := 0) (S := X) (by simp [fractionEvalHom2])]
      simp [complexEvalHom]

end Range

theorem localized_chart_point_facts : PeriodEmbeddingFacts := by
  intro k K _ _ _ _ n ξ t Δ Z hDataZ
  refine ⟨is_embedding_point_coordinates hDataZ, range_point_coordinates hDataZ, aeval_delta_ne_zero hDataZ,
    fun S => ⟨polynomial_eval_mem coord_mem_localized_algebra generator_mem_localized_algebra S, fun φ => ?_⟩,
    fun s hs => eventually_discriminant_power_repr hDataZ hs⟩
  rw [eval_mapped_eq_complex_eval]
  exact φ.val_localized_polynomial_eval S

end ArithmeticCore.MilnorWood2.ArithmeticModel
