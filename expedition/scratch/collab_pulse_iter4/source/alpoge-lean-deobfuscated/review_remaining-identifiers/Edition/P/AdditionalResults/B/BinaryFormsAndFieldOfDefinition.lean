/- Reading edition
Relates binary forms to their dehomogenized polynomials and projective coordinates, then
shows a map sending more than 2d points to subfield-rational points is a scalar multiple
of one defined over the subfield.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open Polynomial

section FieldSection6
variable {E : Type} [Field E]

def binaryForm2 (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem binaryForm_isHomogeneous2 (de : ℕ) (a : Fin (de + 1) → E) : (binaryForm2 de a).IsHomogeneous de := by
  unfold binaryForm2
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem aeval_binary_form {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (binaryForm2 de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [binaryForm2, map_sum, mul_assoc]

theorem eval_binaryForm (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (binaryForm2 de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [binaryForm2, map_sum, mul_assoc]

theorem map_binary_form {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (binaryForm2 de a) = binaryForm2 de (fun k => s (a k)) := by
  simp [binaryForm2, map_sum]

theorem binary_form_mul_coeffs (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    binaryForm2 de (fun k => μ * a k) = MvPolynomial.C μ * binaryForm2 de a := by
  simp only [binaryForm2, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem component_eq_binaryForm (m0 : Resultant3.HomogeneousMapProperties) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : HomogeneousMap2 K de) (i : Fin 2) :
    ![g.F, g.G] i = binaryForm2 de (fun k => coefficientVector de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.act2 v i := by fin_cases i <;> rfl
  rw [e1, hact v i, eval_binaryForm]

def polynomialOfCoeffs (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem dehomPoly_coeff (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (polynomialOfCoeffs de a).coeff k = a k := by
  simp [polynomialOfCoeffs, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem dehomPoly_natDegree_le (de : ℕ) (a : Fin (de + 1) → E) : (polynomialOfCoeffs de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem eval_eq_sum_coeff_mul_pow (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (polynomialOfCoeffs de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [polynomialOfCoeffs, eval_finsetSum]

theorem eq_dehomPoly_coeffs (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = polynomialOfCoeffs de (fun k => p.coeff k) := by
  ext n
  simp only [polynomialOfCoeffs, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def IsProjectiveImage (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem sum_at_infinity_eq_last (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem sum_at_one_eq_eval (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (polynomialOfCoeffs de a).eval x := by
  simp [eval_eq_sum_coeff_mul_pow]

theorem cross_ratio (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra hNonzero
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr hNonzero
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem eq_scalar_of_coprime_cross (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end FieldSection6

theorem ratio_cross_mul_eq {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : Resultant3.projRatio w = z) :
    w 0 * projCoords z 1 = w 1 * projCoords z 0 := by
  unfold Resultant3.projRatio at h
  split_ifs at h with h1
  · subst h
    simp [projCoords, h1]
  · subst h
    simp only [projCoords, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem projCoords_map {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    projCoords (x.map s) = fun i => s (projCoords x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [projCoords]

theorem projCoords_ne_zero {A : Type} [Field A] (x : Option A) : projCoords x ≠ 0 := by
  cases x with
  | none => intro h; simpa [projCoords] using congrFun h 0
  | some a => intro h; simpa [projCoords] using congrFun h 1

theorem coeffs_proportional_of_many_matches (m0 : Resultant3.HomogeneousMapProperties) {K ι : Type} [Field K] {de : ℕ} (g : HomogeneousMap2 K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (pairCoords3 : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, pairCoords3 x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, IsProjectiveImage de (coefficientVector de ![g.F, g.G]) (projCoords (p x)) (pairCoords3 x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, IsProjectiveImage de c (projCoords (p x)) (pairCoords3 x)) :
    ∃ μ : K, c = μ • coefficientVector de ![g.F, g.G] := by
  classical
  obtain ⟨hPDegLe, hQDegLe, hcop, htop, hTopDegree2, -⟩ := m0 K de g
  set coeffVector5 := coefficientVector de ![g.F, g.G] with hcSpec
  set P := Resultant3.dehomogenize3 g.F
  set Q := Resultant3.dehomogenize3 g.G
  have hP : P = polynomialOfCoeffs de (fun k => coeffVector5 (0, k)) := by
    rw [eq_dehomPoly_coeffs de P hPDegLe]; congr 1; funext k; exact (hTopDegree2 k).1.symm
  have hQ : Q = polynomialOfCoeffs de (fun k => coeffVector5 (1, k)) := by
    rw [eq_dehomPoly_coeffs de Q hQDegLe]; congr 1; funext k; exact (hTopDegree2 k).2.symm
  set pc := polynomialOfCoeffs de (fun k => c (0, k))
  set qc := polynomialOfCoeffs de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have hRDegLe : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := dehomPoly_natDegree_le de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := dehomPoly_natDegree_le de _
      exact natDegree_mul_le.trans (by omega)
  set rootSet : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ rootSet, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold IsProjectiveImage at h1 h2
    rw [hpx] at h1 h2
    simp only [projCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [sum_at_one_eq_eval, sum_at_one_eq_eval] at h1 h2
    rw [← hP, ← hQ] at h2
    have := cross_ratio _ _ _ _ (pairCoords3 x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have hRZero : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold IsProjectiveImage at h1 h2
      rw [hpx] at h1 h2
      simp only [projCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [sum_at_infinity_eq_last, sum_at_infinity_eq_last] at h1 h2
      have hx' := cross_ratio _ _ _ _ (pairCoords3 x) (hy0 x hx) h1 h2
      have hRTopCoeff : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (dehomPoly_natDegree_le de _) (by rw [hQ]; exact dehomPoly_natDegree_le de _),
          coeff_mul_add_eq_of_natDegree_le (dehomPoly_natDegree_le de _) (by rw [hP]; exact dehomPoly_natDegree_le de _)]
        have e0 := dehomPoly_coeff de (fun k => c (0, k)) (Fin.last de)
        have e1 := dehomPoly_coeff de (fun k => c (1, k)) (Fin.last de)
        have e2 := dehomPoly_coeff de (fun k => coeffVector5 (0, k)) (Fin.last de)
        have hRowEq := dehomPoly_coeff de (fun k => coeffVector5 (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 hRowEq
        rw [hP, hQ, e0, e1, e2, hRowEq, hx']
        ring
      have hcard : 2 * de ≤ rootSet.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra hNeZero65
      have hNonzero : R.natDegree ≠ 2 * de := fun h =>
        hNeZero65 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact hRTopCoeff))
      exact hNeZero65 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R rootSet hroots (by omega))
    · have hcard : T.card = rootSet.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R rootSet hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp hRZero
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have hPDegEq : P.natDegree = de := le_antisymm hPDegLe (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact eq_scalar_of_coprime_cross P Q pc qc hcop hP0 (by rw [hPDegEq]; exact dehomPoly_natDegree_le de _) heq
    · have hQDegEq : Q.natDegree = de := le_antisymm hQDegLe (le_natDegree_of_ne_zero h)
      have hQNe : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := eq_scalar_of_coprime_cross Q P qc pc hcop.symm hQNe (by rw [hQDegEq]; exact dehomPoly_natDegree_le de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext idx30
  obtain ⟨i, k⟩ := idx30
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [dehomPoly_coeff, hP, dehomPoly_coeff] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [dehomPoly_coeff, hQ, dehomPoly_coeff] at this
    simpa using this

theorem field_of_definition_descent (m0 : Resultant3.HomogeneousMapProperties) : Resultant3.fieldOfDefinitionDescent := by
  intro K' K _ _ _ _ s de g T hT hTProp
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, hTopDegree2, hact, -, -, -⟩ := m0 K de g
  set coeffVector5 := coefficientVector de ![g.F, g.G] with hcSpec
  have hMapExists : ∀ x : Option K', ∃ y : Option K', x ∈ T → Resultant3.evalProjective g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := hTProp x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using hMapExists
  have hMatchedMap : ∀ x ∈ T, IsProjectiveImage de coeffVector5 (projCoords (x.map s)) (fun i => s (projCoords (y x) i)) := by
    intro x hx
    have h1 := ratio_cross_mul_eq (g.act2 (projCoords (x.map s))) _ (hy x hx)
    rw [projCoords_map s (y x)] at h1
    unfold IsProjectiveImage
    rw [← hact (projCoords (x.map s)) 0, ← hact (projCoords (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, coeffVector5 (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(hTopDegree2 (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(hTopDegree2 (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (coeffVector5 (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have hPhiMul : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), coeffVector5 (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (coeffVector5 (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have hMatchedComp : ∀ x ∈ T, IsProjectiveImage de (fun idx30 => φ (coeffVector5 idx30)) (projCoords x) (projCoords (y x)) := by
    intro x hx
    have h := congrArg φ (hMatchedMap x hx)
    unfold IsProjectiveImage at h ⊢
    rw [projCoords_map] at h
    rw [hPhiMul, hPhiMul] at h
    exact h
  have hVanish : ∀ x ∈ T, IsProjectiveImage de (fun idx30 => s (φ (coeffVector5 idx30))) (projCoords (x.map s))
      (fun i => s (projCoords (y x) i)) := by
    intro x hx
    have h := congrArg s (hMatchedComp x hx)
    unfold IsProjectiveImage at h ⊢
    rw [projCoords_map]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (projCoords (y x) i)) ≠ 0 := by
    intro x _
    rw [← projCoords_map]
    exact projCoords_ne_zero _
  obtain ⟨μ, hMu⟩ := coeffs_proportional_of_many_matches m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (projCoords (y x) i)) hy0 (by omega) hMatchedMap _ hVanish
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun hMu (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (coeffVector5 (i, k)))) = fun k => μ * coeffVector5 (i, k) := fun i =>
    funext fun k => by simpa using congrFun hMu (i, k)
  have hF : g.F = binaryForm2 de (fun k => coeffVector5 (0, k)) := component_eq_binaryForm m0 g 0
  have hG : g.G = binaryForm2 de (fun k => coeffVector5 (1, k)) := component_eq_binaryForm m0 g 1
  refine ⟨⟨binaryForm2 de (fun k => φ (coeffVector5 (0, k))), binaryForm2 de (fun k => φ (coeffVector5 (1, k))), binaryForm_isHomogeneous2 _ _,
    binaryForm_isHomogeneous2 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v hVProp
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have hPsiAeval : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (binaryForm2 de (fun k => φ (coeffVector5 (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (binaryForm2 de (fun k => coeffVector5 (i, k))) := by
      intro i
      rw [aeval_binary_form, aeval_binary_form, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (coeffVector5 (i, k))) = μ * coeffVector5 (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (coeffVector5 (i, k))) = s (φ (coeffVector5 (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply hVProp
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.hTrivialZero _ hv' with h | h
    · apply h
      have := hPsiAeval 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := hPsiAeval 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (binaryForm2 de (fun k => φ (coeffVector5 (0, k))))
    rw [map_binary_form, hcomp 0, binary_form_mul_coeffs, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (binaryForm2 de (fun k => φ (coeffVector5 (1, k))))
    rw [map_binary_form, hcomp 1, binary_form_mul_coeffs, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end TwoEmbeddingInterpolation.M
