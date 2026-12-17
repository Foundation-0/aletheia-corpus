/- Reading edition
Uses algebraic independence and bounded polynomial relations to construct coordinate
slices of dimension at least one less outside a finite exceptional set of explicitly
bounded size.
-/

import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds
import P.SpecialSubvarieties.F.FiniteGrowthSpanAlgebra
import P.AdditionalResults.C.CountableAlgebraicClosureFields

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.A
open Siegel2 MvPolynomial GrowthBounds GrowthBounds.U

theorem exists_algebraic_specialization (ext : FrobeniusProjectiveFiltration.ResiduePowerLifting) (K : Subfield ℂ) {σ ι : Type} [Fintype σ] {t : ι → ℂ} (ht : AlgebraicIndependent K t) (y : σ → ℂ)
    (m : σ → Polynomial (MvPolynomial ι K)) (hm : ∀ a, (m a).eval₂ (aeval t : MvPolynomial ι K →ₐ[K] ℂ) (y a) = 0)
    (z : ι → ℂ) (hz : ∀ a, aeval z (m a).leadingCoeff ≠ 0) :
    ∃ x : σ → ℂ, ∀ P : MvPolynomial (ι ⊕ σ) K, aeval (Sum.elim t y) P = 0 → aeval (Sum.elim z x) P = 0 := by
  let 𝔭 := RingHom.ker (aeval z : MvPolynomial ι K →ₐ[K] ℂ)
  haveI : 𝔭.IsPrime := RingHom.ker_isPrime _
  let B := Localization.AtPrime 𝔭
  have n0 : ∀ s : 𝔭.primeCompl, aeval t s.1 ≠ 0 := fun s h => s.2 (by rw [ht.eq_zero_of_aeval_eq_zero _ h]; exact 𝔭.zero_mem)
  let j : B →+* ℂ := IsLocalization.lift (M := 𝔭.primeCompl) (g := (aeval t : MvPolynomial ι K →ₐ[K] ℂ)) fun s => (n0 s).isUnit
  let φ : B →+* ℂ := IsLocalization.lift (M := 𝔭.primeCompl) (g := (aeval z : MvPolynomial ι K →ₐ[K] ℂ)) fun s =>
    Ne.isUnit s.2
  have hJAlgebraMap : ∀ Q, j (algebraMap _ B Q) = aeval t Q := IsLocalization.lift_eq _
  have hPhiAlgebraMap : ∀ Q, φ (algebraMap _ B Q) = aeval z Q := IsLocalization.lift_eq _
  letI := j.toAlgebra
  have int : ∀ a, y a ∈ integralClosure B ℂ := fun a => by
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨_, hz a⟩ : 𝔭.primeCompl)
    have e : ((m a).map (algebraMap _ B)).leadingCoeff = u :=
      (Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hu ▸ u.ne_zero)).trans hu.symm
    have h := isIntegral_leadingCoeff_smul ((m a).map (algebraMap _ B)) (y a) (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hm a]; congr 1; exact RingHom.ext hJAlgebraMap)
    have := h.smul (↑u⁻¹ : B)
    rwa [e, smul_smul, u.inv_mul, one_smul] at this
  obtain ⟨ψ, hψ⟩ := ext B (integralClosure B ℂ) ℂ (algebraMap _ _) φ (fun x => Algebra.IsIntegral.isIntegral x) fun b hb => by
    obtain ⟨⟨Q, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl b
    have h : j (IsLocalization.mk' B Q s) = 0 := congrArg Subtype.val hb
    have := congrArg j (IsLocalization.mk'_spec B Q s)
    rw [map_mul, h, zero_mul, hJAlgebraMap] at this
    simp [ht.eq_zero_of_aeval_eq_zero _ this.symm]
  let g : MvPolynomial (ι ⊕ σ) K →+* integralClosure B ℂ := eval₂Hom ((algebraMap B _).comp ((algebraMap (MvPolynomial ι K) B).comp C))
    (Sum.elim (fun i => algebraMap B _ (algebraMap (MvPolynomial ι K) B (X i))) fun a => ⟨y a, int a⟩)
  have hPsiAlgebraMap : ∀ Q, ψ (algebraMap B _ (algebraMap _ B Q)) = aeval z Q := fun Q => (DFunLike.congr_fun hψ _).trans (hPhiAlgebraMap Q)
  have v1 : ∀ Q, ((algebraMap B (integralClosure B ℂ) (algebraMap _ B Q) : integralClosure B ℂ) : ℂ) = aeval t Q := hJAlgebraMap
  refine ⟨fun a => ψ ⟨y a, int a⟩, fun P hP => ?_⟩
  have e1 : (integralClosure B ℂ).val.toRingHom.comp g = (aeval (Sum.elim t y) : _ →ₐ[K] ℂ).toRingHom :=
    ringHom_ext (fun r => by simpa [g] using v1 (C r)) (by rintro (i | a) <;> [simpa [g] using v1 (X i); simp [g]])
  have e2 : ψ.comp g = (aeval (Sum.elim z fun a => ψ ⟨y a, int a⟩) : _ →ₐ[K] ℂ).toRingHom :=
    ringHom_ext (fun r => by simpa [g] using hPsiAlgebraMap (C r)) (by rintro (i | a) <;> [simpa [g] using hPsiAlgebraMap (X i); simp [g]])
  have : g P = 0 := Subtype.ext ((DFunLike.congr_fun e1 P).trans hP)
  exact (DFunLike.congr_fun e2 P).symm.trans (by rw [RingHom.comp_apply, this, map_zero])

theorem eq_zero_of_homogeneous_aeval_one_cons_eq_zero {K : Subfield ℂ} {w k : ℕ} {t : Fin w → ℂ} (ht : AlgebraicIndependent K t) {Q : MvPolynomial (Fin (w + 1)) K}
    (hQ : Q.IsHomogeneous k) (h1 : aeval (Fin.cons 1 t : Fin (w + 1) → ℂ) Q = 0) : Q = 0 := by_contra fun h0 => by
  obtain ⟨v, v1, v2⟩ := GrowthBounds.X.exists_eval_ne_zero_normalized hQ h0 0
  have h2 := ht.eq_zero_of_aeval_eq_zero (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) K) Q) (by
    rw [← AlgHom.comp_apply, comp_aeval, ← h1]
    congr 2; funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp)
  have h3 := congrArg (aeval (Fin.tail v)) h2
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h3
  refine v2 (Eq.trans ?_ h3)
  congr 2; funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [v1, Fin.tail]

theorem exists_annihilator_with_coeff_mem_span_pow {K : Subfield ℂ} {w k e : ℕ} {t : Fin w → ℂ} (ht : AlgebraicIndependent K t) {Q : MvPolynomial (Fin (w + 2)) K}
    (hQ : Q.IsHomogeneous k) (hk : k ≤ e) (h0 : Q ≠ 0) {y : ℂ} (h1 : aeval (Fin.cons y (Fin.cons 1 t) : Fin (w + 2) → ℂ) Q = 0)
    {S : Set ℂ} (hS : ∀ i, t i ∈ S) : ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ n, P.coeff n ∈ Submodule.span K (insert 1 S) ^ e := by
  have hDegLe : Q.totalDegree ≤ e := hQ.totalDegree_le.trans hk
  refine ⟨(finSuccEquiv K _ Q).map (aeval (Fin.cons 1 t : Fin (w + 1) → ℂ) : MvPolynomial _ K →ₐ[K] ℂ), fun h => h0 ?_,
    Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv _).trans_le ((degreeOf_le_totalDegree _ _).trans hDegLe)),
    by rw [Polynomial.eval_map, ← aeval_cons_eq_eval2, h1], fun n => ?_⟩
  · refine (map_eq_zero_iff _ (finSuccEquiv K _).injective).1 (Polynomial.ext fun n => by_contra fun h0 => ?_)
    have h1 := congrArg (fun p : Polynomial ℂ => p.coeff n) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1 h0
    have hn : n ≤ k := (Nat.le_add_left _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le _ n h0).trans hQ.totalDegree_le)
    exact h0 (eq_zero_of_homogeneous_aeval_one_cons_eq_zero ht (hQ.finSuccEquiv_coeff_isHomogeneous n _ (Nat.add_sub_cancel' hn)) h1)
  · have := aeval_mem_span_pow_of_total_degree_le (S := insert 1 S) (x := (Fin.cons 1 t : Fin (w + 1) → ℂ))
      (fun i => Fin.cases (.inl rfl) (fun i => .inr (hS i)) i) ((fin_succ_coeff_degree_le Q n).trans hDegLe)
    rw [Set.insert_eq_of_mem (Set.mem_insert 1 S)] at this
    rw [Polynomial.coeff_map]; exact this

theorem discriminant_estimates_le_bound {N N' w e : ℕ} (c1 : N' ≤ N) (hn : w + 1 ≤ N) (he : N + 2 ≤ e) : (N + 1) * ((w + 1 + 1) *
    (1 * ((e + 1) ^ (w + 1 + 1)) ^ N' * ((e + 1) ^ (w + 1 + 1)) ^ 1 * ((w + 1 + 1) * 1 + 1) ^ (w + 1))) ≤ e ^ levelStepCount N := by
  have k := thirty_two_sq_le_step_count N
  generalize levelStepCount N = κ at k
  have e0 : 0 < e := by omega
  have h1 : (e + 1) ^ (w + 1 + 1) ≤ (e ^ 2) ^ (N + 1) :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ e * (e * (1 * ((e ^ 2) ^ (N + 1)) ^ N * ((e ^ 2) ^ (N + 1)) ^ 1 * e ^ N)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) c1))) (Nat.pow_le_pow_left h1 _))
          ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right e0 hn))))
    _ = e ^ (2 * (N + 1) ^ 2 + N + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right e0 (by nlinarith)

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem ratio_scalar_descends {K : Subfield ℂ} {h : ℂ} (h0 : h ≠ 0) {e : ℕ} (he : 1 ≤ e) (U : Submodule K ℂ) (m1 : h ∈ U) (rho_inv_mul_rho : 1 ∈ U) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval h⁻¹ = 0 ∧ ∀ n, P.coeff n ∈ U := by
  refine ⟨Polynomial.C h * Polynomial.X + Polynomial.C (-1), fun z => ?_, Polynomial.natDegree_linear_le.trans he, ?_,
    fun n => ?_⟩
  · have := Polynomial.natDegree_linear (b := -1) h0
    rw [z, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  · rw [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X, Polynomial.eval_C, mul_inv_cancel₀ h0, add_neg_cancel]
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    refine U.add_mem ?_ ?_ <;> split_ifs
    exacts [m1, U.zero_mem, U.neg_mem rho_inv_mul_rho, U.zero_mem]

theorem exists_inv_prod_polynomial_of_span {K : Subfield ℂ} {ξ : κ → ℂ} {e : ℕ} (he : Fintype.card κ + 2 ≤ e) {T : Finset κ} (hProdNe9 : ∏ i ∈ T, ξ i ≠ 0)
    {S : Set ℂ} (hS : ∀ i, ξ i ∈ S) : ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval (∏ i ∈ T, ξ i)⁻¹ = 0 ∧
      ∀ n, P.coeff n ∈ Submodule.span K (insert 1 S) ^ e := by
  have d : (∏ i ∈ T, X i : MvPolynomial κ K).totalDegree ≤ e := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
    exact T.card_le_univ.trans (Nat.le_of_add_right_le he)
  have m1 := aeval_mem_span_pow_of_total_degree_le hS d
  have rho_inv_mul_rho := aeval_mem_span_pow_of_total_degree_le hS ((totalDegree_one (σ := κ) (R := K)).trans_le (Nat.zero_le e))
  rw [map_prod, Finset.prod_congr rfl fun i _ => aeval_X ξ i] at m1
  rw [map_one] at rho_inv_mul_rho
  exact ratio_scalar_descends hProdNe9 (le_trans (Nat.le_add_left 1 _) (Nat.le_of_succ_le he)) _ m1 rho_inv_mul_rho

theorem exists_bounded_relation_with_inv_prod {K : Subfield ℂ} {ξ : κ → ℂ} {w e : ℕ} {j : Fin (w + 1) → κ} (hj : AlgebraicIndependent K (ξ ∘ j))
    (he : Fintype.card κ + 2 ≤ e) (hP : ∀ c, ∃ k ≤ e, ∃ Q : MvPolynomial (Fin (w + 1 + 2)) K, Q.IsHomogeneous k ∧ Q ≠ 0 ∧
      aeval (Fin.cons (ξ c) (Fin.cons 1 (ξ ∘ j)) : Fin (w + 1 + 2) → ℂ) Q = 0) {T : Finset κ} (hProdNe9 : ∏ i ∈ T, ξ i ≠ 0) :
    ∃ b, (Fintype.card κ + 1) * b ≤ e ^ levelStepCount (Fintype.card κ) ∧ ∀ a : Option κ, ∃ Z : MvPolynomial (Fin (w + 1 + 1)) K, Z ≠ 0 ∧
      Z.totalDegree ≤ b ∧ aeval (Fin.cons (a.elim (∏ i ∈ T, ξ i)⁻¹ ξ) (ξ ∘ j) : Fin (w + 1 + 1) → ℂ) Z = 0 := by
  classical
  have hn : w + 1 ≤ Fintype.card κ := by simpa using Fintype.card_le_of_injective j hj.injective.of_comp
  have m : ∀ i, ξ i ∈ ((Finset.univ.image (ξ ∘ j) : Finset ℂ) : Set ℂ) ∪ (Finset.univ.image ξ : Finset ℂ) := fun i =>
    .inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hImageBound := (FiniteGrowthAlgebra.inducedMap K ∅ 0 (w + 1) 0).1 (Finset.univ.image (ξ ∘ j)) (Finset.card_image_le.trans (by simp))
  have g1 := ((FiniteGrowthAlgebra.inducedMap K _ _ _ e).2 hImageBound).2.1 (Finset.univ.image ξ) fun y hy => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, a1, Q, a2, a3, hResult⟩ := hP c
    exact exists_annihilator_with_coeff_mem_span_pow hj a2 a1 a3 hResult fun i => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have g2 := ((FiniteGrowthAlgebra.inducedMap K _ _ _ e).2 g1).2.1 {(∏ i ∈ T, ξ i)⁻¹} fun y hy => by
    rw [Finset.mem_singleton.1 hy]; exact exists_inv_prod_polynomial_of_span he hProdNe9 m
  rw [Finset.card_singleton] at g2
  refine ⟨_, discriminant_estimates_le_bound (Finset.card_image_le (s := Finset.univ) (f := ξ)) hn he, fun a =>
    ((FiniteGrowthAlgebra.inducedMap K _ _ _ 1).2 g2).2.2.2 _ fun i => ?_⟩
  rw [pow_one]
  refine Submodule.subset_span (.inr ?_)
  refine Fin.cases ?_ (fun i => .inl (m (j i))) i
  cases a with
  | none => exact .inr (Finset.mem_coe.2 (Finset.mem_singleton_self _))
  | some a => exact .inl (m a)

theorem lead {K : Subfield ℂ} {w : ℕ} {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) {Z : MvPolynomial (Fin (w + 1 + 1)) K}
    (h : Z ≠ 0) : ∃ B : Finset ℂ, B.card ≤ Z.totalDegree ∧
      ∀ t ∉ B, aeval (Fin.cons t s : Fin (w + 1) → ℂ) (finSuccEquiv K _ Z).leadingCoeff ≠ 0 := by
  classical
  have h1 : (finSuccEquiv K _ Z).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (finSuccEquiv K _).injective).2 h)
  have h2 : (finSuccEquiv K _ Z).leadingCoeff.totalDegree ≤ Z.totalDegree := fin_succ_coeff_degree_le Z _
  generalize (finSuccEquiv K _ Z).leadingCoeff = L at h1 h2
  have h3 : (finSuccEquiv K _ L).map (aeval s : MvPolynomial _ K →ₐ[K] ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (by exact hs)).2 ((map_ne_zero_iff _ (finSuccEquiv K _).injective).2 h1)
  refine ⟨((finSuccEquiv K _ L).map (aeval s : MvPolynomial _ K →ₐ[K] ℂ)).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((natDegree_finSuccEquiv _).trans_le ((degreeOf_le_totalDegree _ _).trans h2)))), fun t ht h => ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots h3, Polynomial.IsRoot, Polynomial.eval_map, ← aeval_cons_eq_eval2, h]

theorem exists_specialization_outside_finite_set (ext : FrobeniusProjectiveFiltration.ResiduePowerLifting) {K : Subfield ℂ} {ξ : κ → ℂ} {w e : ℕ} {j : Fin (w + 1) → κ} (hj : AlgebraicIndependent K (ξ ∘ j))
    (he : Fintype.card κ + 2 ≤ e) (hP : ∀ c, ∃ k ≤ e, ∃ Q : MvPolynomial (Fin (w + 1 + 2)) K, Q.IsHomogeneous k ∧ Q ≠ 0 ∧
      aeval (Fin.cons (ξ c) (Fin.cons 1 (ξ ∘ j)) : Fin (w + 1 + 2) → ℂ) Q = 0) {T : Finset κ} (hProdNe9 : ∏ i ∈ T, ξ i ≠ 0) :
    ∃ isGood : Finset ℂ, isGood.card ≤ e ^ levelStepCount (Fintype.card κ) ∧ ∀ t ∉ isGood, ∃ x : κ → ℂ, ∏ i ∈ T, x i ≠ 0 ∧ x (j 0) = t ∧
      x ∘ j ∘ Fin.succ = ξ ∘ j ∘ Fin.succ ∧ ∀ Q : MvPolynomial κ K, aeval ξ Q = 0 → aeval x Q = 0 := by
  classical
  obtain ⟨b, hb, h⟩ := exists_bounded_relation_with_inv_prod hj he hP hProdNe9
  choose Z hOneLeZ2 dvd_of_hat_eq_zero hNonzero33 using h
  choose B b1 b2 using fun a => lead (hj.comp _ (Fin.succ_injective w)) (hOneLeZ2 a)
  refine ⟨Finset.univ.biUnion B, (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => (b1 a).trans (dvd_of_hat_eq_zero a)).trans
    (by rwa [Finset.card_univ, Fintype.card_option]), fun t ht => ?_⟩
  obtain ⟨x, hx⟩ := exists_algebraic_specialization ext K hj (fun a : Option κ => a.elim (∏ i ∈ T, ξ i)⁻¹ ξ) (fun a => finSuccEquiv K _ (Z a))
    (fun a => by rw [← aeval_cons_eq_eval2]; exact hNonzero33 a) _ fun a => b2 a t fun h => ht (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, h⟩)
  have x1 := fun i => hx (X (.inr (some (j i))) - X (.inl i)) (by rw [map_sub, aeval_X, aeval_X]; exact sub_self _)
  have scaled_C_zero_add_beta_le_C_zero_aux := hx (X (.inr none) * ∏ i ∈ T, X (.inr (some i)) - 1) (by
    simp only [map_sub, map_mul, map_prod, aeval_X, map_one]; exact sub_eq_zero.2 (inv_mul_cancel₀ hProdNe9))
  simp only [map_sub, map_mul, map_prod, aeval_X, map_one, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at x1 scaled_C_zero_add_beta_le_C_zero_aux
  refine ⟨x ∘ some, right_ne_zero_of_mul_eq_one scaled_C_zero_add_beta_le_C_zero_aux, x1 0, _root_.funext fun i => x1 i.succ, fun Q hQ => ?_⟩
  have := hx (rename (Sum.inr ∘ some) Q) (by rw [aeval_rename]; exact hQ)
  rw [aeval_rename] at this
  exact this

theorem slice (fx : IsTrivialOn) (ext : FrobeniusProjectiveFiltration.ResiduePowerLifting) (normExponent : F.ImportedModel Y θ 𝒯) (logDetDefect : F.idealDefinedOver θ F.AlgNumbers Y) {W : Set A}
    (hW : F.Subvariety2 Y (F.coordForm θ) W) {w e : ℕ} (hw : F.dim Y (F.coordForm θ) W = w + 1) (he : Fintype.card κ + 2 ≤ e)
    (hd : CoordinateRelationDegreeBound θ (w + 1) e W) : ∃ (c₀ c₁ : κ) (isGood : Finset ℂ), isGood.card ≤ e ^ levelStepCount (Fintype.card κ) ∧ ∀ t : ℕ,
      (∃ q ∈ W, θ q c₁ ≠ t * θ q c₀) ∧ ((t : ℂ) ∉ isGood → ∃ W₁, F.Subvariety2 Y (F.coordForm θ) W₁ ∧ w ≤ F.dim Y (F.coordForm θ) W₁ ∧
        (∀ p ∈ W₁, p ∈ W ∧ θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ W₁, θ p c₀ ≠ 0) := by
  classical
  choose P p2 hStep16 transpose_mul_killingForm_comm using hd
  choose k k1_2 k2 using fun c => (hStep16 c).1
  obtain ⟨s, T₀, s1, s2⟩ := ((fx.hBinaryInput _ _ Y θ).1 W hW.1).1
  obtain ⟨K, hK, hCountable, a1, a2⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ (K : Set ℂ).Countable ∧
      Subfield.closure (s : Set ℂ) ≤ K ∧ ∀ c m, (P c).coeff m ∈ K := by
    let s' := s ∪ Finset.univ.biUnion fun c => (P c).coeffs
    have := GrowthBounds.hasModularRealizations.countable_subfield_closure_finset s'
    have le : ∀ x ∈ s', x ∈ (algebraicClosure (Subfield.closure (s' : Set ℂ)) ℂ).toSubfield := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure hx⟩ : Subfield.closure (s' : Set ℂ)))
    refine ⟨_, GrowthBounds.hasModularRealizations.is_alg_closed_algebraic_closure_subfield _, Set.countable_coe_iff.1 (GrowthBounds.hasModularRealizations.countable_algebraic_closure_subfield _),
      Subfield.closure_le.2 fun x hx => le x (Finset.mem_union_left _ hx), fun c m => ?_⟩
    by_cases h : (P c).coeff m = 0
    · rw [h]; exact zero_mem _
    · exact le _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, coeff_mem_coeffs m h⟩))
  have sub : ∀ p ∈ W, F.pointClosureOver Y θ K p ⊆ W := fun p hp τ hτ => s2.ge ⟨hτ.1, fun f hf => hτ.2 f
    (by obtain ⟨n, Q, b1, b2, hProp⟩ := s1 hf; exact ⟨n, Q, b1, fun m => a1 (b2 m), hProp⟩) ((s2.le hp).2 f hf)⟩
  obtain ⟨q, hq, hg⟩ := (fx.binaryTag _ _ _ _ _ normExponent).1 W K hW hCountable
  have hDegOk := (hg hq).1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (normExponent.ne q hDegOk)
  obtain ⟨r1, r2⟩ := ((fx.binaryTag _ _ _ _ _ normExponent).2 logDetDefect K hK q hDegOk).2 c₀ hc
  rw [(sub q hq).antisymm hg] at r1 r2
  obtain ⟨j, hj⟩ := (r2 _).1 hw.ge
  obtain ⟨T, hT, hχ⟩ := normExponent.ratIndicator q hDegOk
  have hProdNe9 : ∏ i ∈ T, F.embed2 θ c₀ q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 hχ i hi) hc
  choose P' cartanForm_map_one complement_mul_add theta_structure_properties using fun c => lift K (a2 c) (k2 c)
  obtain ⟨isGood, b1, b2⟩ := exists_specialization_outside_finite_set ext hj he (fun c => ⟨_, k1_2 (Fin.cons c (Fin.cons c₀ j)), _, cartanForm_map_one _, fun h => p2 _ (complement_mul_add _ h), by
    have := aeval_smul_of_isHomogeneous (cartanForm_map_one (Fin.cons c (Fin.cons c₀ j))) (θ q c₀)⁻¹ (θ q ∘ Fin.cons c (Fin.cons c₀ j))
    rw [theta_structure_properties _ (θ q ∘ _), transpose_mul_killingForm_comm _ q hq, mul_zero] at this
    rw [← this]; congr 2; funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    exacts [div_eq_inv_mul _ _, (inv_mul_cancel₀ hc).symm, div_eq_inv_mul _ _]⟩) hProdNe9
  refine ⟨c₀, j 0, isGood, b1, fun t => ⟨⟨q, hq, fun h => ?_⟩, fun ht => ?_⟩⟩
  · refine hj.transcendental 0 ?_
    rw [show (F.embed2 θ c₀ q ∘ j) 0 = algebraMap K ℂ t from by rw [map_natCast]; exact (div_eq_iff hc).2 h]
    exact isAlgebraic_algebraMap _
  obtain ⟨x, x0, x1, scaled_C_zero_add_beta_le_C_zero_aux, hx⟩ := b2 t ht
  obtain ⟨k1_2, k2⟩ := (fx.hAnticommutators _ _ _ _ _ normExponent).2 c₀
  obtain ⟨p, hp, p0, p1⟩ := (k2 (F.hSegment θ c₀ W) (vanishingIdeal_anti_mono (Set.image_mono fun τ h => ⟨(hg h.1).1, h.2⟩))).1
    x (by
      rw [r1, F.definingIdealOver, zeroLocus_span]
      rintro Q ⟨b1, b2⟩
      obtain ⟨Q', rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ)).2
        (show (Q.coeffs : Set ℂ) ⊆ _ from fun r hr => by
          obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hr; exact ⟨⟨_, b1 m⟩, rfl⟩)
      rw [aeval_map_algebraMap]; exact hx Q' (by rwa [eval_map, ← aeval_def] at b2)) ⟨T, hT, x0⟩
  rw [(k1_2 W hW ⟨q, hq, hc⟩).2.1] at hp
  obtain ⟨l1, hWeighted⟩ := (fx.binaryTag _ _ _ _ _ normExponent).2 logDetDefect K hK p (hg hp).1
  refine ⟨_, l1, ((hWeighted c₀ p0).2 w).2 ⟨j ∘ Fin.succ, ?_⟩, fun τ hτ => ⟨sub p hp hτ, ?_⟩, p, ⟨(hg hp).1, fun _ _ h => h⟩, p0⟩
  · rw [p1, scaled_C_zero_add_beta_le_C_zero_aux]; exact hj.comp _ (Fin.succ_injective _)
  · have := hτ.2 _ ⟨1, X (j 0) - C (t : ℂ) * X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _), fun m => by
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine K.sub_mem ?_ (K.mul_mem (natCast_mem K t) ?_) <;> split_ifs
      all_goals first | exact K.one_mem | exact K.zero_mem, rfl⟩ (by
        have : θ p (j 0) / θ p c₀ = t := (congrFun p1 _).trans x1
        simpa [sub_eq_zero] using (div_eq_iff p0).1 this)
    simpa [sub_eq_zero] using this

end ZilberPink3.A
