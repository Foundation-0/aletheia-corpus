/- Reading edition
Produces monic polynomials over rational multivariate polynomials for integral elements,
relates evaluation under a complex embedding to the embedding itself, and derives
integrality of unit-power monomial quotients from analytic growth hypotheses.
-/

import P.PureShimura.A.AnalyticDerivationCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.IsNoetherNormal
open Matrix MvPolynomial Function Filter Topology
open Siegel2.F (AlgNumbers definingIdealOver)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma sector_and_auxiliary_inputs {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := MixedShimura2.K.exists_relation_pderiv_ne_zero4 (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma exists_monic_of_isIntegral_adjoin {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure withinBounds (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ BoxOutputIndex δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ BoxOutputIndex δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  hMax2 : ∀ x' : Fin s → K, (∀ a, x' a ∈ BoxOutputIndex δ L₀ n ∧ x' a ∈ R) → coeffwiseDerivative3 δ x' / coeffwiseDerivative3 δ x ∈ R
lemma wittFamily_of_mem_frameVariable (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ combinedVector fun a : L => j a) : CoordinateFamily y := fun P e =>
  aeval_rat_eq_zero_of_mem h P ((MixedShimura2.Special2.aeval_comp_alg_hom2 j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma ev_embedding_eq_of_mem (j : K →+* ℂ) {a : K} (m : a ∈ generatedSubalgebra L) : ev (fun a : L => j a) a = j a :=
  (MixedShimura2.Special2.aeval_comp_alg_hom2 j.toRatAlgHom _ _).trans (congrArg j (aeval_preimage_eq m))
lemma eval_map_lift_eq_ev (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (aevalPreimage L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma lowerUnit_pow_mul_le (sec : AnalyticCurveStatement) (S : HasLocalProductExpansion δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : BoxOutputIndex δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : IntegralBasisChange (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (smallCols s → κ → ℂ) → smallCols s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, coefficientSpace η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → DerivBounded A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, coefficientSpace η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ definingIdealOver AlgNumbers fun a : L => j a, ∃ y ∈ combinedVector fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ combinedVector (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (lowerUnit y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ lowerUnit y (x₁ a) ≤ B) →
          ‖f y‖ * lowerUnit y (π (J c)) ^ k * lowerUnit y (coeffwiseDerivative3 δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * lowerUnit y (coeffwiseDerivative3 δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, hStepAux5, hg⟩ := sec s L _ _ bas
  choose! β b1 b2 first_index_card_le_two_pow_T using hg
  have exists_injective_family_of_distinct_fibers : ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((b2 y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    sector_and_auxiliary_inputs (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q cartanForm_map_one complement_mul_add using sp
  have hAnalyticFamily := fun q : L => aeval_mem_generated (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (mem_ratAdjoin_of_mem q.2) fun a => mem_ratAdjoin_of_mem (π (I a)).2) (pderiv none (Q q))
  have hCompAnalytic : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ combinedVector (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, b2 y a b, (hCompAnalytic y).continuousAt.eventually (b1 y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.eventuallyEq_nhds_of_unique_germ (by rw [← d1 a']; exact b2 y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (aevalPreimage L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, eval_map_lift_eq_ev, eval_rename, ev_embedding_eq_of_mem j (hAnalyticFamily _)]
    exact mul_ne_zero (mul_ne_zero hStepAux5 h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (complement_mul_add q))
  · have s1 := b1 _ self_mem_frameVariety hStepAux5
    have e0 := exists_injective_family_of_distinct_fibers _ self_mem_frameVariety hStepAux5
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, hOneLeZ2, hTopGram, hRatioBound, hZExtra⟩ := ((not_eventually.1 fun c => hb (first_index_card_le_two_pow_T _ self_mem_frameVariety hStepAux5 b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ self_mem_frameVariety hStepAux5 (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, hTopGram.1, hOneLeZ2, pow_ne_zero _ ?_⟩
    rwa [hRatioBound hTopGram.1, hTopGram.2]
  simp only [map_mul, map_prod, eval_map_lift_eq_ev, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, hGSpec⟩ := g1
  have s1 := b1 y hy g1
  have e0 := exists_injective_family_of_distinct_fibers y hy g1
  obtain ⟨-, hS1Spec, rowSchedule⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (hS1Spec.comp_of_eq (hCompAnalytic y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : IsAnalyticDerivationGerm δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have hEvNeZeroNear : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (analyticAt_ev s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => hEvNeZeroNear _ (hGSpec q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, wittFamily_of_mem_frameVariable j a.2.self_of_nhds.1, fun q hq => S.fderiv_ev_single_eq_ev_deriv hL a.1 (a.2.mono fun z c => ⟨wittFamily_of_mem_frameVariable j c.1, fun a =>
      ((wittFamily_of_mem_frameVariable j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (cartanForm_map_one ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (wittFamily_of_mem_frameVariable j hy).eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => mem_ratAdjoin_of_mem (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => mem_ratAdjoin_of_mem (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B hB2 hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * lowerUnit y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 hX => by
      have := rowSchedule A x a x1 (fun c c1 => (hX _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (wittFamily_of_mem_frameVariable j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le hB2 (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma exists_monic_integral_relation2 (p1 : Siegel2.F.hMulBound6) (hZero5 : TameAnalyticIsRational) (ib : BoundedQuotientIntegralOver) (hLocalInput13 : FieldEnlargementBound) (S : HasLocalProductExpansion δ L₀ w) (hL : BoxOutputIndex δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (hStepAux5 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ definingIdealOver AlgNumbers fun a : L => j a, ∃ y ∈ combinedVector fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ combinedVector fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ combinedVector (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (lowerUnit y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ lowerUnit y (x₁ a) ≤ B) →
        ‖f y‖ * lowerUnit y (u c) ^ k * lowerUnit y (coeffwiseDerivative3 δ x₁) ^ e ≤ C * B ^ e' * lowerUnit y (coeffwiseDerivative3 δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, withinBounds δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * coeffwiseDerivative3 δ (x₁ ·) ^ e * (coeffwiseDerivative3 δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L AlgNumbers fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ BoxOutputIndex δ L₀ (n + 1), q ∈ generatedSubalgebra L := fun q c => mem_ratAdjoin_of_mem (hL c)
  have le : ∀ y ∈ combinedVector fun a : L => j a, ∀ q ∈ L, lowerUnit y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((wittFamily_of_mem_frameVariable j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, exists_injective_family_of_distinct_fibers, hb⟩ := hZero5 L _ g f (e' + a) C pr (not_mem_definingIdeal self_mem_frameVariety hStepAux5) fun y hy g1 => ⟨by
    obtain ⟨x, t, rowSchedule⟩ := (H y hy g1).2
    have V := (wittFamily_of_mem_frameVariable j hy).eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
    have := rowSchedule c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.one2, show lowerUnit y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.derivCoeffs_mem_succ fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // withinBounds δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * coeffwiseDerivative3 δ (t.1.2.2.1 ·) ^ e * (coeffwiseDerivative3 δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.derivCoeffs_mem_succ fun a => mono n.zero_le (t.2.m a).2.1)
  have hSMem := fun t : τ => S.derivCoeffs_mem_succ fun a => (t.2.m a).1
  have hInvMem := fun t : τ => r1 _ (S.inv' _ _ (hSMem t))
  have hMulMem := fun t : τ => mul_mem (pow_mem (mem_ratAdjoin_of_mem (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, hOneLeZ2, z0, r, hRSpec, hz⟩ := hLocalInput13 L τ (fun a => j a) A b (fun t => aevalPreimage L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, b1, f1⟩ := nz b exists_injective_family_of_distinct_fibers
    exact not_mem_definingIdeal hy fun c => f1 (by rw [(hb y hy b1).2, c, zero_div])) exists_injective_family_of_distinct_fibers fun t => by
      obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (aevalPreimage L (G t))) b t.1.1 pr exists_injective_family_of_distinct_fibers fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy b1 hB => by
          obtain ⟨x, hXMem, rowSchedule⟩ := (H y hy (hb y hy b1).1).2
          have V := (wittFamily_of_mem_frameVariable j hy).eigenvalue_integral_of_conj (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, lowerUnit y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((wittFamily_of_mem_frameVariable j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.wronskian_flip_inverse V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (hXMem.1 a).1
          have hBound := hB' _ (t.2.hMax2 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (hXMem.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show lowerUnit y _ = _ from V.mul _ (r1 _ (S.derivCoeffs_mem_succ f1)) _ (hInvMem t)] at hBound
          have hMulBound := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (hXMem.1 a).2]))) (V.nn _)).trans hBound
          rw [map_mul, eval_map_lift_eq_ev, mul_div_right_comm, ← (hb y hy b1).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (hMulMem t) _ (pow_mem (hInvMem t) a), V.mul _ (pow_mem (mem_ratAdjoin_of_mem (u _).2) k) _ (pow_mem (m1 t) e), V.pow (mem_ratAdjoin_of_mem (u _).2),
            V.pow (m1 t), V.pow (hInvMem t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (rowSchedule _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) hMulBound a) (by positivity)⟩
      exact ⟨Q, cartanForm_map_one, fun y hy b1 => by have := complement_mul_add y hy b1; rwa [map_mul, eval_map_lift_eq_ev] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) hOneLeZ2
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), hRSpec, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := exists_monic_of_isIntegral_adjoin this
  refine ⟨Q, cartanForm_map_one, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← complement_mul_add]
  congr 1
  exacts [RingHom.ext fun P => (MixedShimura2.Special2.aeval_comp_alg_hom2 j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (ev_embedding_eq_of_mem j (mul_mem (hMulMem ⟨(R, x, x₁, c), o⟩) (pow_mem (hInvMem ⟨(R, x, x₁, c), o⟩) a))).symm]

end PureShimura2.Z.IsNoetherNormal
