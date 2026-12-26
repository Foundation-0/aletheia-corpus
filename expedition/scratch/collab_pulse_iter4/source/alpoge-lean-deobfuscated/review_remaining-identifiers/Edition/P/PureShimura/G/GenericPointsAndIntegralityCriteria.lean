/- Reading edition
Defines generic points of a set over algebraic numbers, relates them to defining ideals
and zero loci, and proves divisibility and integrality criteria from polynomial growth
bounds on evaluations.
-/

import P.PureShimura.W.WeightedConeRingAndIntegralClosure
import P.PureShimura.A.AlgebraicDegreeTransitivity
import P.Siegel.D.DefiningIdealFieldDescent
import P.AdditionalResults.G.GenericExtensionOfRingHomomorphisms
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.V
open MvPolynomial W W.Closure4 A Topology
open Filter hiding map
open Siegel2.F (AlgNumbers definingIdealOver)

variable {A κ τ : Type}
def zeroLocus4 (Y : Set A) (ω : A → κ → ℂ) (y : A) : Prop :=
  y ∈ Y ∧ ∀ R : MvPolynomial κ AlgNumbers, aeval (ω y) R = 0 → ∀ x ∈ Y, aeval (ω x) R = 0
theorem clear {K : Type} [CommRing K] [Algebra K ℂ] (g : MvPolynomial κ K) (p : τ → MvPolynomial κ K) (k : τ → ℕ)
    (R : MvPolynomial τ K) : ∃ (N : ℕ) (R' : MvPolynomial κ K), ∀ x : κ → ℂ, aeval x g ≠ 0 →
      aeval x R' = aeval x g ^ N * aeval (fun o => aeval x (p o) / aeval x g ^ k o) R := by
  induction R using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, fun x _ => by simp⟩
  | add a b ha hb =>
    obtain ⟨N, a', ha⟩ := ha
    obtain ⟨N', b', hb⟩ := hb
    exact ⟨N + N', g ^ N' * a' + g ^ N * b', fun x h => by simp only [map_add, map_mul, map_pow, ha x h, hb x h]; ring⟩
  | mul_X a o ha =>
    obtain ⟨N, a', ha⟩ := ha
    exact ⟨N + k o, a' * p o, fun x h => by simp only [map_mul, aeval_X, ha x h]; field_simp; ring⟩
variable {Y : Set A} {ω : A → κ → ℂ} {y y' : A}
theorem zeroLocus4.isBetweenAt_of_affine (h : zeroLocus4 Y ω y) (g : MvPolynomial κ AlgNumbers) (p : τ → MvPolynomial κ AlgNumbers) (k : τ → ℕ) (h0 : aeval (ω y) g ≠ 0)
    {Y' : Set A} {ω' : A → τ → ℂ} (hy : y ∈ Y') (h1 : ∀ x ∈ Y', x ∈ Y ∧ aeval (ω x) g ≠ 0 ∧
      ∀ o, ω' x o = aeval (ω x) (p o) / aeval (ω x) g ^ k o) : zeroLocus4 Y' ω' y := by
  refine ⟨hy, fun R hR x hx => ?_⟩
  obtain ⟨N, R', e⟩ := clear g p k R
  have h2 := h.2 R' (by rw [e _ h0, ← funext (h1 y hy).2.2, hR, mul_zero]) x (h1 x hx).1
  rw [e _ (h1 x hx).2.1, ← funext (h1 x hx).2.2] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (h1 x hx).2.1)
theorem zeroLocus4.isAut_unipotent_real [Countable κ] (h : zeroLocus4 Y ω y) (h' : zeroLocus4 Y ω y') : ∃ φ : ℂ ≃+* ℂ, (∀ c ∈ AlgNumbers, φ c = c) ∧ ∀ o, φ (ω y o) = ω y' o := by
  let f := (aeval (ω y) : MvPolynomial κ AlgNumbers →ₐ[AlgNumbers] ℂ).toRingHom
  have := RingHom.ker_isPrime f
  have := liftData7.countable4
  have := liftData7.countable_mvPolynomial2 κ AlgNumbers
  have : Countable (MvPolynomial κ AlgNumbers ⧸ RingHom.ker f) := Ideal.Quotient.mk_surjective.countable
  obtain ⟨φ, hφ⟩ := liftData7.exists_extend_embedding Siegel2.F.complex_extensions_and_independence (RingHom.kerLift f) (Ideal.Quotient.lift _ (aeval (ω y')).toRingHom
    fun R hR => h.2 R hR _ h'.1) f.kerLift_injective (RingHom.lift_injective_of_ker_le_ideal _ _ fun R hR => h'.2 R hR _ h.1)
  have e : ∀ R : MvPolynomial κ AlgNumbers, φ (aeval (ω y) R) = aeval (ω y') R := fun R => hφ (Ideal.Quotient.mk _ R)
  exact ⟨φ, fun c hc => by have := e (C ⟨c, hc⟩); rwa [aeval_C, aeval_C] at this, fun o => by simpa using e (X o)⟩
theorem map_subtype_mem_defining_ideal {x : κ → ℂ} {R : MvPolynomial κ AlgNumbers} (h : aeval x R = 0) : map AlgNumbers.subtype R ∈ definingIdealOver AlgNumbers x := by
  exact Ideal.subset_span ⟨fun μ => by rw [coeff_map]; exact (_ : AlgNumbers).2, (eval_map _ _ _).trans h⟩
theorem mem_zero_locus_defining_ideal_iff {x v : κ → ℂ} : v ∈ zeroLocus ℂ (definingIdealOver AlgNumbers x) ↔ ∀ R : MvPolynomial κ AlgNumbers, aeval x R = 0 → aeval v R = 0 := by
  refine ⟨fun h R hR => (eval_map _ _ _).symm.trans (h _ (map_subtype_mem_defining_ideal hR)), fun h P hP => ?_⟩
  refine (Ideal.span_le (I := RingHom.ker (eval v))).2 ?_ hP
  rintro P ⟨a, b⟩
  obtain ⟨R, rfl⟩ : ∃ R, map AlgNumbers.subtype R = P := liftData7.lift AlgNumbers.toSubring P a
  exact (eval_map _ _ _).trans (h R ((eval_map _ _ _).symm.trans b))
theorem vanishingIdeal_isPrime3 [Fintype κ] (x : κ → ℂ) : (definingIdealOver AlgNumbers x).IsPrime := by
  exact (Siegel2.F.defining_ideal_field_descent κ AlgNumbers x).1 (IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ))
theorem mem_iff_vanishes_on_zeroLocus [Fintype κ] {x : κ → ℂ} {P : MvPolynomial κ ℂ} : P ∈ definingIdealOver AlgNumbers x ↔ ∀ v ∈ zeroLocus ℂ (definingIdealOver AlgNumbers x), eval v P = 0 := by
  have := vanishingIdeal_isPrime3 x
  conv_lhs => rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (definingIdealOver AlgNumbers x)]
  exact mem_vanishingIdeal_iff
theorem dual_apply_sum_mul_eval {x : κ → ℂ} {P : MvPolynomial κ ℂ} (h : P ∈ definingIdealOver AlgNumbers x) (π : ℂ →ₗ[AlgNumbers] AlgNumbers) :
    ∃ R : MvPolynomial κ AlgNumbers, (∀ μ, R.coeff μ = π (P.coeff μ)) ∧ aeval x R = 0 := by
  have h1 : ∀ a : MvPolynomial κ ℂ, ∃ R : MvPolynomial κ AlgNumbers, (∀ μ, R.coeff μ = π ((a * P).coeff μ)) ∧ aeval x R = 0 := by
    induction h using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨R, rfl⟩ : ∃ R, map AlgNumbers.subtype R = P := liftData7.lift AlgNumbers.toSubring P hP.1
      intro a
      induction a using MvPolynomial.induction_on' with
      | monomial ν c =>
        refine ⟨C (π c) * (monomial ν 1 * R), fun μ => ?_, by
          rw [map_mul, map_mul, show aeval x R = 0 from (eval_map _ _ _).symm.trans hP.2]; simp⟩
        rw [show monomial ν c * map AlgNumbers.subtype R = C c * map AlgNumbers.subtype (monomial ν 1 * R) by
          rw [map_mul, map_monomial, map_one, ← mul_assoc, C_mul_monomial, mul_one], coeff_C_mul, coeff_C_mul, coeff_map,
          mul_comm, mul_comm c]
        exact (π.map_smul _ c).symm
      | add a b ha hb =>
        obtain ⟨R, a1, a2⟩ := ha
        obtain ⟨R', b1, b2⟩ := hb
        exact ⟨R + R', fun μ => by simp [add_mul, a1, b1], by rw [map_add, a2, b2, add_zero]⟩
    | zero => exact fun a => ⟨0, by simp, map_zero _⟩
    | add P P' _ _ h h' =>
      intro a
      obtain ⟨R, a1, a2⟩ := h a
      obtain ⟨R', b1, b2⟩ := h' a
      exact ⟨R + R', fun μ => by simp [mul_add, a1, b1], by rw [map_add, a2, b2, add_zero]⟩
    | smul b P _ h => exact fun a => by simpa only [smul_eq_mul, mul_assoc] using h (a * b)
  simpa using h1 1
theorem desc' {x : κ → ℂ} {g : τ → κ} {F : MvPolynomial τ ℂ} (h : rename g F ∈ definingIdealOver AlgNumbers x) [Fintype κ] [Fintype τ]
    (μ₀ : τ →₀ ℕ) (h0 : F.coeff μ₀ ≠ 0) (hg : Function.Injective g) :
    ∃ R : MvPolynomial τ AlgNumbers, R.support ⊆ F.support ∧ R.coeff μ₀ = 1 ∧ aeval (x ∘ g) R = 0 := by
  classical
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one AlgNumbers h0
  obtain ⟨R, r1, r2⟩ := dual_apply_sum_mul_eval h π
  refine ⟨∑ μ ∈ F.support, monomial μ (π (F.coeff μ)), fun μ hμ => by_contra fun hn => mem_support_iff.1 hμ (by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', if_neg hn]), by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', if_pos (mem_support_iff.2 h0), hπ], ?_⟩
  rw [← aeval_rename, ← r2]
  refine congrArg _ (MvPolynomial.ext _ _ fun ν => ?_)
  rw [r1]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, rename_monomial, coeff_sum, coeff_monomial, apply_ite π, map_zero]
theorem zeroLocus4.mem_vanishingIdeal_of_vanish [Fintype κ] (h : zeroLocus4 Y ω y) (j : τ → κ) (hi : ∀ F : MvPolynomial τ ℂ, (∀ x ∈ Y, eval (ω x ∘ j) F = 0) → F = 0)
    (ha : ∀ o, ∃ R : Polynomial (MvPolynomial τ AlgNumbers), R ≠ 0 ∧ R.eval₂ (eval₂Hom AlgNumbers.subtype (ω y ∘ j)) (ω y o) = 0)
    (P : MvPolynomial κ ℂ) (hP : ∀ x ∈ Y, eval (ω x) P = 0) : P ∈ definingIdealOver AlgNumbers (ω y) := by
  have := vanishingIdeal_isPrime3 (ω y)
  let I := vanishingIdeal ℂ (ω '' Y)
  have le : definingIdealOver AlgNumbers (ω y) ≤ I := fun Q hQ => by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_zero_locus_defining_ideal_iff.2 (fun R hR => h.2 R hR x hx) Q hQ
  let f := (Ideal.Quotient.mk (definingIdealOver AlgNumbers (ω y))).comp (rename j : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom
  let _ := f.toAlgebra
  have al : ∀ Q, IsAlgebraic (MvPolynomial τ ℂ) (Ideal.Quotient.mk (definingIdealOver AlgNumbers (ω y)) Q) := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C r => exact rename_C j r ▸ isAlgebraic_algebraMap (C r)
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | mul_X a o h1 =>
      obtain ⟨R, hR2, r1⟩ := ha o
      rw [map_mul]
      refine h1.mul ⟨R.map (map AlgNumbers.subtype), (Polynomial.map_ne_zero_iff (map_injective _ AlgNumbers.subtype.injective)).2 hR2, ?_⟩
      have h2 := Ideal.Quotient.eq_zero_iff_mem.2 (map_subtype_mem_defining_ideal (x := ω y) (R := R.eval₂ (rename j).toRingHom (X o)) (by
        refine (Polynomial.hom_eval₂ _ _ (aeval (ω y) : MvPolynomial κ AlgNumbers →ₐ[AlgNumbers] ℂ).toRingHom _).trans (Eq.trans ?_ r1)
        exact congrArg₂ (fun φ t => R.eval₂ φ t) (RingHom.ext fun q => aeval_rename _ _ q) (aeval_X _ _)))
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, map_X] at h2
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      refine Eq.trans ?_ h2
      exact congrArg (fun φ => R.eval₂ φ _) (RingHom.ext fun q => congrArg (Ideal.Quotient.mk _) (map_rename _ _ q).symm)
  by_contra hn
  refine Ideal.under_ne_bot_of_algebraic_mem (I := I.map (Ideal.Quotient.mk _)) (mt Ideal.Quotient.eq_zero_iff_mem.1 hn)
    (Ideal.mem_map_of_mem _ (by rintro _ ⟨x, hx, rfl⟩; exact hP x hx)) (al P) (eq_bot_iff.2 fun F hF => hi F fun x hx => ?_)
  rw [← eval_rename]
  exact (Ideal.mem_quotient_iff_mem le).1 hF _ ⟨x, hx, rfl⟩

theorem derivation_kernel_of_local_constancy [Fintype τ] (d : MvPolynomial τ ℂ) (d0 : d ≠ 0) (x : τ → ℂ) : ∃ᶠ y in 𝓝 x, eval y d ≠ 0 := by
  intro h
  have a : AnalyticOnNhd ℂ (fun y => eval y d) Set.univ := AnalyticOnNhd.eval_mvPolynomial d
  exact d0 (MvPolynomial.funext fun y => (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x)
    (h.mono fun _ h => not_not.1 h) (Set.mem_univ y)).trans (map_zero _).symm)
theorem dvd_of_locally_bounded_ratio [Fintype τ] {c q d : MvPolynomial τ ℂ} (q0 : q ≠ 0) (d0 : d ≠ 0)
    (h : ∀ x, ∃ C, ∀ᶠ y in 𝓝 x, eval y d ≠ 0 → ‖eval y c‖ ≤ C * ‖eval y q‖) : q ∣ c := by
  obtain ⟨q, c, g, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors q q0 c
  have h1 : c ∈ (Ideal.span {q}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    obtain ⟨C, hC⟩ := h x
    have h2 := (isClosed_le c.continuous_eval.norm (continuous_const.mul q.continuous_eval.norm)).mem_of_frequently_of_tendsto
      (((derivation_kernel_of_local_constancy _ (mul_ne_zero d0 (left_ne_zero_of_mul q0)) x).and_eventually hC).mono fun y ⟨a, b⟩ => by
        rw [map_mul, mul_ne_zero_iff] at a
        have := b a.1
        rw [map_mul, map_mul, norm_mul, norm_mul, mul_left_comm] at this
        exact le_of_mul_le_mul_left this (norm_pos_iff.2 a.2)) tendsto_id
    have h3 : eval x q = 0 := hx q (Ideal.mem_span_singleton_self q)
    simpa [h3] using h2
  obtain ⟨n, hn⟩ := h1
  exact mul_dvd_mul_left g ((r.pow_right (n := n)).isUnit_of_dvd (Ideal.mem_span_singleton.1 hn)).dvd
theorem dvd_map_sub [Fintype τ] {c q p : MvPolynomial τ ℂ} (q0 : q ≠ 0) (p0 : p ≠ 0) (h : ∀ N₀, ∃ N ≥ N₀, q ^ N ∣ c ^ N * p) : q ∣ c := by
  obtain ⟨q, c, g, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors q q0 c
  refine mul_dvd_mul_left g (IsUnit.dvd (by_contra fun hn => ?_))
  obtain ⟨N₀, h0⟩ := FiniteMultiplicity.of_not_isUnit hn p0
  obtain ⟨N, n1, hDvd⟩ := h (N₀ + 1)
  rw [mul_pow, mul_pow, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ (left_ne_zero_of_mul q0))] at hDvd
  exact h0 ((pow_dvd_pow q n1).trans (r.pow.dvd_of_dvd_mul_left hDvd))
theorem boundedStepPoints [Fintype τ] (P : Polynomial (MvPolynomial τ ℂ)) (hP : P.Monic) (x : τ → ℂ) :
    ∃ C, ∀ᶠ y in 𝓝 x, ∀ t, P.eval₂ (eval y) t = 0 → ‖t‖ ≤ C := by
  have hc : Continuous fun y => ∑ m ∈ Finset.range P.natDegree, ‖eval y (P.coeff m)‖ :=
    continuous_finsetSum _ fun m _ => (P.coeff m).continuous_eval.norm
  have h0 : 0 ≤ ∑ m ∈ Finset.range P.natDegree, ‖eval x (P.coeff m)‖ := by positivity
  refine ⟨_, (hc.continuousAt.eventually_lt continuousAt_const (lt_add_one _)).mono fun y hy t ht => estimates6.exists_root_of_pow_eq
    (Finset.range P.natDegree) id (fun m => eval y (P.coeff m)) P.natDegree _ t (h0.trans (lt_add_one _).le)
    (fun m hm => Finset.mem_range.1 hm) (fun m hm => ((Finset.single_le_sum (f := fun m => ‖eval y (P.coeff m)‖)
      (fun _ _ => norm_nonneg _) hm).trans hy.le).trans (le_self_pow₀ (by linarith)
        (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hm)))) ?_⟩
  rwa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, add_comm] at ht

theorem isIntegral_of_norm_growth {𝔄 Λ : Type} [CommRing 𝔄] [IsDomain 𝔄] [Fintype τ] [Fintype Λ] [Algebra (MvPolynomial τ ℂ) 𝔄]
    [Algebra.FiniteType (MvPolynomial τ ℂ) 𝔄] [FaithfulSMul (MvPolynomial τ ℂ) 𝔄] [Algebra.IsAlgebraic (MvPolynomial τ ℂ) 𝔄]
    (a p h : 𝔄) (p0 : p ≠ 0) (b : Λ → 𝔄) (hb : ∀ i, IsIntegral (MvPolynomial τ ℂ) (b i)) (H : ∀ N₀, ∃ N ≥ N₀, ∀ R : ℝ, ∃ K ≥ 0,
      ∀ χ : 𝔄 →+* ℂ, (∀ r, χ (algebraMap (MvPolynomial τ ℂ) 𝔄 (C r)) = r) → χ p ≠ 0 → (∀ i, ‖χ (b i)‖ ≤ R) →
        ‖χ a‖ ^ N * ‖χ p‖ ≤ K * ‖χ h‖) : IsIntegral (MvPolynomial τ ℂ) a := by
  classical
  obtain ⟨c₀, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial τ ℂ) p0
    (Ideal.mem_span_singleton_self p) (Algebra.IsAlgebraic.isAlgebraic p))
  obtain ⟨p', hp'⟩ : p ∣ algebraMap _ 𝔄 c₀ := Ideal.mem_span_singleton.1 c1
  obtain ⟨q, q0, hq⟩ := Algebra.IsAlgebraic.exists_integral_multiples (MvPolynomial τ ℂ) ({a, h * p'} : Finset 𝔄)
  have ia := hq a (by simp)
  obtain ⟨G, g1, g2⟩ := hq (h * p') (by simp)
  choose B b1 b2 using hb
  set P := minpoly (MvPolynomial τ ℂ) (q • a)
  have m : P.Monic := minpoly.monic ia
  obtain ⟨d, d0, hd⟩ : ∃ d : MvPolynomial τ ℂ, d ≠ 0 ∧ ∀ x, eval x d ≠ 0 → ∀ t, P.eval₂ (eval x) t = 0 →
      ∃ χ : 𝔄 →+* ℂ, χ p ≠ 0 ∧ χ.comp (algebraMap _ 𝔄) = eval x ∧ χ (q • a) = t := by
    let S := Algebra.adjoin (MvPolynomial τ ℂ) {q • a}
    have : Algebra.FiniteType S 𝔄 := Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial τ ℂ) S 𝔄
    obtain ⟨D, hDSpec, hD⟩ := Siegel2.F.generic_extension_of_finite_type S 𝔄 Subtype.val_injective p p0
    obtain ⟨d, d1, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial τ ℂ) hDSpec
      (Ideal.mem_span_singleton_self D) ((isAlgebraic_algHom_iff S.val Subtype.val_injective).1
        (Algebra.IsAlgebraic.isAlgebraic _)))
    refine ⟨d, d0, fun x hx t ht => ?_⟩
    let φ : S →+* ℂ := (AdjoinRoot.lift (eval x) t ht).comp (minpoly.equivAdjoin ia).symm.toRingEquiv.toRingHom
    have e1 : ∀ r, φ (algebraMap _ S r) = eval x r := fun r =>
      (congrArg (AdjoinRoot.lift (eval x) t ht) ((minpoly.equivAdjoin ia).symm.commutes r)).trans (AdjoinRoot.lift_of ht)
    obtain ⟨χ, h1, h2⟩ := hD ℂ φ (ne_zero_of_dvd_ne_zero ((e1 d).trans_ne hx) (map_dvd φ (Ideal.mem_span_singleton.1 d1)))
    refine ⟨χ, h1, RingHom.ext fun r => (h2 (algebraMap _ S r)).trans (e1 r), ?_⟩
    refine Eq.trans ?_ ((h2 (minpoly.equivAdjoin ia (AdjoinRoot.root P))).trans ((congrArg (AdjoinRoot.lift (eval x) t ht)
      ((minpoly.equivAdjoin ia).symm_apply_apply _)).trans (AdjoinRoot.lift_root ht)))
    simp [AdjoinRoot.Minpoly.toAdjoin, P]
  have hCoeffDvd : ∀ k, q ^ (P.natDegree - k) ∣ P.coeff k := fun k => by
    refine dvd_map_sub (pow_ne_zero _ q0) (pow_ne_zero (P.natDegree - k) (mul_ne_zero c0 q0)) fun N₀ => ?_
    obtain ⟨N, n1, hN⟩ := H N₀
    refine ⟨N, n1, dvd_of_locally_bounded_ratio (pow_ne_zero _ (pow_ne_zero _ q0)) d0 fun x => ?_⟩
    choose R hR using fun i => boundedStepPoints (B i) (b1 i) x
    obtain ⟨R', hR'⟩ := boundedStepPoints G g1 x
    obtain ⟨C, C0, hC⟩ := hN ‖R‖
    refine ⟨(C * R') ^ (P.natDegree - k) * (P.natDegree.choose k : ℝ) ^ N, ?_⟩
    filter_upwards [eventually_all.2 hR, hR'] with y hBoundR4 y2 hRoot23
    obtain ⟨t, t1, t2⟩ := (P.map (eval y)).roots.toFinset.exists_max_image (fun t => ‖t‖) (by
      rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, m.natDegree_map]
      exact minpoly.natDegree_pos ia)
    have h1 := Polynomial.coeff_le_of_roots_le k m (IsAlgClosed.splits _) fun z hz => t2 z (Multiset.mem_toFinset.2 hz)
    obtain ⟨χ, x1, hChi, rfl⟩ := hd y hRoot23 t ((Polynomial.eval_map _ _).symm.trans
      (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 t1)))
    have hChiAlg : ∀ r, χ (algebraMap _ 𝔄 r) = eval y r := DFunLike.congr_fun hChi
    have hEvalZero : ∀ (F : Polynomial (MvPolynomial τ ℂ)) v, F.eval₂ (algebraMap _ 𝔄) v = 0 → F.eval₂ (eval y) (χ v) = 0 := fun F v e => by
      rw [← hChi, ← Polynomial.hom_eval₂, e, map_zero]
    have h2 := hC χ (fun r => (hChiAlg _).trans (eval_C r)) x1 fun i =>
      (hBoundR4 i _ (hEvalZero _ _ (b2 i))).trans ((le_abs_self _).trans (norm_le_pi_norm R i))
    have h3 := y2 _ (hEvalZero _ _ g2)
    simp only [Algebra.smul_def, map_mul, hChiAlg, norm_mul, Polynomial.coeff_map] at h1 h3
    have h4 : ‖χ a‖ ^ N * (‖eval y c₀‖ * ‖eval y q‖) ≤ C * R' := by
      rw [← hChiAlg c₀, hp', map_mul, norm_mul]
      calc _ = ‖χ a‖ ^ N * ‖χ p‖ * (‖eval y q‖ * ‖χ p'‖) := by ring
        _ ≤ C * ‖χ h‖ * (‖eval y q‖ * ‖χ p'‖) := by gcongr
        _ = C * (‖eval y q‖ * (‖χ h‖ * ‖χ p'‖)) := by ring
        _ ≤ _ := by gcongr
    simp only [map_mul, map_pow, norm_mul, norm_pow]
    generalize P.natDegree - k = j at h1
    calc _ ≤ ((‖eval y q‖ * ‖χ a‖) ^ j * (P.natDegree.choose k : ℝ)) ^ N * (‖eval y c₀‖ * ‖eval y q‖) ^ j := by gcongr
      _ = (‖χ a‖ ^ N * (‖eval y c₀‖ * ‖eval y q‖)) ^ j * (P.natDegree.choose k : ℝ) ^ N * (‖eval y q‖ ^ j) ^ N := by ring
      _ ≤ _ := by gcongr
  choose e he using hCoeffDvd
  refine ⟨Polynomial.X ^ P.natDegree + ∑ k : Fin P.natDegree, Polynomial.C (e k) * Polynomial.X ^ (k : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), mul_left_cancel₀ (pow_ne_zero P.natDegree
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ 𝔄)).2 q0)) ?_⟩
  have h1 : Polynomial.aeval (q • a) P = 0 := minpoly.aeval (MvPolynomial τ ℂ) (q • a)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul,
    Finset.sum_range, add_comm] at h1
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    mul_add, Finset.mul_sum, mul_zero]
  refine Eq.trans (congrArg₂ _ ((mul_pow _ _ _).symm.trans (congrArg (· ^ _) (Algebra.smul_def q a).symm))
    (Finset.sum_congr rfl fun k _ => ?_)) h1
  show _ = algebraMap _ 𝔄 (P.coeff k) * _
  rw [he, Algebra.smul_def q a, map_mul, map_pow, ← pow_sub_mul_pow _ k.2.le]
  ring

end PureShimura2.ModelValuationsAndHeights.V
