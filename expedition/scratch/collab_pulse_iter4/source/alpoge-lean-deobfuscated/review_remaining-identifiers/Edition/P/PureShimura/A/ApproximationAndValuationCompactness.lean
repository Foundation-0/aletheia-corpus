/- Reading edition
Collects root bounds for monic complex polynomials, perturbation of complex points
avoiding a nonzero polynomial, extension of homomorphisms through integral extensions and
Nullstellensatz-type monomial power relations, assembling them into valuation compactness
bounds.
-/

import Mathlib
import P.PureShimura.I.IsotropicLinesAndTorusEigenvalueInputs
import P.PureShimura.E.EntrywiseMatrixAnalyticity
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors
set_option autoImplicit false
set_option linter.all false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Polynomial

theorem norm_root_le_cauchy_bound {f : ℂ[X]} (hf : f.Monic) {r : ℂ} (hr : f.eval r = 0) :
    ‖r‖ ≤ max 1 (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hc
  set N := f.natDegree with hNSpec
  have hN : N ≠ 0 := by
    intro h0
    have : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    rw [this] at hr; simp at hr
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hr
  have hl : f.coeff N = 1 := hf
  rw [hl, one_mul] at hr
  have key : r ^ N = -∑ i ∈ Finset.range N, f.coeff i * r ^ i := by linear_combination hr
  have hle : ‖r‖ ^ N ≤ (∑ i ∈ Finset.range N, ‖f.coeff i‖) * ‖r‖ ^ (N - 1) := by
    calc ‖r‖ ^ N = ‖r ^ N‖ := (norm_pow _ _).symm
    _ = ‖∑ i ∈ Finset.range N, f.coeff i * r ^ i‖ := by rw [key, norm_neg]
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i * r ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N, ‖f.coeff i‖ * ‖r‖ ^ (N - 1) := by
        apply Finset.sum_le_sum; intro i hi
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)
    _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖r‖ ^ (N - 1) := pow_pos (by linarith) _
  have hs : ‖r‖ ^ N = ‖r‖ * ‖r‖ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
  nlinarith [mul_lt_mul_of_pos_right h2 hpos]

theorem pow_le_norm_prod_sub (t : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (s : Multiset ℂ) (h : ∀ a ∈ s, δ ≤ ‖t - a‖) :
    δ ^ Multiset.card s ≤ ‖(s.map fun a => t - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (by positivity) (norm_nonneg _)

theorem exists_root_near_small_value {f : ℂ[X]} (hf : f.Monic) (t : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖f.eval t‖ < δ ^ f.natDegree) : ∃ r, f.eval r = 0 ∧ ‖t - r‖ < δ := by
  by_contra hc
  push Not at hc
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  have he : f.eval t = (f.roots.map fun a => t - a).prod := by
    conv_lhs => rw [← hp]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _; simp
  have h2 := pow_le_norm_prod_sub t hδ.le f.roots fun a ha => hc a ((mem_roots hf.ne_zero).1 ha)
  rw [← he, IsAlgClosed.card_roots_eq_natDegree] at h2
  linarith

theorem exists_nonvanishing_near {s : ℕ} (G : MvPolynomial (Fin s) ℂ) (hG : G ≠ 0) (a : Fin s → ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ b, dist b a < ε ∧ MvPolynomial.eval b G ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hG
  let f : Fin s → ℕ → ℂ := fun i k => a i + ((ε / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hInj : ∀ i, Function.Injective (f i) := by
    intro i k j hkj
    have h1 : (ε / ((k : ℝ) + 2) : ℝ) = ε / ((j : ℝ) + 2) := by
      have := add_left_cancel hkj
      exact_mod_cast this
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hk.ne' hj.ne'] at h1
    have : (k : ℝ) = j := by nlinarith
    exact_mod_cast this
  refine MvPolynomial.funext_set (fun i => Set.range (f i)) (fun i => Set.infinite_range_of_injective (hInj i)) ?_
  intro x hx
  rw [map_zero]
  apply hc
  rw [dist_pi_lt_iff hε]
  intro i
  obtain ⟨k, hk⟩ := hx i (Set.mem_univ _)
  rw [← hk]
  simp only [f, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  have hKAddTwoPos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [abs_of_pos (div_pos hε hKAddTwoPos), div_lt_iff₀ hKAddTwoPos]
  nlinarith


theorem isTorsionFree_of_injective {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Module.IsTorsionFree R S := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
  infer_instance

theorem quotientLift_injective2 {R : Type} [CommRing R] (I : Ideal R) (f : R →+* ℂ) (hI : ∀ a, f a = 0 ↔ a ∈ I) :
    Function.Injective (Ideal.Quotient.lift I f fun a ha => (hI a).2 ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.lift_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).1 hx)

theorem exists_ringHom_extension_minpoly {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (ξ : A) (ψ : P →+* ℂ) (t : ℂ)
    (ht : (minpoly P ξ).eval₂ ψ t = 0) : ∃ φ : A →+* ℂ, φ.comp (algebraMap P A) = ψ ∧ φ ξ = t := by
  let e : P[X] →ₐ[P] A := Polynomial.aeval ξ
  letI iA : Algebra P[X] A := e.toRingHom.toAlgebra
  haveI : IsScalarTower P P[X] A := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap P A p = e (algebraMap P P[X] p); rw [e.commutes]
  haveI : Algebra.IsIntegral P[X] A := ⟨fun a => (Algebra.IsIntegral.isIntegral (R := P) a).tower_top⟩
  let χ : P[X] →+* ℂ := Polynomial.eval₂RingHom ψ t
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hξ : IsIntegral P ξ := Algebra.IsIntegral.isIntegral ξ
  have hle : Ideal.under P[X] (⊥ : Ideal A) ≤ RingHom.ker χ := by
    intro p hp
    have hp' : Polynomial.aeval ξ p = 0 := by
      have : algebraMap P[X] A p ∈ (⊥ : Ideal A) := hp
      exact (Ideal.mem_bot).1 this
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hξ hp'
    rw [RingHom.mem_ker, map_mul]
    change (minpoly P ξ).eval₂ ψ t * _ = 0
    rw [ht, zero_mul]
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal A) hle
  let R' := P[X] ⧸ Ideal.under P[X] Q
  have hmem : ∀ a, χ a = 0 ↔ a ∈ Ideal.under P[X] Q := fun a => by rw [hQ]; exact RingHom.mem_ker.symm
  let j : R' →+* ℂ := Ideal.Quotient.lift _ χ fun a ha => (hmem a).2 ha
  have hjInj : Function.Injective j := quotientLift_injective2 _ χ hmem
  letI : Algebra R' ℂ := j.toAlgebra
  haveI : (Ideal.under P[X] Q).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain R' := Ideal.Quotient.isDomain _
  haveI : IsDomain (A ⧸ Q) := Ideal.Quotient.isDomain _
  haveI : Module.IsTorsionFree R' ℂ := isTorsionFree_of_injective hjInj
  haveI : Module.IsTorsionFree R' (A ⧸ Q) := isTorsionFree_of_injective Ideal.algebraMap_quotient_injective
  haveI : Algebra.IsAlgebraic R' (A ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : A ⧸ Q →ₐ[R'] ℂ := IsAlgClosed.lift
  have key : ∀ p : P[X], L (Ideal.Quotient.mk Q (algebraMap P[X] A p)) = χ p := fun p => by
    have : Ideal.Quotient.mk Q (algebraMap P[X] A p) = algebraMap R' (A ⧸ Q) (Ideal.Quotient.mk _ p) := rfl
    rw [this, L.commutes]
    rfl
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), ?_, ?_⟩
  · ext p
    have h1 : algebraMap P A p = algebraMap P[X] A (Polynomial.C p) := by
      change _ = e (Polynomial.C p); rw [Polynomial.aeval_C]
    simp only [RingHom.comp_apply]
    rw [h1]
    change L (Ideal.Quotient.mk Q (algebraMap P[X] A (Polynomial.C p))) = ψ p
    rw [key]; simp [χ]
  · have h1 : ξ = algebraMap P[X] A Polynomial.X := by
      change _ = e Polynomial.X; rw [Polynomial.aeval_X]
    change L (Ideal.Quotient.mk Q ξ) = t
    rw [h1, key]; simp [χ]


theorem exists_separating_nat_weights {κ : Type} [Fintype κ] (F : Set (κ → ℂ)) (hF : F.Finite) :
    ∃ c : κ → ℕ, ∀ v ∈ F, ∀ v' ∈ F, ∑ i, (c i : ℂ) * v i = ∑ i, (c i : ℂ) * v' i → v = v' := by
  classical
  let e := Fintype.equivFin κ
  let polyOfCoeffs : (κ → ℂ) → ℂ[X] := fun d => ∑ i, C (d i) * X ^ (e i : ℕ)
  have hPolyNe : ∀ d : κ → ℂ, d ≠ 0 → polyOfCoeffs d ≠ 0 := by
    intro d hd h0
    apply hd; funext i
    have := congrArg (fun q => q.coeff (e i : ℕ)) h0
    simp only [polyOfCoeffs, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; rw [if_neg]; intro h; exact hj (e.injective (Fin.ext h.symm))
    · simp
  let S : Finset ((κ → ℂ) × (κ → ℂ)) := (hF.prod hF).toFinset.filter (fun p => p.1 ≠ p.2)
  let badSet : Set ℕ := ⋃ p ∈ S, {t : ℕ | (polyOfCoeffs (p.1 - p.2)).eval (t : ℂ) = 0}
  have hBadFinite : badSet.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hp' : p.1 - p.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hp).2
    refine (Set.Finite.preimage (Nat.cast_injective.injOn) (polyOfCoeffs (p.1 - p.2)).roots.toFinset.finite_toSet).subset ?_
    intro t ht
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots (hPolyNe _ hp')).2 ht
  obtain ⟨M, hM⟩ := hBadFinite.bddAbove
  have ht : M + 1 ∉ badSet := fun h => by have := hM h; omega
  refine ⟨fun i => (M + 1) ^ (e i : ℕ), fun v hv2 v' hv' h => ?_⟩
  by_contra hNonzero
  apply ht
  simp only [badSet, Set.mem_iUnion]
  refine ⟨(v, v'), ?_, ?_⟩
  · simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_prod]
    exact ⟨⟨hv2, hv'⟩, hNonzero⟩
  · simp only [Set.mem_setOf_eq, polyOfCoeffs, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Pi.sub_apply]
    have h' := h
    push_cast at h'
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h'
    rw [← h']
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

theorem exists_base_multiple {P A : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [CommRing A] [IsDomain A]
    [Algebra P A] [Module.IsTorsionFree P A] [Algebra.IsIntegral P A] (g : A) (hg : g ≠ 0) :
    ∃ g₀ : P, g₀ ≠ 0 ∧ ∃ h : A, algebraMap P A g₀ = g * h := by
  have hi : IsIntegral P g := Algebra.IsIntegral.isIntegral g
  have hm : (minpoly P g).Monic := minpoly.monic hi
  refine ⟨(minpoly P g).coeff 0, ?_, -(aeval g (minpoly P g).divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ := X_dvd_iff.2 h0
    have hAevalZero : aeval g q = 0 := by
      have := minpoly.aeval P g
      rw [hq, map_mul, aeval_X] at this
      exact (mul_eq_zero.1 this).resolve_left hg
    have hd := minpoly.isIntegrallyClosed_dvd hi hAevalZero
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hm.ne_zero hq
    have h1 := natDegree_le_of_dvd hd hQNeZero
    have h2 : (minpoly P g).natDegree = q.natDegree + 1 := by
      rw [hq, natDegree_mul X_ne_zero hQNeZero, natDegree_X]; ring
    omega
  · have h1 := congrArg (aeval g) (divX_mul_X_add (minpoly P g))
    rw [minpoly.aeval] at h1
    simp only [map_add, map_mul, aeval_X, aeval_C] at h1
    linear_combination h1

theorem eval_map_root {P A : Type} [CommRing P] [CommRing A] [Algebra P A] (φ : A →+* ℂ) (x : A) (p : P[X])
    (h : aeval x p = 0) : (p.map (φ.comp (algebraMap P A))).eval (φ x) = 0 := by
  rw [eval_map, ← Polynomial.hom_eval₂, ← aeval_def, h, map_zero]


theorem exists_nearby_hom_nonvanishing {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [IsDomain A] [Algebra K A]
    {κ : Type} [Fintype κ] (z : κ → A) (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (φ₀ : A →ₐ[K] ℂ) (g : A) (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : A →ₐ[K] ℂ, φ g ≠ 0 ∧ ∀ i, ‖φ (z i) - φ₀ (z i)‖ < ε := by
  classical
  have hsurj : Function.Surjective (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A) := by
    intro x
    have : x ∈ Algebra.adjoin K (Set.range z) := hz ▸ Algebra.mem_top
    rw [← MvPolynomial.aeval_range] at this
    exact this
  haveI : Algebra.FiniteType K A := ⟨⟨Finset.univ.image z, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hz]⟩⟩
  obtain ⟨s, algHom, ginj, hAlgHomFinite⟩ := exists_finite_inj_algHom_of_fg K A
  letI : Algebra (MvPolynomial (Fin s) K) A := algHom.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial (Fin s) K) A := IsScalarTower.of_algebraMap_eq fun k => (algHom.commutes k).symm
  haveI : Module.Finite (MvPolynomial (Fin s) K) A := hAlgHomFinite
  haveI : Module.IsTorsionFree (MvPolynomial (Fin s) K) A := isTorsionFree_of_injective ginj
  let ψ : (Fin s → ℂ) → MvPolynomial (Fin s) K →+* ℂ := fun b => MvPolynomial.eval₂Hom (algebraMap K ℂ) b
  have hPsiC : ∀ b (k : K), ψ b (MvPolynomial.C k) = algebraMap K ℂ k := fun b k => MvPolynomial.eval₂Hom_C _ _ _
  have hPsiX : ∀ b (j : Fin s), ψ b (MvPolynomial.X j) = b j := fun b j => MvPolynomial.eval₂Hom_X' _ _ _
  have hcont : ∀ p : MvPolynomial (Fin s) K, Continuous fun b => ψ b p := fun p => by
    have : (fun b => ψ b p) = fun b => MvPolynomial.eval b (MvPolynomial.map (algebraMap K ℂ) p) := by
      funext b; rw [MvPolynomial.eval_map]; rfl
    rw [this]; exact MvPolynomial.continuous_eval _
  have hKA : ∀ k : K, algebraMap K A k = algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.C k) := fun k =>
    IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) A k
  have hcomm : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b →
      ∀ k, φ (algebraMap K A k) = algebraMap K ℂ k := by
    intro b φ hφ k
    rw [hKA, ← RingHom.comp_apply, hφ, hPsiC]
  let toK : ∀ (b : Fin s → ℂ) (φ : A →+* ℂ), φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b → A →ₐ[K] ℂ :=
    fun b φ hφ => AlgHom.mk φ (hcomm b φ hφ)
  let a : Fin s → ℂ := fun j => φ₀ (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
  have hCompEq : φ₀.toRingHom.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, hPsiC, ← hKA]
      exact φ₀.commutes k
    · intro j
      rw [RingHom.comp_apply, hPsiX]
      rfl
  obtain ⟨g₀, hg₀, hgh, hgSpec⟩ := exists_base_multiple (P := MvPolynomial (Fin s) K) g hg
  let F : Set (κ → ℂ) := {v | ∃ φ : A →+* ℂ, φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ a ∧ v = fun i => φ (z i)}
  have hFFinite : F.Finite := by
    refine (Set.Finite.pi (t := fun i => {r : ℂ | ((minpoly (MvPolynomial (Fin s) K) (z i)).map (ψ a)).eval r = 0})
      fun i => ?_).subset ?_
    · exact Polynomial.finite_setOf_isRoot
        ((minpoly.monic (Algebra.IsIntegral.isIntegral (z i))).map (ψ a)).ne_zero
    · rintro v ⟨φ, hφ, rfl⟩ i -
      have := eval_map_root φ (z i) _ (minpoly.aeval (MvPolynomial (Fin s) K) (z i))
      rw [hφ] at this
      exact this
  obtain ⟨c, hc⟩ := exists_separating_nat_weights F hFFinite
  let ξ : A := ∑ i, (c i : A) * z i
  have hMapXi : ∀ φ : A →+* ℂ, φ ξ = ∑ i, (c i : ℂ) * φ (z i) := fun φ => by
    simp only [ξ, map_sum, map_mul, map_natCast]
  have hXiIntegral : IsIntegral (MvPolynomial (Fin s) K) ξ := Algebra.IsIntegral.isIntegral ξ
  let μ := minpoly (MvPolynomial (Fin s) K) ξ
  have hμ : μ.Monic := minpoly.monic hXiIntegral
  set N := μ.natDegree with hN
  let t₀ := φ₀ ξ
  let E : (Fin s → ℂ) → ℂ := fun b => (μ.map (ψ b)).eval t₀
  have hE : Continuous E := by
    have : E = fun b => ∑ i ∈ Finset.range (μ.natDegree + 1), ψ b (μ.coeff i) * t₀ ^ i := by
      funext b; simp only [E, eval_map, eval₂_eq_sum_range]
    rw [this]
    exact continuous_finset_sum _ fun i _ => (hcont _).mul continuous_const
  have hEZero : E a = 0 := by
    have := eval_map_root φ₀.toRingHom ξ μ (minpoly.aeval _ ξ)
    rw [hCompEq] at this
    exact this
  have hApprox44 : ∀ n : ℕ, ∃ b : Fin s → ℂ, ∃ t : ℂ, ∃ φ : A →+* ℂ, dist b a < 1 / ((n : ℝ) + 1) ∧ ψ b g₀ ≠ 0 ∧
      ‖t₀ - t‖ < 1 / ((n : ℝ) + 1) ∧ φ.comp (algebraMap (MvPolynomial (Fin s) K) A) = ψ b ∧ φ ξ = t := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨η, hη, hEClose⟩ := Metric.continuous_iff.1 hE a _ (pow_pos hδ N)
    have hG : MvPolynomial.map (algebraMap K ℂ) g₀ ≠ 0 := fun h0 =>
      hg₀ (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (by rw [h0, map_zero]))
    obtain ⟨b, hb, hbg⟩ := exists_nonvanishing_near _ hG a (lt_min hη hδ)
    have hEvalSmall : ‖(μ.map (ψ b)).eval t₀‖ < (1 / ((n : ℝ) + 1)) ^ (μ.map (ψ b)).natDegree := by
      have := hEClose b (lt_of_lt_of_le hb (min_le_left _ _))
      rw [dist_eq_norm, hEZero, sub_zero] at this
      rwa [hμ.natDegree_map]
    obtain ⟨r, hr, hRootClose⟩ := exists_root_near_small_value (hμ.map (ψ b)) t₀ hδ hEvalSmall
    obtain ⟨φ, hφ, hPhiXi⟩ := exists_ringHom_extension_minpoly ξ (ψ b) r (by rw [← eval_map]; exact hr)
    refine ⟨b, r, φ, lt_of_lt_of_le hb (min_le_right _ _), ?_, hRootClose, hφ, hPhiXi⟩
    rw [MvPolynomial.eval_map] at hbg
    exact hbg
  choose b t φ hb hbg ht hφ hPhiXi using hApprox44
  have hBounded : ∀ i, ∃ C : ℝ, ∀ n, ‖φ n (z i)‖ ≤ C := by
    intro i
    let q := minpoly (MvPolynomial (Fin s) K) (z i)
    have hq : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (z i))
    let B : (Fin s → ℂ) → ℝ := fun b' => ∑ j ∈ Finset.range q.natDegree, ‖ψ b' (q.coeff j)‖
    have hB : Continuous B := continuous_finset_sum _ fun j _ => (hcont _).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hB.continuousOn
    refine ⟨max 1 C, fun n => ?_⟩
    have hr := eval_map_root (φ n) (z i) q (minpoly.aeval _ (z i))
    rw [hφ n] at hr
    have h1 := norm_root_le_cauchy_bound (hq.map (ψ (b n))) hr
    rw [hq.natDegree_map] at h1
    simp only [coeff_map] at h1
    refine h1.trans (max_le_max le_rfl ?_)
    have hm : b n ∈ Metric.closedBall a 1 := by
      rw [Metric.mem_closedBall]
      refine (hb n).le.trans ?_
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have := hC _ hm
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  choose C hC using hBounded
  let R : ℝ := ∑ i, |C i|
  have hR : ∀ n, (fun i => φ n (z i)) ∈ Metric.closedBall (0 : κ → ℂ) R := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    intro i
    exact (hC i n).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨v', -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : κ → ℂ) R).tendsto_subseq hR
  have hInvTendsto2 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have hbl : Filter.Tendsto (fun n => b (σ n)) Filter.atTop (nhds a) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => (hb (σ n)).le) hInvTendsto2)
  have hTendstoT : Filter.Tendsto (fun n => t (σ n)) Filter.atTop (nhds t₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hInvTendsto2)
    rw [dist_comm, dist_eq_norm]; exact (ht (σ n)).le
  have hTendstoZ : ∀ i, Filter.Tendsto (fun n => φ (σ n) (z i)) Filter.atTop (nhds (v' i)) := fun i =>
    ((continuous_apply i).tendsto v').comp hlim
  have hTendstoAeval : ∀ (w : MvPolynomial κ K), Filter.Tendsto (fun n => φ (σ n) (MvPolynomial.aeval z w)) Filter.atTop
      (nhds (MvPolynomial.aeval v' w)) := by
    intro w
    have e1 : ∀ n, φ (σ n) (MvPolynomial.aeval z w) = MvPolynomial.eval (fun i => φ (σ n) (z i))
        (MvPolynomial.map (algebraMap K ℂ) w) := fun n => by
      have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) z (toK (b (σ n)) (φ (σ n)) (hφ (σ n)))) w
      simp only [AlgHom.comp_apply] at this
      rw [MvPolynomial.eval_map]
      exact this.trans rfl
    have e2 : MvPolynomial.aeval v' w = MvPolynomial.eval v' (MvPolynomial.map (algebraMap K ℂ) w) := by
      rw [MvPolynomial.eval_map]; rfl
    simp only [e1, e2]
    exact ((MvPolynomial.continuous_eval _).tendsto v').comp hlim
  have hKerVanish : ∀ w ∈ RingHom.ker (MvPolynomial.aeval z : MvPolynomial κ K →ₐ[K] A),
      (MvPolynomial.aeval v' : MvPolynomial κ K →ₐ[K] ℂ) w = 0 := by
    intro w hw
    rw [RingHom.mem_ker] at hw
    have := hTendstoAeval w
    simp only [hw, map_zero] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let φs : A →ₐ[K] ℂ := (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') hKerVanish).comp e.symm.toAlgHom
  have hPhisAeval : ∀ w, φs (MvPolynomial.aeval z w) = MvPolynomial.aeval v' w := fun w => by
    have : e.symm (MvPolynomial.aeval z w) = Ideal.Quotient.mk _ w := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v') hKerVanish) (e.symm (MvPolynomial.aeval z w)) = _
    rw [this]
    rfl
  have hPhiValues : ∀ i, φs (z i) = v' i := fun i => by
    have := hPhisAeval (MvPolynomial.X i); rwa [MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
  have hVMemF : v' ∈ F := by
    refine ⟨φs.toRingHom, ?_, funext fun i => (hPhiValues i).symm⟩
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply, hPsiC, ← hKA]
      exact φs.commutes k
    · intro j
      rw [RingHom.comp_apply, hPsiX]
      obtain ⟨w, hw⟩ := hsurj (algebraMap (MvPolynomial (Fin s) K) A (MvPolynomial.X j))
      change φs _ = _
      rw [← hw, hPhisAeval]
      have h1 := hTendstoAeval w
      have h2 : (fun n => φ (σ n) (MvPolynomial.aeval z w)) = fun n => b (σ n) j := by
        funext n; rw [hw, ← RingHom.comp_apply, hφ, hPsiX]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (((continuous_apply j).tendsto a).comp hbl)
  have hPhiZeroMemF : (fun i => φ₀ (z i)) ∈ F := ⟨φ₀.toRingHom, hCompEq, rfl⟩
  have hsum : ∑ i, (c i : ℂ) * v' i = ∑ i, (c i : ℂ) * φ₀ (z i) := by
    have h1 : Filter.Tendsto (fun n => φ (σ n) ξ) Filter.atTop (nhds (∑ i, (c i : ℂ) * v' i)) := by
      simp only [hMapXi]
      exact tendsto_finsetSum _ fun i _ => (hTendstoZ i).const_mul _
    have h2 : (fun n => φ (σ n) ξ) = fun n => t (σ n) := funext fun n => hPhiXi _
    rw [h2] at h1
    rw [tendsto_nhds_unique h1 hTendstoT]
    exact hMapXi φ₀.toRingHom
  have hVPrimeEq : v' = fun i => φ₀ (z i) := hc v' hVMemF _ hPhiZeroMemF hsum
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨toK (b (σ n₀)) (φ (σ n₀)) (hφ _), ?_, fun i => ?_⟩
  · intro h0
    apply hbg (σ n₀)
    rw [← hφ (σ n₀), RingHom.comp_apply, hgSpec, map_mul]
    change φ (σ n₀) g * _ = 0
    have : φ (σ n₀) g = 0 := h0
    rw [this, zero_mul]
  · have := hn₀ n₀ le_rfl
    rw [hVPrimeEq] at this
    have h2 := (dist_le_pi_dist (fun i => φ (σ n₀) (z i)) (fun i => φ₀ (z i)) i).trans_lt this
    rw [dist_eq_norm] at h2
    exact h2


theorem exists_pow_mem_ideal_plus_monomials {κ k : Type} [Fintype κ] [Field k] [Algebra k ℂ] (I : Ideal (MvPolynomial κ k))
    (χ : Finset (κ →₀ ℕ))
    (h : ∀ w : κ → ℂ, (∀ p ∈ I, MvPolynomial.aeval w p = 0) →
      (∀ c ∈ χ, MvPolynomial.aeval w (MvPolynomial.monomial c (1 : k)) = 0) → w = 0)
    (i : κ) : ∃ (N : ℕ) (b : (κ →₀ ℕ) → MvPolynomial κ k),
      MvPolynomial.X i ^ N - ∑ c ∈ χ, b c * MvPolynomial.monomial c 1 ∈ I := by
  classical
  let f : χ → MvPolynomial κ k := fun c => MvPolynomial.monomial c.1 1
  let J := I ⊔ Ideal.span (Set.range f)
  have hX : MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus ℂ J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro w hw
    rw [MvPolynomial.mem_zeroLocus_iff] at hw
    have hw0 : w = 0 := h w (fun p hp => by rw [MvPolynomial.aeval_def]; exact hw p (Ideal.mem_sup_left hp))
      (fun c hc => by
        rw [MvPolynomial.aeval_def]
        exact hw _ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨c, hc⟩, rfl⟩)))
    rw [hw0]; simp
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hX
  obtain ⟨N, hN⟩ := hX
  obtain ⟨y, hy, u, hu, hYAddU⟩ := Submodule.mem_sup.1 hN
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  refine ⟨N, fun c => if hc : c ∈ χ then a ⟨c, hc⟩ else 0, ?_⟩
  have : ∑ c ∈ χ, (if hc : c ∈ χ then a ⟨c, hc⟩ else 0) * MvPolynomial.monomial c 1 = u := by
    rw [← ha, ← Finset.sum_coe_sort χ]
    apply Finset.sum_congr rfl
    intro c _
    rw [dif_pos c.2, smul_eq_mul]
  rw [this, ← hYAddU, add_sub_cancel_right]
  exact hy

theorem valuation_intCast_eq_one2 (V : ValuationSubring ℂ) {p : ℕ} (hp : p.Prime) (hV : V.valuation p < 1) (y : ℤ)
    (hy : ¬ (p : ℤ) ∣ y) : V.valuation (y : ℂ) = 1 := by
  have hle : ∀ n : ℤ, V.valuation (n : ℂ) ≤ 1 := fun n => (V.valuation_le_one_iff _).2 (intCast_mem V n)
  refine le_antisymm (hle y) ?_
  by_contra hlt
  push Not at hlt
  have hcop : IsCoprime (p : ℤ) y := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hy
  obtain ⟨u, w, huw⟩ := hcop
  have hp' : V.valuation ((p : ℤ) : ℂ) < 1 := by exact_mod_cast hV
  have : V.valuation ((u * p + w * y : ℤ) : ℂ) < 1 := by
    push_cast
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle u)) (by exact_mod_cast hp')
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle w)) hlt
  rw [huw] at this
  simp at this

theorem algebraic_mem_almost_all_valuations (q : ℂ) (hq : IsAlgebraic ℚ q) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation p < 1 → q ∈ V := by
  have hz : IsAlgebraic ℤ q := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hNotDvd V hV => ?_⟩
  have hyV : V.valuation (y : ℂ) = 1 := valuation_intCast_eq_one2 V hp hV y fun h => hNotDvd (Int.natCast_dvd.1 h)
  have hint : IsIntegral V (y • q) := hyi.tower_top
  have hmem : y • q ∈ V := by
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hr]; exact r.2
  rw [← V.valuation_le_one_iff] at hmem ⊢
  rw [zsmul_eq_mul, map_mul, hyV, one_mul] at hmem
  exact hmem


open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open normProduct (IsBoundedIsogeny Eqv DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt)

theorem ad_cast_eq_map2 (D : Datum2) (v : Vec2 D.n ℤ) :
    ad D.L ℚ (matrixCentralizer v) = (Int.castRingHom ℚ).mapMatrix (ad D.L ℤ v) := by
  ext i j
  simp only [PureShimura2.ad, matrixCentralizer, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Int.cast_id, eq_intCast]
  push_cast
  rfl

theorem nilpotent_count_eq_zero {D : Datum2} {𝔱 : RationalSubspace D.n} (h : isAdaptedTripleBlock D.y₀ 𝔱 ⊤) (c : D.NilpotentConeData) : c.m = 0 := by
  by_contra hm
  let j : Fin c.m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hnil : IsNilpotent (ad D.L ℚ (matrixCentralizer (c.N j))) := by
    refine ⟨3, ?_⟩
    rw [ad_cast_eq_map2, ← map_pow, pow_succ, pow_two, (c.stabilizer_proj_eq_of_cond_indep j j j).2, map_zero]
  have h0 := h.2.2.2 (matrixCentralizer (c.N j)) Submodule.mem_top hnil
  have : c.N j = 0 := funext fun i => by
    have := congrFun h0 i
    simpa [matrixCentralizer] using this
  exact c.ind.ne_zero j this

theorem set_subset_of_count_zero {D : Datum2} (c : D.NilpotentConeData) (h : c.m = 0) : c.set ⊆ c.K := by
  rintro y ⟨t, -, x, hx, hxEq⟩
  haveI : IsEmpty (Fin c.m) := by rw [h]; infer_instance
  have hz : c.coordVal (fun j => Complex.I * t j) = 0 := by simp [Datum2.NilpotentConeData.coordVal]
  rw [hz] at hxEq
  obtain ⟨hSpecLeft, hSpecRight⟩ := hxEq
  have he : D.e2 0 = 1 := by simp [Datum2.e2, PureShimura2.ad]
  rw [he, Matrix.one_mulVec] at hSpecRight
  suffices hSubZero : y - x = 0 by rw [sub_eq_zero] at hSubZero; rw [hSubZero]; exact hx
  have hd : permutationTags y - permutationTags x = permutationTags (y - x) := by funext i; simp [permutationTags]
  rw [hd] at hSpecRight
  have hA : ∀ v : Vec2 D.n ℝ, D.complexAdjoint y *ᵥ permutationTags v = permutationTags (ad D.L ℝ y *ᵥ v) := fun v => PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal y v
  have hTaggedDiff : D.bracket2 y *ᵥ permutationTags (y - x) = -((2:ℂ)⁻¹ • (Complex.I • permutationTags (ad D.L ℝ y *ᵥ (y - x)) +
      permutationTags (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ (y - x))))) := by
    simp only [Datum2.bracket2, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, pow_two,
      ← Matrix.mulVec_mulVec, hA]
  rw [hTaggedDiff] at hSpecRight
  have h1 : ad D.L ℝ y *ᵥ (y - x) = 0 := funext fun i => by
    have := congrArg (fun v => (v i).im) hSpecRight
    simp [permutationTags] at this
    simpa using this
  rw [h1] at hSpecRight
  funext i
  have := congrArg (fun v => (v i).re) hSpecRight
  simp [permutationTags] at this
  first
  | simpa using this.symm
  | simpa using this
  | (simp only [Pi.zero_apply, Pi.sub_apply]; linarith)

theorem continuousOn_growth_family (D : Datum2) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (hSmooth14 : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions) :
    ContinuousOn θ D.X := by
  have hCoCont : ContinuousOn (D.co D.y₀) D.X := fun y hy =>
    (PureShimura2.FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord PureShimura2.L.cayley_param_bijection PureShimura2.L.lie_domain_chart_structure PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem hy).continuousAt.continuousWithinAt
  refine continuousOn_pi.2 fun i => ?_
  obtain ⟨⟨φ, hφ, hPhiEqOn⟩, -⟩ := hSmooth14 i
  exact (hφ.continuousOn.comp hCoCont (Set.mapsTo_image _ _)).congr fun y hy => hPhiEqOn y hy


theorem exists_monomial_nonvanishing_support {D : Datum2} {𝔱 : RationalSubspace D.n} {C : D.ThetaFamilyData} {M : ℕ} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel}
    (hOne7 : One D 𝔱) (hM : 0 < M) (h3 : 3 ∣ M) (hIs : Is o 1 C M m) (w : m.κ → ℂ) (hw0 : w ≠ 0)
    (hwr : ∀ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = 0 → MvPolynomial.aeval w P = 0) :
    ∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0 := by
  classical
  let I := RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] T.R)
  haveI : I.IsPrime := RingHom.ker_isPrime _
  haveI : IsDomain (MvPolynomial m.κ AlgNumbers ⧸ I) := Ideal.Quotient.isDomain I
  let z' : m.κ → MvPolynomial m.κ AlgNumbers ⧸ I := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hAevalMk : ∀ P, MvPolynomial.aeval z' P = Ideal.Quotient.mk I P := fun P => by
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := AlgNumbers) (MvPolynomial.X (σ := m.κ) (R := AlgNumbers))
      (Ideal.Quotient.mkₐ AlgNumbers I)) P
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply] at this
    exact this.symm
  have hz' : Algebra.adjoin AlgNumbers (Set.range z') = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    intro a _
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, hAevalMk P⟩
  have hKerVanish : ∀ P ∈ I, (MvPolynomial.aeval w : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] ℂ) P = 0 := fun P hP => hwr P hP
  let φ₀ : (MvPolynomial m.κ AlgNumbers ⧸ I) →ₐ[AlgNumbers] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval w) hKerVanish
  have hφ₀ : ∀ i, φ₀ (z' i) = w i := fun i => by
    show (MvPolynomial.aeval w) (MvPolynomial.X i) = w i
    exact MvPolynomial.aeval_X _ _
  have hEvAeval : ∀ (x : T.X) (P : MvPolynomial m.κ AlgNumbers), T.ev x (MvPolynomial.aeval m.z P) =
      MvPolynomial.aeval (fun i => T.ev x (m.z i)) P := fun x P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (R := AlgNumbers) m.z (T.ev x)) P
  have hAevalMonomial : ∀ (u : m.κ → ℂ) (c : m.κ →₀ ℕ), MvPolynomial.aeval u (MvPolynomial.monomial c (1 : AlgNumbers)) =
      c.prod fun i k => u i ^ k := fun u c => by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
  obtain ⟨x₀, -⟩ : ∃ x : T.X, o.pr x = D.y₀ := by
    have : D.y₀ ∈ Set.range o.pr := o.im.1 ▸ PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem
    exact this
  obtain ⟨c₀, hPeriodCoeff, hc₀⟩ := ((m.periodPoints2 _).1 ⟨x₀, rfl⟩).1
  let g : MvPolynomial m.κ AlgNumbers ⧸ I := Ideal.Quotient.mk I (MvPolynomial.monomial c₀ 1)
  have hg : g ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.monomial c₀ (1 : AlgNumbers) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h0
    rw [RingHom.mem_ker] at h1
    have h2 := congrArg (T.ev x₀) h1
    rw [map_zero] at h2
    change T.ev x₀ (MvPolynomial.aeval m.z _) = 0 at h2
    rw [hEvAeval, hAevalMonomial] at h2
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hc₀ i hi)) h2
  have hApprox44 : ∀ n : ℕ, ∃ x : T.X, ∀ i, ‖T.ev x (m.z i) - w i‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨φ, hφg, hφ⟩ := exists_nearby_hom_nonvanishing z' hz' φ₀ g hg (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have hPhiMk : ∀ P, φ (Ideal.Quotient.mk I P) = MvPolynomial.aeval (fun i => φ (z' i)) P := fun P => by
      rw [← hAevalMk, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hrel : ∀ P : MvPolynomial m.κ AlgNumbers, MvPolynomial.aeval m.z P = 0 →
        MvPolynomial.aeval (fun i => φ (z' i)) P = 0 := fun P hP => by
      rw [← hPhiMk, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]
    have hc : ∀ i ∈ c₀.support, φ (z' i) ≠ 0 := by
      have : φ g ≠ 0 := hφg
      change φ (Ideal.Quotient.mk I _) ≠ 0 at this
      rw [hPhiMk, hAevalMonomial] at this
      exact fun i hi h => (Finsupp.prod_ne_zero_iff.1 this i hi) (by rw [h, zero_pow (Finsupp.mem_support_iff.1 hi)])
    obtain ⟨x, hx⟩ := (m.periodPoints2 _).2 ⟨⟨c₀, hPeriodCoeff, hc⟩, hrel⟩
    refine ⟨x, fun i => ?_⟩
    have := hφ i
    rw [hφ₀] at this
    rwa [show T.ev x (m.z i) = φ (z' i) from (congrFun hx i).symm]
  choose x hx using hApprox44
  obtain ⟨a, e, hIndexMap2, -, -⟩ := hIs.hVertical
  have hBase := (C.base M hM h3).1
  obtain ⟨𝒞, hCoverAux2, hCoverProp, -⟩ := hBase.low
  let compactUnion := ⋃ c ∈ 𝒞, c.K
  have hUnionCompact : IsCompact compactUnion := hCoverAux2.isCompact_biUnion fun c _ => c.hCompact2.1
  have hKX : compactUnion ⊆ D.X := Set.iUnion₂_subset fun c _ => c.hCompact2.2
  have hOneSmul : ∀ y : Vec2 D.n ℝ, normProduct.translateWitt (1 : Matrix (Fin D.n) (Fin D.n) ℚ) y = y := fun y => by simp [normProduct.translateWitt]
  let coordProduct : (Fin (C.r M) → ℂ) → m.κ → ℂ := fun t i => ∏ j, t (e i j)
  have hVc : Continuous coordProduct := continuous_pi fun i => continuous_finset_prod _ fun j _ => continuous_apply _
  have hrep : ∀ x : T.X, ∃ k ∈ compactUnion, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * coordProduct (C.θ M k) i := by
    intro x
    obtain ⟨s, hs⟩ := hIndexMap2 x
    have hpx : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
    obtain ⟨γ, hγ, c, hc, hcs⟩ := hCoverProp _ hpx
    have hk : act2 γ (o.pr x) ∈ c.K := set_subset_of_count_zero c (nilpotent_count_eq_zero hOne7.2 c) hcs
    have hImgMem : act2 γ (o.pr x) ∈ D.X := c.hCompact2.2 hk
    obtain ⟨l, hlMem, hl⟩ := (hBase.sep _ hpx _ hImgMem).2 ⟨γ, hγ, rfl⟩
    refine ⟨_, Set.mem_biUnion hc hk, s * (l⁻¹) ^ (a + 1), fun i => ?_⟩
    rw [hs i, hOneSmul, hl]
    simp only [coordProduct, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [inv_pow]
    field_simp
  choose k hk s hs using hrep
  obtain ⟨limitPt, hLimitMem, σ, hσ, hlim⟩ := hUnionCompact.tendsto_subseq fun n => hk (x n)
  have hThetaCont := continuousOn_growth_family D (C.θ M) hBase.holomorphic
  have hThetaTendsto : Filter.Tendsto (fun n => C.θ M (k (x (σ n)))) Filter.atTop (nhds (C.θ M limitPt)) :=
    (hThetaCont limitPt (hKX hLimitMem)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun n => hKX (hk _)⟩)
  have hTendstoCoord : Filter.Tendsto (fun n => coordProduct (C.θ M (k (x (σ n))))) Filter.atTop (nhds (coordProduct (C.θ M limitPt))) :=
    (hVc.tendsto _).comp hThetaTendsto
  obtain ⟨xs, hxs⟩ : ∃ xs, o.pr xs = limitPt := by
    have : limitPt ∈ Set.range o.pr := o.im.1 ▸ hKX hLimitMem
    exact this
  obtain ⟨hXsEq, hss⟩ := hIndexMap2 xs
  rw [hOneSmul, hxs] at hss
  obtain ⟨cs, hPeriodCoeffs, hcs⟩ := ((m.periodPoints2 _).1 ⟨xs, rfl⟩).1
  obtain ⟨i₁, hi₁⟩ : cs.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    have := (m.mapSub.2 cs hPeriodCoeffs)
    rw [h0] at this
    simp at this
    exact m.mapSub.1.ne this
  have hScaleNeZero2 : hXsEq ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁, h0, zero_mul])
  have hV1 : coordProduct (C.θ M limitPt) i₁ ≠ 0 := fun h0 => hcs i₁ hi₁ (by rw [hss i₁]; simp only [coordProduct] at h0 ⊢; rw [h0, mul_zero])
  have hInvTendsto2 : Filter.Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have : (n : ℝ) ≤ σ n := by exact_mod_cast hσ.id_le n
    gcongr
  have hEvalTendsto2 : ∀ i, Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop (nhds (w i)) := fun i =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _) (fun n => (hx (σ n) i).le) hInvTendsto2)
  have hTendstoCoordI : ∀ i, Filter.Tendsto (fun n => coordProduct (C.θ M (k (x (σ n)))) i) Filter.atTop (nhds (coordProduct (C.θ M limitPt) i)) :=
    fun i => ((continuous_apply i).tendsto _).comp hTendstoCoord
  have hTendstoS : Filter.Tendsto (fun n => s (x (σ n))) Filter.atTop
      (nhds (w i₁ / coordProduct (C.θ M limitPt) i₁)) := by
    refine ((hEvalTendsto2 i₁).div (hTendstoCoordI i₁) hV1).congr' ?_
    filter_upwards [(hTendstoCoordI i₁).eventually_ne hV1] with n hn
    simp only [Pi.div_apply]
    rw [hs (x (σ n)) i₁]
    field_simp
  have hw : ∀ i, w i = w i₁ / coordProduct (C.θ M limitPt) i₁ * coordProduct (C.θ M limitPt) i := fun i => by
    have h1 : Filter.Tendsto (fun n => T.ev (x (σ n)) (m.z i)) Filter.atTop
        (nhds (w i₁ / coordProduct (C.θ M limitPt) i₁ * coordProduct (C.θ M limitPt) i)) := by
      have : (fun n => T.ev (x (σ n)) (m.z i)) = fun n => s (x (σ n)) * coordProduct (C.θ M (k (x (σ n)))) i :=
        funext fun n => hs _ i
      rw [this]
      exact hTendstoS.mul (hTendstoCoordI i)
    exact tendsto_nhds_unique (hEvalTendsto2 i) h1
  set ŝ := w i₁ / coordProduct (C.θ M limitPt) i₁
  have hSHatNeZero : ŝ ≠ 0 := by
    intro h0
    apply hw0
    funext i
    rw [hw i, h0, zero_mul, Pi.zero_apply]
  refine ⟨cs, hPeriodCoeffs, fun i hi => ?_⟩
  rw [hw i]
  refine mul_ne_zero hSHatNeZero fun h0 => hcs i hi ?_
  rw [hss i]
  simp only [coordProduct] at h0 ⊢
  rw [h0, mul_zero]

theorem valuation_compactness_and_bounds2 : LimitStructureStatement := by
  intro D 𝔱 ρ C M T o m hOne7 hM h3 hIs
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ AlgNumbers), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ AlgNumbers →ₐ[AlgNumbers] T.R) := by
    intro i
    refine exists_pow_mem_ideal_plus_monomials _ m.χ (fun w hw hAevalMonomial => ?_) i
    by_contra hw0
    obtain ⟨c, hc, hcSpec⟩ := exists_monomial_nonvanishing_support hOne7 hM h3 hIs w hw0 fun P hP => hw P hP
    have := hAevalMonomial c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hcSpec i hi)) this
  choose N b hb using hns
  have halg : ∀ q : AlgNumbers, IsAlgebraic ℚ (q : ℂ) := fun q => by
    first
    | exact mem_algebraicClosure_iff'.1 q.2
    | exact mem_algebraicClosure_iff.1 q.2
    | exact (mem_algebraicClosure_iff'.1 q.2).isAlgebraic
    | exact (mem_algebraicClosure_iff.1 q.2).isAlgebraic
  choose denom5 hDenPos8 hq using fun q : AlgNumbers => algebraic_mem_almost_all_valuations (q : ℂ) (halg q)
  let S : Finset AlgNumbers := Finset.univ.biUnion fun i => m.χ.biUnion fun c => (b i c).support.image fun μ => (b i c).coeff μ
  refine ⟨∏ q ∈ S, denom5 q, Finset.prod_pos fun q _ => hDenPos8 q, fun p hp hNotDvd V hV => ?_⟩
  have hS : ∀ q ∈ S, (q : ℂ) ∈ V := fun q hqS =>
    hq q p hp (fun h => hNotDvd (dvd_trans h (Finset.dvd_prod_of_mem _ hqS))) V hV
  have hAevalMem : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A V ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A V ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A V ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    refine ⟨hS _ ?_, by simp⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ hμ⟩⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), hAevalMem i c hc⟩ : m.A V ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl

end PureShimura2.ModPFrobenius
