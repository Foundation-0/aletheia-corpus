import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.IntegralOfPrimeValuations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.IntegralOfPrimeValuations

open Polynomial

theorem coeff_comp_C_mul_X₃ {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coprime_of_irreducible {kap Kf : Type} [Field kap] [CharZero kap] [Field Kf]
    [Algebra kap Kf] {σ : Kf} (hK : FiniteDimensional (IntermediateField.adjoin kap {σ}) Kf)
    (A : Subalgebra kap Kf) (hA : A = Algebra.adjoin kap {σ})
    {Rs : Type} [CommRing Rs] [IsDomain Rs] [UniqueFactorizationMonoid Rs]
    (ι : Rs →+* A) (hι : Function.Injective ι)
    (Z : Submonoid Rs) (hZ : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : Rs, ι x = ι d * a)
    (P : Rs[X]) (hP : Irreducible P) (hdeg : 1 ≤ P.natDegree) (φ : Kf)
    (hφ : aeval φ (P.map ι) = 0) (N : Rs)
    (hN : ∀ (v : AddValuation Kf (WithTop ℤ)) (π : Kf), IsogenyEstimate.G.IsPrimeVal (κ := kap) σ v π →
      0 < v ((ι N : A) : Kf) → 0 ≤ v φ) :
    ∃ x y d : Rs, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton kap σ⟩ : A) : kap[X] →ₐ[kap] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin kap {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have hι0 : ∀ d : Rs, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have hliftP : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : Rs[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, hd1Z, hd1, F1, hF1⟩ := hf
      obtain ⟨d2, hd2Z, hd2, F2, hF2⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem hd1Z hd2Z, mul_ne_zero hd1 hd2, C d2 * F1 + C d1 * F2, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hF1, hF2, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, hdZ, hd, x, hx⟩ := hlift a
      exact ⟨d, hdZ, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have hb0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have hιb : ι P.leadingCoeff ≠ 0 := hι0 _ hb0
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal _ hI
    have hnotunit : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d hdZ hd hmem =>
      h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hZ d hdZ hd))
    have hN𝔭 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have hb𝔭 : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, hspan⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have hmemπ : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← hspan, Ideal.mem_span_singleton]
    have hπ0 : π ≠ 0 := by
      rintro h0
      have := (hmemπ _).1 hb𝔭
      rw [h0, zero_dvd_iff] at this
      exact hιb this
    have hπprime : Prime π := (Ideal.span_singleton_prime hπ0).1 (hspan ▸ h𝔭.isPrime)
    have hπ𝔭 : π ∈ 𝔭 := (hmemπ π).2 dvd_rfl
    have hpK : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have hplc : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have heint : IsIntegral A (((ι P.leadingCoeff : A) : Kf) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [hplc, Algebra.smul_def] at this
    obtain ⟨j, c, hπc, he⟩ := WfDvdMonoid.max_power_factor hιb hπprime.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact hπc (dvd_zero π)
    have hc𝔭 : c ∉ 𝔭 := fun h => hπc ((hmemπ c).1 h)
    have hθ : IsIntegral A ((c : Kf) * φ) := by
      have h := integral_of_primeVal hK (y := (c : Kf) * φ) (by
        intro v π' hv
        have hAn : ∀ x : A, 0 ≤ v (x : Kf) := fun x =>
          IsogenyEstimate.G.DerivationNonnegBound.adjoin_nonneg v σ hv.1 hv.2.1 (hA ▸ x.2)
        by_cases hvπ : 0 < v (π : Kf)
        · have hvN : 0 < v ((ι N : A) : Kf) := by
            obtain ⟨a, ha⟩ := (hmemπ _).1 hN𝔭
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le hvπ (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' hv hvN)
        · have hv0 : v (π : Kf) = 0 := le_antisymm (not_lt.1 hvπ) (hAn π)
          have h1 := IsogenyEstimate.G.DerivationNonnegBound.integral_nonneg v A (fun x hx => hAn ⟨x, hx⟩) heint
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, hv0, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have hstar : aeval ((c : Kf) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A Kf) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ hstar
    have hm0 : minpoly A ((c : Kf) * φ) ≠ 0 := minpoly.ne_zero hθ
    have hmdeg : 0 < (minpoly A ((c : Kf) * φ)).natDegree := minpoly.natDegree_pos hθ
    have hmmon : (minpoly A ((c : Kf) * φ)).Monic := minpoly.monic hθ
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, hpK] at this
      omega
    have hsum : (minpoly A ((c : Kf) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 hq0, ← hq, natDegree_scaleRoots, hpK]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeff_comp_C_mul_X₃, coeff_scaleRoots, coeff_C_mul, hpK]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hpK]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : Kf) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have hdegCX : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, hd1Z, hd1, M, hM⟩ := hliftP ((minpoly A ((c : Kf) * φ)).comp (C c * X))
    obtain ⟨d2, hd2Z, hd2, Q, hQ⟩ := hliftP (q.comp (C c * X))
    obtain ⟨d3, hd3Z, hd3, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : Kf) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have hMdeg : M.natDegree = (minpoly A ((c : Kf) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (hι0 d1 hd1),
        natDegree_comp, hdegCX, mul_one]
    have hQdeg : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (hι0 d2 hd2),
        natDegree_comp, hdegCX, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have hqdeg : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ hd3))
          rw [natDegree_C] at this; omega
        · have hM0 : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at hMdeg; omega
          have := natDegree_le_of_dvd h' hM0
          omega
      · have hQ0 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeff_comp_C_mul_X₃] at h5
          exact mul_ne_zero (hι0 d2 hd2)
            (mul_ne_zero (leadingCoeff_ne_zero.2 hq0) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h hQ0
        omega
    have hqC : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, hplc, eq_C_of_natDegree_eq_zero hqdeg, leadingCoeff_mul,
        hmmon.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have hP𝔭 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero hqdeg, coeff_mul_C, hqC, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ hb𝔭
      rcases h𝔭.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (h𝔭.isPrime.mem_of_pow_mem _ h3) hc𝔭
    obtain ⟨d4, hd4Z, hd4, ρ0, hρ0⟩ := hlift π
    have hρ00 : ρ0 ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ0
      exact mul_ne_zero (hι0 d4 hd4) hπ0 hρ0.symm
    have hρ0𝔭 : ι ρ0 ∈ 𝔭 := by rw [hρ0]; exact Ideal.mul_mem_left _ _ hπ𝔭
    have hprimefac : ∀ x : Rs, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : Rs, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) h𝔭.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases h𝔭.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, hρa, hρ𝔭⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right hρa p, hρ𝔭⟩
    obtain ⟨ρ, hρ, hρdvd, hρ𝔭⟩ := hprimefac ρ0 hρ00 hρ0𝔭
    have hρcoef : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (hmemπ _).1 (hP𝔭 n)
      obtain ⟨dn, hdnZ, hdn, xn, hxn⟩ := hlift a
      have h1 : d4 * dn * P.coeff n = ρ0 * xn := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, hρ0, hxn]; ring
      have h2 : ρ ∣ (d4 * dn) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left hρdvd xn
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply hnotunit (d4 * dn) (Z.mul_mem hd4Z hdnZ) (mul_ne_zero hd4 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ hρ𝔭
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 hρcoef
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, hduZ, hdu, xu, hxu⟩ := hlift u
  obtain ⟨dw, hdwZ, hdw, xw, hxw⟩ := hlift w
  refine ⟨xu * dw, xw * du, du * dw, Z.mul_mem hduZ hdwZ, mul_ne_zero hdu hdw, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι dw) * huw

end IsogenyEstimate.X.IntegralOfPrimeValuations
