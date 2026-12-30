import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.Multiplicity.Local
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.DerivationValuationBound

open Polynomial IntermediateField

theorem transc_of_der {kap K : Type*} [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (dd : Derivation kap K K) {x : K} (hx : dd x ≠ 0) : Transcendental kap x := by
  intro halg
  have hint : IsIntegral kap x := halg.isIntegral
  have hsep : (minpoly kap x).Separable := (minpoly.irreducible hint).separable
  have h := dd.map_aeval (minpoly kap x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval kap x)))

theorem fin_of_transc {kap K : Type} [Field kap] [Field K] [Algebra kap K] {s x : K}
    (hs : Transcendental kap s) (hK : FiniteDimensional kap⟮s⟯ K) (hx : Transcendental kap x) :
    FiniteDimensional kap⟮x⟯ K := by
  have hbs : IsTranscendenceBasis kap (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin kap {s}) (S := kap⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis kap (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have hsI : IsIntegral kap⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin kap⟮x⟯ {s}
  have h1 : FiniteDimensional kap⟮x⟯ E := IntermediateField.adjoin.finiteDimensional hsI
  have hle : kap⟮s⟯ ≤ E.restrictScalars kap :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower kap⟮s⟯ (E.restrictScalars kap) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars kap) K :=
    Module.Finite.of_restrictScalars_finite kap⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem poly_zero {kap K : Type*} [Field kap] [Field K] [Algebra kap K] {l : K}
    (hl : Transcendental kap l) (hl0 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : kap[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero hl0)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap kap K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap kap K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := kap) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def additiveValuationOf (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem additiveValuationOf_anti (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : additiveValuationOf w b ≤ additiveValuationOf w a := by
  unfold additiveValuationOf
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def toAdd (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (additiveValuationOf w) (by simp [additiveValuationOf]) (by simp [additiveValuationOf])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (additiveValuationOf_anti w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (additiveValuationOf_anti w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold additiveValuationOf
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem toAdd_apply (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : toAdd w z = additiveValuationOf w z := rfl

theorem toAdd_nonneg_iff (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ toAdd w z ↔ w z ≤ 1 := by
  rw [toAdd_apply]; unfold additiveValuationOf
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem norm_poly {kap K : Type} [Field kap] [CharZero kap] [Field K] [Algebra kap K] {s : K}
    (hK : FiniteDimensional kap⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimate.G.IsPrimeVal (κ := kap) s v π →
      0 ≤ v y) :
    ∃ p : kap[X], ((Algebra.norm kap⟮s⟯ y : kap⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin kap {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton kap s⟩ : A) : kap[X] →ₐ[kap] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin kap {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have _unused : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap kap K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A kap⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension kap⟮s⟯ K
  have hAle : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← toAdd_nonneg_iff]
    refine hy (toAdd (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := hAle P (algebraMap kap A c)
      have h2 := hAle P (algebraMap kap A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap kap K c) * P.valuation K (algebraMap kap K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap kap K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [toAdd_apply, additiveValuationOf, this]; simp
    · rw [toAdd_nonneg_iff]
      exact hAle P ⟨s, Algebra.self_mem_adjoin_singleton kap s⟩
    · rw [toAdd_apply, additiveValuationOf, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm kap⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have hamem : (a : K) ∈ Algebra.adjoin kap {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hamem
  obtain ⟨p, hp⟩ := hamem
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M.DerivationValuationBound

open Polynomial IntermediateField

theorem nonneg_of_mul {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem gam_zero_le {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (gam v x 0) ≤ 0 := by
  unfold gam; split_ifs with h
  · exact h.le
  · simp

theorem m2_of (hG : IsogenyEstimate.G.NormalizedDerivationStatement) : IsogenyEstimate.M.M2 := by
  intro kap K _ _ _ _ s dd l l' hset hl'0 hl'1 Ψ hΨ
  obtain ⟨hs, hfin, hdl, hl0, hl1⟩ := hset
  have hfin' : FiniteDimensional kap⟮s⟯ K := hfin
  have htl : Transcendental kap l := transc_of_der dd hdl
  have hdli : dd l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hl0))) hdl
  have htli := transc_of_der dd hdli
  have hFl : FiniteDimensional kap⟮l⟯ K := fin_of_transc hs hfin' htl
  have hFli : FiniteDimensional kap⟮l⁻¹⟯ K := fin_of_transc hs hfin' htli
  have loc : ∀ t : K, Transcendental kap t → FiniteDimensional kap⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimate.G.IsPrimeVal (κ := kap) t v π →
        0 ≤ v (gam v l' 0 * Ψ 0 2 * (gam v l 2)⁻¹) := by
    intro t ht htK v π hv
    obtain ⟨h1, h2⟩ := hG kap K t ht htK v π hv (dd.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine local_main ((π / dd π) • dd) (v := v) (π := π) ?_ hv.2.2 ?_ ?_ hl0 hl1 hl'0 hl'1
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := hv.1 (n : kap) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimate.G.IsPrimeVal (κ := kap) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π hv
    have h := loc l htl hFl v π hv
    have hl : ¬ v l < 0 := not_lt.2 hv.2.1
    have e : gam v l 2 = 1 := by simp [gam, hl]
    rw [e, inv_one, mul_one] at h
    exact nonneg_of_mul (gam_zero_le v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), IsogenyEstimate.G.IsPrimeVal (κ := kap) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π hv
    have h := loc l⁻¹ htli hFli v π hv
    by_cases hl : v l < 0
    · have e : gam v l 2 = l⁻¹ := by simp [gam, hl]
      rw [e, inv_inv, show gam v l' 0 * Ψ 0 2 * l = gam v l' 0 * (l * Ψ 0 2) by ring] at h
      exact nonneg_of_mul (gam_zero_le v l') h
    · have e : gam v l 2 = 1 := by simp [gam, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl) (nonneg_of_mul (gam_zero_le v l') h)
  obtain ⟨p, hp⟩ := norm_poly hFl hA
  obtain ⟨q, hq⟩ := norm_poly hFli hB
  have heqF : kap⟮l⁻¹⟯ = kap⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self kap l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self kap l⁻¹)))
  have hnormeq : ∀ (F1 F2 : IntermediateField kap K), F1 = F2 → ∀ z : K,
      ((Algebra.norm F1 z : F1) : K) = ((Algebra.norm F2 z : F2) : K) := by
    rintro F1 F2 rfl z; rfl
  rw [hnormeq _ _ heqF] at hq
  have hmul : ((Algebra.norm kap⟮l⟯ (l * Ψ 0 2) : kap⟮l⟯) : K) =
      l ^ Module.finrank kap⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap kap⟮l⟯ K (AdjoinSimple.gen kap l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := poly_zero htl hl0 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have hn0 : Algebra.norm kap⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 hn0

end IsogenyEstimate.M.DerivationValuationBound

namespace IsogenyEstimate.M

theorem M2_holds : IsogenyEstimate.M.M2 := DerivationValuationBound.m2_of IsogenyEstimate.G.normalizedDerivationStatement_holds

end IsogenyEstimate.M
