/- Reading edition
Constructs a universal Witt frame over a localized root algebra and uses separating field
maps to transfer generic polynomial vanishing to arbitrary frame realizations.
-/

import P.Vojta.L.LaurentFrameAuxiliaryAndHeightHypotheses
import P.Vojta.W.WittHenselLiftAndHomogeneousClearing

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ImportedGeneralCase
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem comp_eval_params_vars (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalParamsVars c x) = evalParamsVars (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalParamsVars]
  · intro i; cases i <;> simp [evalParamsVars]

private theorem map_eval_params_vars3 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalParamsVars c x f) = evalParamsVars (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_params_vars]; rfl

private theorem map_eval_coeff_poly (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalCoeffPoly c x Θ a) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalCoeffPoly, Polynomial.hom_eval₂, comp_eval_params_vars]

private theorem vanishes_on_ideal_comp3 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : VanishesOnIdeal I c) : VanishesOnIdeal I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem is_point_map2 {Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : Lifts3.IsPoint2 𝓜 c T Θ v) :
    Lifts3.IsPoint2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_eval_params_vars3]; exact h1.map φ, by rw [← map_eval_coeff_poly, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_eval_params_vars3, ← map_eval_coeff_poly, ← map_mul, h3 f]

end ImportedGeneralCase

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem iterate_verschiebung_mul2 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem coeff_zero_iterate_frobenius5 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem eq_zero_of_mul_eq_zero_of_is_unit_coeff [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, iterate_verschiebung_mul2]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius5, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem witt_root_unique_of_coeff_zero_eq [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_is_unit_coeff hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem is_unit_of_is_unit_coeff_zero2 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem char_p_of_residue_closure_hom2 {A : Type} [CommRing A] [Nontrivial A] (f : PrimeFieldClosure p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section Fibre2
variable {C : Type} [CommRing C] (g : Polynomial C)

private def adjoinRootToFractionRing : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem adjoin_root_to_fraction_ring_of (a : C) :
    adjoinRootToFractionRing g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem adjoin_root_to_fraction_ring_injective (hg : g.Monic) : Function.Injective (adjoinRootToFractionRing g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoinRootToFractionRing g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoinRootToFractionRing, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem is_reduced_adjoin_root_of_separable {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end Fibre2

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : ImportedModel γ s Φ B) (c : γ → WittVector p (PrimeFieldClosure p))

private abbrev GenericCoordinateRing (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (PrimeFieldClosure p)

private def constantParams : γ → GenericCoordinateRing p s η := fun g => C ((c g).coeff 0)

private def constantVariables (p s : ℕ) [Fact p.Prime] : Fin s → GenericCoordinateRing p s η :=
  fun i => X (Sum.inl i, 0)

private def genericDenominator : GenericCoordinateRing p s η :=
  evalParamsVars (constantParams η (s := s) c) (constantVariables η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev LocalizedCoordinateRing2 : Type := Localization.Away (genericDenominator η 𝓜 c)

private def genericPolynomial4 : Polynomial (LocalizedCoordinateRing2 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c)).comp
    (evalParamsVars (constantParams η c) (constantVariables η p s)))

private abbrev GenericRootRing : Type := AdjoinRoot (genericPolynomial4 η 𝓜 c)

private def toGenericRootRing2 : GenericCoordinateRing p s η →+* GenericRootRing η 𝓜 c :=
  (AdjoinRoot.of (genericPolynomial4 η 𝓜 c)).comp (algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c))

private def genericWittParams : γ → WittVector p (GenericRootRing η 𝓜 c) :=
  fun g => WittVector.map ((toGenericRootRing2 η 𝓜 c).comp C) (c g)

private def genericWittVariables : Fin s → WittVector p (GenericRootRing η 𝓜 c) :=
  fun i => WittVector.mk p fun j => toGenericRootRing2 η 𝓜 c (X (Sum.inl i, j))

private theorem eval_generic_polynomial {S : Type} [CommRing S] (μ : LocalizedCoordinateRing2 η 𝓜 c →+* S) (x : S) :
    (genericPolynomial4 η 𝓜 c).eval₂ μ x =
      evalCoeffPoly ((μ.comp (algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c))) ∘ constantParams η c)
        ((μ.comp (algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c))) ∘ constantVariables η p s) x 𝓜.W := by
  unfold genericPolynomial4 evalCoeffPoly
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_params_vars]

private theorem eval_coeff_poly_generic_root_eq_zero :
    evalCoeffPoly (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s)
      (AdjoinRoot.root (genericPolynomial4 η 𝓜 c)) 𝓜.W = 0 := by
  have := eval_generic_polynomial η 𝓜 c (AdjoinRoot.of (genericPolynomial4 η 𝓜 c))
    (AdjoinRoot.root (genericPolynomial4 η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem is_unit_generic_denominator : IsUnit (toGenericRootRing2 η 𝓜 c (genericDenominator η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (genericDenominator η 𝓜 c)).map (AdjoinRoot.of _)

private theorem is_unit_generic_dl :
    IsUnit (toGenericRootRing2 η 𝓜 c (evalParamsVars (constantParams η (s := s) c) (constantVariables η p s) 𝓜.dl)) := by
  have h : IsUnit (toGenericRootRing2 η 𝓜 c (evalParamsVars (constantParams η (s := s) c) (constantVariables η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := is_unit_generic_denominator η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem is_unit_generic_unit_constant_coeff (j : η) : IsUnit (toGenericRootRing2 η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (toGenericRootRing2 η 𝓜 c (evalParamsVars (constantParams η (s := s) c) (constantVariables η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := is_unit_generic_denominator η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem vanishes_on_ideal_generic_params {I : Ideal (MvPolynomial γ ℤ)} (hc : VanishesOnIdeal I c) :
    VanishesOnIdeal I (toGenericRootRing2 η 𝓜 c ∘ constantParams η (s := s) c) :=
  vanishes_on_ideal_comp3 ((toGenericRootRing2 η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem is_unit_derivative_generic_root {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) :
    IsUnit (evalCoeffPoly (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s)
      (AdjoinRoot.root (genericPolynomial4 η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (evalParamsVars (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s) 𝓜.dl) := by
    rw [← map_eval_params_vars3]; exact is_unit_generic_dl η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalCoeffPoly (toGenericRootRing2 η 𝓜 c ∘ constantParams η c)
    (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s) (AdjoinRoot.root _) (𝓜.el f)) (vanishes_on_ideal_generic_params η 𝓜 c hc) hd
    (eval_coeff_poly_generic_root_eq_zero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem generic_polynomial_separable {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) : (genericPolynomial4 η 𝓜 c).Separable := by
  have h := is_unit_derivative_generic_root η 𝓜 c hM hc
  have e : evalCoeffPoly (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s)
      (AdjoinRoot.root (genericPolynomial4 η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (genericPolynomial4 η 𝓜 c)) := by
    have hd : Polynomial.derivative (genericPolynomial4 η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c)).comp
          (evalParamsVars (constantParams η c) (constantVariables η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_eval_params_vars]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (genericPolynomial4 η 𝓜 c))
  have h1 : AdjoinRoot.mk (genericPolynomial4 η 𝓜 c) (Polynomial.derivative (genericPolynomial4 η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem constant_coeff_generic_params :
    WittVector.constantCoeff ∘ genericWittParams η 𝓜 c = toGenericRootRing2 η 𝓜 c ∘ constantParams η c := by
  funext g; simp [genericWittParams, constantParams, WittVector.map_coeff]

private theorem constant_coeff_generic_variables :
    WittVector.constantCoeff ∘ genericWittVariables η 𝓜 c = toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s := by
  funext i; simp [genericWittVariables, constantVariables]

private theorem exists_generic_witt_point {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) [Nontrivial (GenericRootRing η 𝓜 c)] :
    ∃ (Θ : WittVector p (GenericRootRing η 𝓜 c)) (v : Φ → WittVector p (GenericRootRing η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (genericPolynomial4 η 𝓜 c) ∧
      Lifts3.IsPoint2 𝓜 (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) Θ v := by
  have : CharP (GenericRootRing η 𝓜 c) p := char_p_of_residue_closure_hom2 ((toGenericRootRing2 η 𝓜 c).comp C)
  have hEval10 : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (GenericRootRing η 𝓜 c)),
      (evalCoeffPoly (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) θ a).coeff 0 =
        evalCoeffPoly (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s) (θ.coeff 0) a := by
    intro a θ
    have := map_eval_coeff_poly WittVector.constantCoeff (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) θ a
    rw [constant_coeff_generic_params, constant_coeff_generic_variables] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evalParamsVars (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) f).coeff 0 =
        evalParamsVars (toGenericRootRing2 η 𝓜 c ∘ constantParams η c) (toGenericRootRing2 η 𝓜 c ∘ constantVariables η p s) f := by
    intro f
    have := map_eval_params_vars3 WittVector.constantCoeff (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) f
    rw [constant_coeff_generic_params, constant_coeff_generic_variables] at this
    exact this
  obtain ⟨Θ, hΘ, hThetaSpec14⟩ := Lifts3.WittHenselLemma.wittHensel_holds p (GenericRootRing η 𝓜 c) 1
    (𝓜.W.map (evalParamsVars (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (genericPolynomial4 η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := hEval10 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (genericPolynomial4 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, eval_coeff_poly_generic_root_eq_zero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := hEval10 (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (genericPolynomial4 η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (is_unit_derivative_generic_root η 𝓜 c hM hc))
  have hdl : IsUnit (evalParamsVars (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) 𝓜.dl) := by
    apply is_unit_of_is_unit_coeff_zero2
    rw [hat, ← map_eval_params_vars3]
    exact is_unit_generic_dl η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalCoeffPoly (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) Θ (𝓜.el f),
    (hThetaSpec14 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem exists_generic_witt_units [Nontrivial (GenericRootRing η 𝓜 c)] :
    ∃ u : η → (WittVector p (GenericRootRing η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (GenericRootRing η 𝓜 c)).coeff k = toGenericRootRing2 η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (GenericRootRing η 𝓜 c) p := char_p_of_residue_closure_hom2 ((toGenericRootRing2 η 𝓜 c).comp C)
  refine ⟨fun j => (is_unit_of_is_unit_coeff_zero2
    (x := WittVector.mk p fun k => toGenericRootRing2 η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact is_unit_generic_unit_constant_coeff η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem ev_map_eq_map_eval {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (PrimeFieldClosure p) S'] {dep : ι → ℕ}
    (f : PrimeFieldClosure p →+* S) (φ : S →+* S') (hf : algebraMap (PrimeFieldClosure p) S' = φ.comp f) (z : CoordinateFamily p ι S)
    (Q : CoordPolynomial (PrimeFieldClosure p) dep) :
    ev (PrimeFieldClosure p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem map_witt_family_with_units_inv {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : CoordinateFamily p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section ForGenericSequence
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : ImportedModel γ s Φ Unit) (c : γ → WittVector p (PrimeFieldClosure p))

private theorem exists_field_map_nonzero_of_ne_zero {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) {z : GenericRootRing η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : GenericRootRing η 𝓜 c →+* F),
      Function.Injective (ψ.comp (toGenericRootRing2 η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : genericDenominator η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocalizedCoordinateRing2 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (genericDenominator η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have hOneEqZero : (1 : GenericRootRing η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (genericPolynomial4 η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (genericPolynomial4 η 𝓜 c)), Subsingleton.elim (1 : LocalizedCoordinateRing2 η 𝓜 c) 0]
    rw [← mul_one z, hOneEqZero, mul_zero]
  have : IsDomain (LocalizedCoordinateRing2 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := adjoin_root_to_fraction_ring_injective (genericPolynomial4 η 𝓜 c) (𝓜.monic.1.map _)
  have hMappedPolySpec := is_reduced_adjoin_root_of_separable
    (h := (genericPolynomial4 η 𝓜 c).map (algebraMap _ (FractionRing (LocalizedCoordinateRing2 η 𝓜 c))))
    (generic_polynomial_separable η 𝓜 c hM hc).map
  have hz' : adjoinRootToFractionRing (genericPolynomial4 η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hQSpec⟩ : ∃ Q : Ideal (AdjoinRoot ((genericPolynomial4 η 𝓜 c).map
      (algebraMap _ (FractionRing (LocalizedCoordinateRing2 η 𝓜 c))))), Q.IsPrime ∧
        adjoinRootToFractionRing (genericPolynomial4 η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoinRootToFractionRing (genericPolynomial4 η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hMappedPolySpec.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((genericPolynomial4 η 𝓜 c).map (algebraMap _ (FractionRing (LocalizedCoordinateRing2 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoinRootToFractionRing (genericPolynomial4 η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoinRootToFractionRing (genericPolynomial4 η 𝓜 c))).comp (toGenericRootRing2 η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocalizedCoordinateRing2 η 𝓜 c) (FractionRing (LocalizedCoordinateRing2 η 𝓜 c))
          (algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c) a)) := fun a => by
      simp only [toGenericRootRing2, RingHom.comp_apply]
      exact congrArg κ (adjoin_root_to_fraction_ring_of _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (genericDenominator η 𝓜 c)) (LocalizedCoordinateRing2 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocalizedCoordinateRing2 η 𝓜 c) (FractionRing (LocalizedCoordinateRing2 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hQSpec
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem generic_point_eval_eq_zero {n : ℕ} (P : WittCoordinatePolynomial (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : CoordinateFamily p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), IsWittPoint 𝓜 p c T Θ v →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
      ev (PrimeFieldClosure p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {wittTheta : WittVector p (GenericRootRing η 𝓜 c)} {parameterSlot : Φ → WittVector p (GenericRootRing η 𝓜 c)}
    (hU : Lifts3.IsPoint2 𝓜 (genericWittParams η 𝓜 c) (genericWittVariables η 𝓜 c) wittTheta parameterSlot)
    (unitFamily : η → (WittVector p (GenericRootRing η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : GenericRootRing η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (toGenericRootRing2 η 𝓜 c))) :
    ψ (eval₂ ((toGenericRootRing2 η 𝓜 c).comp C) (fun w => (Sum.elim parameterSlot (Sum.elim
      (fun j => (unitFamily j : WittVector p _)) fun j => ((unitFamily j)⁻¹ : (WittVector p (GenericRootRing η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (PrimeFieldClosure p) F := (ψ.comp ((toGenericRootRing2 η 𝓜 c).comp C)).toAlgebra
  let emb : CoordIndex (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hEmbInjective : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hEvalMapEq : ∀ Q' : WittCoordinatePolynomial (PrimeFieldClosure p) n (Fin s),
      ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (genericWittVariables η 𝓜 c i)) Q' =
        ψ (toGenericRootRing2 η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [ev_map_eq_map_eval ((toGenericRootRing2 η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((toGenericRootRing2 η 𝓜 c).comp C) (fun w => (genericWittVariables η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((toGenericRootRing2 η 𝓜 c).comp C) ((toGenericRootRing2 η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((toGenericRootRing2 η 𝓜 c).comp C) (toGenericRootRing2 η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = toGenericRootRing2 η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = toGenericRootRing2 η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (genericWittVariables η 𝓜 c i))) := by
    intro a b h
    rw [hEvalMapEq, hEvalMapEq] at h
    exact rename_injective emb hEmbInjective (hψ h)
  have hInj19 := is_point_map2 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ genericWittParams η 𝓜 c =
      fun g => WittVector.map (algebraMap (PrimeFieldClosure p) F) (c g) := by
    funext g; ext j; simp [genericWittParams, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hInj19
  have h0 := hgen F (fun i => WittVector.map ψ (genericWittVariables η 𝓜 c i)) (WittVector.map ψ wittTheta)
    (fun f => WittVector.map ψ (parameterSlot f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (unitFamily j)) hInj19 hinj
  rw [← map_witt_family_with_units_inv, ev_map_eq_map_eval ((toGenericRootRing2 η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end ForGenericSequence

theorem generic_vanishing_transfer : genericVanishingTransfer := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hInj19
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := char_p_of_residue_closure_hom2 (algebraMap (PrimeFieldClosure p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
  have hModelSpec : Lifts3.IsPoint2 𝓜 cS T Θ v := hInj19
  let β₀ : GenericCoordinateRing p s η →+* S := eval₂Hom (algebraMap (PrimeFieldClosure p) S) fun varIndex =>
    (Sum.elim T (fun j => (u j : WittVector p S)) varIndex.1).coeff varIndex.2
  have hBetaCoeffEq : β₀ ∘ constantParams η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, constantParams, cS, WittVector.map_coeff]
  have hBetaTEq : β₀ ∘ constantVariables η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, constantVariables]
  have hBetaImageUnit : IsUnit (β₀ (genericDenominator η 𝓜 c)) := by
    change IsUnit (β₀ (evalParamsVars (constantParams η (s := s) c) (constantVariables η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, map_eval_params_vars3, hBetaCoeffEq, hBetaTEq, ← map_eval_params_vars3, map_prod]
    refine (hModelSpec.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocalizedCoordinateRing2 η 𝓜 c →+* S := IsLocalization.Away.lift (genericDenominator η 𝓜 c) hBetaImageUnit
  have hμ : μ.comp (algebraMap (GenericCoordinateRing p s η) (LocalizedCoordinateRing2 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hBetaImageUnit
  have hEval10 : (genericPolynomial4 η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval_generic_polynomial, hμ, hBetaCoeffEq, hBetaTEq]
    have := map_eval_coeff_poly WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hModelSpec.2.1, map_zero] at this
    exact this.symm
  let φ : GenericRootRing η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) hEval10
  have hφ : ∀ a, φ (toGenericRootRing2 η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, toGenericRootRing2, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (GenericRootRing η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨wittTheta, parameterSlot, hThetaSpec14, hU⟩ := exists_generic_witt_point η 𝓜 c hM hc
  obtain ⟨unitFamily, hConstructionSpec⟩ := exists_generic_witt_units η 𝓜 c
  have hP : WittVector.map φ ∘ genericWittParams η 𝓜 c = cS := by
    funext g; ext j; simp [genericWittParams, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ genericWittVariables η 𝓜 c = T := by
    funext i; ext j; simp [genericWittVariables, WittVector.map_coeff, hφ, β₀]
  have hS' := is_point_map2 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ wittTheta = Θ := by
    refine witt_root_unique_of_coeff_zero_eq (𝓜.W.map (evalParamsVars cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hModelSpec.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hThetaSpec14, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hMappedConstraint : VanishesOnIdeal I cS := vanishes_on_ideal_comp3 (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hMappedConstraint hModelSpec.1 hModelSpec.2.1 hModelSpec.2.2).1).map
        WittVector.constantCoeff
  have hMapEqV : (fun f => WittVector.map φ (parameterSlot f)) = v := by
    funext f
    apply hModelSpec.1.mul_left_cancel
    rw [hModelSpec.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (unitFamily j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, hConstructionSpec, hφ, β₀]
  have hf : algebraMap (PrimeFieldClosure p) S = φ.comp ((toGenericRootRing2 η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : CoordinateFamily p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim parameterSlot (Sum.elim (fun j => (unitFamily j : WittVector p _))
        fun j => ((unitFamily j)⁻¹ : (WittVector p (GenericRootRing η 𝓜 c))ˣ)) l) := by
    rw [map_witt_family_with_units_inv, hMapEqV]
    simp only [hu]
  rw [e, ev_map_eq_map_eval ((toGenericRootRing2 η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hPsiSpec⟩ := exists_field_map_nonzero_of_ne_zero η 𝓜 c hM hc hz
  exact hPsiSpec (generic_point_eval_eq_zero η 𝓜 c P hgen hU unitFamily ψ hψ)

end ArithmeticCore.V.FourPointHypotheses
