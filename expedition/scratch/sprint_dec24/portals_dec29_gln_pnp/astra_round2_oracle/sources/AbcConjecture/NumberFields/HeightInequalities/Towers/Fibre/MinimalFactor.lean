module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.PrimitiveElement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial

namespace MinimalFactor

theorem natDegree_le_of_irreducible {R K : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (hpϑ : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (hbϑ : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have hmin := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact hpϑ)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact hbϑ)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← hmin, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem exists_irreducible_dvd_map_eq_zero {A K : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem eval₂_optionEquivLeft {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K) (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ = aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom = (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end MinimalFactor

open MinimalFactor in
theorem minimalFactor : MinimalFactor := by
  intro s F K _ _ _ W ϑ t hW ht hWϑ
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, hirr₀, hdvd₀, hV₀⟩ := exists_irreducible_dvd_map_eq_zero φ.toRingHom hW hWϑ
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hirr₀.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with hVdef
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 hirr₀
  have hVϑ : φ V = 0 := by
    rw [hVdef, map_mul]
    exact mul_eq_zero_of_right _ hV₀
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have hpϑ : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, eval₂_optionEquivLeft]; exact hVϑ
  have hpirr : Irreducible p := (MulEquiv.irreducible_iff (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hpϑ
    have hc : p.coeff 0 = 0 := hinj (by simpa using hpϑ)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact hpirr.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, hVϑ, hpos, fun b hbdeg hbϑ => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ hdvd₀
    rw [hVdef, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [hVdef, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := natDegree_le_of_irreducible (aeval t).toRingHom hinj hpirr (hpdeg ▸ hpos) hpϑ hb hbϑ
    omega

end AbcNumberFields.Extra.Towers.Fibre
