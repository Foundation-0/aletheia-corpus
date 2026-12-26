/- Reading edition
Defines the Galois action on projective Weierstrass curve points over algebraic numbers,
characterizes vanishing homogeneous ideals by the Weierstrass polynomial, deduces
dimension one from 2-torsion cardinality, and constructs the associated abelian variety.
-/

import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements
import P.AdditionalResults.T.TorusAlgebraizationTheorem
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace EllipticAbelianVariety
open WeierstrassCurve.Projective AbelianVarietyArithmetic

variable {K : ComplexSubfield}

def toAlgHom2 (g : absoluteGaloisGroup K) : AlgNumbers →ₐ[K] AlgNumbers :=
  { (g.1 : AlgNumbers →+* AlgNumbers) with commutes' := fun r => g.2 _ r.2 }

theorem toAlgHom_injective (g : absoluteGaloisGroup K) : Function.Injective (toAlgHom2 g) := fun _ _ h => g.1.injective h

theorem equiv_comp_toAlgHom (g : absoluteGaloisGroup K) {v w : Fin 3 → AlgNumbers} (h : v ≈ w) : toAlgHom2 g ∘ v ≈ toAlgHom2 g ∘ w := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (toAlgHom2 g : AlgNumbers →* AlgNumbers) u, ?_⟩
  subst hu
  ext i
  simp [Units.smul_def]

theorem eval_smul_of_isHomogeneous {p : MvPolynomial (Fin 3) AlgNumbers} {d : ℕ} (hp : p.IsHomogeneous d) (c : AlgNumbers)
    (v : Fin 3 → AlgNumbers) : MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p :=
  Torsion5.eval2_homogeneous_smul (RingHom.id AlgNumbers) hp c v

theorem weierstrass_polynomial_is_homogeneous {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R) :
    W.polynomial.IsHomogeneous 3 := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X (R := R) (i := i)
  have hC : ∀ a : R, (MvPolynomial.C a : MvPolynomial (Fin 3) R).IsHomogeneous 0 :=
    fun a => MvPolynomial.isHomogeneous_C (σ := Fin 3) (r := a)
  have h3 : ∀ {p : MvPolynomial (Fin 3) R} {n : ℕ}, p.IsHomogeneous n → n = 3 → p.IsHomogeneous 3 :=
    fun h e => e ▸ h
  rw [WeierstrassCurve.Projective.polynomial]
  refine ((((h3 (((hX 1).pow 2).mul (hX 2)) rfl).add (h3 ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) rfl)).sub ?_)
  exact (((h3 ((hX 0).pow 3) rfl).add (h3 (((hC _).mul ((hX 0).pow 2)).mul (hX 2)) rfl)).add
    (h3 (((hC _).mul (hX 0)).mul ((hX 2).pow 2)) rfl)).add (h3 ((hC _).mul ((hX 2).pow 3)) rfl)

variable {W : WeierstrassCurve.Projective K}

theorem nonsingular_point_out (P : (W.baseChange AlgNumbers).Point) : (W.baseChange AlgNumbers).Nonsingular P.point.out := by
  have h := P.nonsingular
  rw [← Quotient.out_eq P.point, nonsingularLift_iff] at h
  exact h

theorem point_out_ne_zero (P : (W.baseChange AlgNumbers).Point) : P.point.out ≠ 0 := by
  intro h
  have hn := (nonsingular_point_out P).2
  rw [h, eval_polynomialX, eval_polynomialY, eval_polynomialZ] at hn
  simp at hn

theorem nonsingular_galois_comp_out (g : absoluteGaloisGroup K) (P : (W.baseChange AlgNumbers).Point) :
    (W.baseChange AlgNumbers).Nonsingular (toAlgHom2 g ∘ P.point.out) :=
  (baseChange_nonsingular W (toAlgHom_injective g) _).2 (nonsingular_point_out P)

instance : SMul (absoluteGaloisGroup K) (W.baseChange AlgNumbers).Point where
  smul g P := ⟨(nonsingularLift_iff _).2 (nonsingular_galois_comp_out g P)⟩

theorem smul_point_eq_mk (g : absoluteGaloisGroup K) (P : (W.baseChange AlgNumbers).Point) :
    (g • P).point = ⟦toAlgHom2 g ∘ P.point.out⟧ := rfl

theorem smul_point_eq_mk_of_eq (g : absoluteGaloisGroup K) (P : (W.baseChange AlgNumbers).Point) {v : Fin 3 → AlgNumbers} (hWitness : P.point = ⟦v⟧) :
    (g • P).point = ⟦toAlgHom2 g ∘ v⟧ := by
  rw [smul_point_eq_mk]
  refine Quotient.sound (equiv_comp_toAlgHom g ?_)
  have h := Quotient.mk_out (s := MulAction.orbitRel AlgNumbersˣ (Fin 3 → AlgNumbers)) v
  rw [← hWitness] at h
  exact h

theorem smul_point_out_equiv (g : absoluteGaloisGroup K) (P : (W.baseChange AlgNumbers).Point) :
    (g • P).point.out ≈ toAlgHom2 g ∘ P.point.out :=
  Quotient.mk_out (s := MulAction.orbitRel AlgNumbersˣ (Fin 3 → AlgNumbers)) _

theorem add_point_eq_mk (P Q : (W.baseChange AlgNumbers).Point) :
    (P + Q).point = ⟦(W.baseChange AlgNumbers).add P.point.out Q.point.out⟧ := by
  rw [WeierstrassCurve.Projective.Point.add_point, ← addMap_eq, Quotient.out_eq, Quotient.out_eq]

instance : DistribMulAction (absoluteGaloisGroup K) (W.baseChange AlgNumbers).Point where
  one_smul P := by
    ext1
    exact Quotient.out_eq P.point
  mul_smul g h P := by
    ext1
    rw [smul_point_eq_mk, smul_point_eq_mk_of_eq g (h • P) (smul_point_eq_mk h P)]
    rfl
  smul_zero g := by
    ext1
    rw [smul_point_eq_mk_of_eq g 0 WeierstrassCurve.Projective.Point.zero_point,
      WeierstrassCurve.Projective.Point.zero_point]
    congr 1
    ext i
    fin_cases i <;> simp
  smul_add g P Q := by
    ext1
    rw [smul_point_eq_mk_of_eq g (P + Q) (add_point_eq_mk P Q),
      ← baseChange_add (toAlgHom2 g) (nonsingular_point_out P) (nonsingular_point_out Q), add_point_eq_mk]
    exact Quotient.sound (add_equiv (Setoid.symm (smul_point_out_equiv g P)) (Setoid.symm (smul_point_out_equiv g Q)))

theorem dvd_of_map_dvd {σ : Type} {f p : MvPolynomial σ K} (hf : f ≠ 0)
    (h : MvPolynomial.map (algebraMap K AlgNumbers) f ∣ MvPolynomial.map (algebraMap K AlgNumbers) p) : f ∣ p := by
  obtain ⟨Q, hQ⟩ := h
  have hinj : Function.Injective (MvPolynomial.map (σ := σ) (algebraMap K AlgNumbers)) :=
    MvPolynomial.map_injective (f := algebraMap K AlgNumbers) (algebraMap K AlgNumbers).injective
  have hf' : MvPolynomial.map (algebraMap K AlgNumbers) f ≠ 0 := fun h0 => hf (hinj (h0.trans (map_zero _).symm))
  have hfix : ∀ m, Q.coeff m ∈ K := by
    intro m
    have := Hypotheses.GaloisActionOnAlgIntegers.twoVarietyResultProof ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    let g : absoluteGaloisGroup K := ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    have hc : (toAlgHom2 g : AlgNumbers →+* AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers :=
      RingHom.ext fun r => (toAlgHom2 g).commutes r
    have e := congrArg (MvPolynomial.map (toAlgHom2 g : AlgNumbers →+* AlgNumbers)) hQ
    rw [map_mul, MvPolynomial.map_map, MvPolynomial.map_map, hc] at e
    have hQ' : MvPolynomial.map (toAlgHom2 g : AlgNumbers →+* AlgNumbers) Q = Q := mul_left_cancel₀ hf' (e.symm.trans hQ)
    have := congrArg (fun P => P.coeff m) hQ'
    simp only [MvPolynomial.coeff_map] at this
    exact this
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m ⟨Q.coeff m, hfix m⟩, hinj ?_⟩
  rw [hQ, map_mul, map_sum]
  simp only [MvPolynomial.map_monomial]
  congr 1
  exact (MvPolynomial.support_sum_monomial_coeff Q).symm

theorem exists_point_smul_eq (hsmooth : ∀ y : Fin 3 → AlgNumbers, y ≠ 0 → (W.baseChange AlgNumbers).Equation y →
    (W.baseChange AlgNumbers).Nonsingular y) (y : Fin 3 → AlgNumbers) (hy : (W.baseChange AlgNumbers).Equation y) :
    ∃ (a : (W.baseChange AlgNumbers).Point) (c : AlgNumbers), y = c • a.point.out := by
  by_cases hYZero3 : y = 0
  · exact ⟨0, 0, by rw [hYZero3, zero_smul]⟩
  obtain ⟨u, hu⟩ := Quotient.mk_out (s := MulAction.orbitRel AlgNumbersˣ (Fin 3 → AlgNumbers)) y
  change u • y = _ at hu
  refine ⟨⟨(nonsingularLift_iff y).2 (hsmooth y hYZero3 hy)⟩, ((u⁻¹ : AlgNumbersˣ) : AlgNumbers), ?_⟩
  show y = ((u⁻¹ : AlgNumbersˣ) : AlgNumbers) • (⟦y⟧ : PointClass AlgNumbers).out
  rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

theorem eval_smul_point_out_eq_zero (P : (W.baseChange AlgNumbers).Point) (c : AlgNumbers) :
    MvPolynomial.eval (c • P.point.out) (W.baseChange AlgNumbers).polynomial = 0 := by
  rw [eval_smul_of_isHomogeneous (weierstrass_polynomial_is_homogeneous _), (nonsingular_point_out P).1, mul_zero]

theorem elliptic_projective_data (hprime : Prime (W.baseChange AlgNumbers).polynomial)
    (hVanishing18 : ∀ p : MvPolynomial (Fin 3) AlgNumbers, (∀ y, (W.baseChange AlgNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgNumbers, y ≠ 0 → (W.baseChange AlgNumbers).Equation y → (W.baseChange AlgNumbers).Nonsingular y) :
    Torsion5.GaloisProjVariety K fun P : (W.baseChange AlgNumbers).Point => P.point.out where
  nonempty := ⟨0⟩
  ne a := point_out_ne_zero a
  inj a b c h := by
    have h' : a.point.out = c • b.point.out := h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact point_out_ne_zero a (by rw [h', zero_smul])
    ext1
    rw [← Quotient.out_eq a.point, ← Quotient.out_eq b.point]
    refine Quotient.sound ⟨Units.mk0 c c0, ?_⟩
    show Units.mk0 c c0 • b.point.out = a.point.out
    rw [Units.smul_def, Units.val_mk0, ← h']
  smul g a := by
    obtain ⟨u, hu⟩ := smul_point_out_equiv g a
    change u • _ = _ at hu
    refine ⟨((u⁻¹ : AlgNumbersˣ) : AlgNumbers), ?_⟩
    show toAlgHom2 g ∘ a.point.out = ((u⁻¹ : AlgNumbersˣ) : AlgNumbers) • (g • a).point.out
    rw [← hu, Units.smul_def, smul_smul, Units.inv_mul, one_smul]
  closed y _ h := exists_point_smul_eq hsmooth y (h _ fun a c => eval_smul_point_out_eq_zero a c)
  exists_torsion_mul_eval_ne_zero p q h := by
    have hd : (W.baseChange AlgNumbers).polynomial ∣ p * q := hVanishing18 _ fun y hy => by
      obtain ⟨a, c, rfl⟩ := exists_point_smul_eq hsmooth y hy
      exact h a c
    refine (hprime.dvd_or_dvd hd).imp (fun ⟨r, hr⟩ a c => ?_) fun ⟨r, hr⟩ a c => ?_
    · rw [hr, map_mul, eval_smul_point_out_eq_zero, zero_mul]
    · rw [hr, map_mul, eval_smul_point_out_eq_zero, zero_mul]

theorem dim_eq_one_of_equiv_elliptic (A : AbelianVariety3 K) (θ : Hypotheses.GeometricPoint2 A ≃+ (W.baseChange AlgNumbers).Point)
    (hTorsionCard2 : Nat.card {P : (W.baseChange AlgNumbers).Point // 2 • P = 0} = 4) : Hypotheses.dim A = 1 := by
  have h2 := (Torsion5.geometric_divisibility_and_torsion K A 2 two_ne_zero).2
  have hcard : Nat.card (nsmulAddMonoidHom (α := Hypotheses.GeometricPoint2 A) 2).ker =
      Nat.card {P : (W.baseChange AlgNumbers).Point // 2 • P = 0} := by
    refine Nat.card_congr (θ.toEquiv.subtypeEquiv fun P => ?_)
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    change 2 • P = 0 ↔ 2 • θ P = 0
    rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
  rw [h2, hTorsionCard2] at hcard
  have hPowEq : 2 ^ (2 * Hypotheses.dim A) = 2 ^ 2 := by rw [hcard]; norm_num
  have := Nat.pow_right_injective (le_refl 2) hPowEq
  omega

theorem forall_homog_eval_eq_zero_iff (hprime : Prime (W.baseChange AlgNumbers).polynomial)
    (hVanishing18 : ∀ p : MvPolynomial (Fin 3) AlgNumbers, (∀ y, (W.baseChange AlgNumbers).Equation y → MvPolynomial.eval y p = 0) →
      (W.baseChange AlgNumbers).polynomial ∣ p)
    (hsmooth : ∀ y : Fin 3 → AlgNumbers, y ≠ 0 → (W.baseChange AlgNumbers).Equation y → (W.baseChange AlgNumbers).Nonsingular y)
    {R : Type} [CommRing R] (e : K →+* R) (y : Fin 3 → R) :
    (∀ (p : MvPolynomial (Fin 3) K) d, p.IsHomogeneous d →
      (∀ a : (W.baseChange AlgNumbers).Point, MvPolynomial.eval₂ (algebraMap K AlgNumbers) a.point.out p = 0) →
        MvPolynomial.eval₂ e y p = 0) ↔ MvPolynomial.eval₂ e y W.polynomial = 0 := by
  have hBaseChangePoly : (W.baseChange AlgNumbers).polynomial = MvPolynomial.map (algebraMap K AlgNumbers) W.polynomial :=
    map_polynomial W (algebraMap K AlgNumbers)
  constructor
  · intro h
    refine h _ 3 (weierstrass_polynomial_is_homogeneous W) fun a => ?_
    rw [← MvPolynomial.eval_map, ← hBaseChangePoly]
    exact (nonsingular_point_out a).1
  · intro h p d hp hp0
    have hBaseChangeDvd : (W.baseChange AlgNumbers).polynomial ∣ MvPolynomial.map (algebraMap K AlgNumbers) p :=
      hVanishing18 _ fun y' hy' => by
        obtain ⟨a, c', rfl⟩ := exists_point_smul_eq hsmooth y' hy'
        rw [MvPolynomial.eval_map, Torsion5.eval2_homogeneous_smul _ hp, hp0, mul_zero]
    have hPolyNeZero : W.polynomial ≠ 0 := fun h0 => hprime.ne_zero (by rw [hBaseChangePoly, h0, map_zero])
    rw [hBaseChangePoly] at hBaseChangeDvd
    obtain ⟨q, rfl⟩ := dvd_of_map_dvd hPolyNeZero hBaseChangeDvd
    rw [MvPolynomial.eval₂_mul, h, zero_mul]

end EllipticAbelianVariety

open EllipticAbelianVariety AbelianVarietyArithmetic in
theorem elliptic_abelian_variety : EllipticAbelianVariety := by
  intro baseParam auxParam K _ W _
  haveI : (W.baseChange AlgNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgNumbers)).IsElliptic
  obtain ⟨hprime, hVanishing18, hsmooth, hTorsionCard2⟩ := auxParam (W.baseChange AlgNumbers)
  obtain ⟨A, c, θ, -, -, hA⟩ :=
    (elliptic_projective_data hprime hVanishing18 hsmooth).exists_abelian_variety_of_sub_law
      (baseParam (W.baseChange AlgNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, dim_eq_one_of_equiv_elliptic A θ hTorsionCard2, fun R _ e y hy =>
    (hA R e y hy).trans (forall_homog_eval_eq_zero_iff hprime hVanishing18 hsmooth e y)⟩

end ArithmeticCore.AbelianHeights2.Dual
