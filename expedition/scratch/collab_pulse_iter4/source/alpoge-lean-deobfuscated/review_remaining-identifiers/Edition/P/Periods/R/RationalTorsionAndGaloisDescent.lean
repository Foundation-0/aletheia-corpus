/- Reading edition
Descends Galois-fixed geometric points and constructs abelian varieties with full rational
n-torsion to rule out torsion bounds independent of field degree.
-/

import P.Periods.C.ConditionalUniformTorsionBounds
import P.Periods.A.AlgebraicPeriodLatticeRealization
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.F.FiniteTorsionAndCommonGaloisSupport

namespace PeriodLatticeRealization

open AbelianVarietyGalois IntermediateField CategoryTheory AlgebraicGeometry Limits

def GaloisFixedPointsRational : Prop := ∀ (K : ComplexSubfield) (A : AbelianVariety3 K) (P : GeometricPoint2 A), (∀ s : absoluteGaloisGroup K, s • P = P) →
  ∃ Q : CoordinateFamily A (RingHom.id K), CoordinateFamily.map A (algebraMap K AlgNumbers) rfl Q = P

def ExistsFullRationalTorsion : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety3 K), dim A = g ∧
  {P : CoordinateFamily A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def NoDegreeIndependentTorsionBound : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ TorsionCardinalityBound g d t

theorem galois_fixed_point_descent : GaloisFixedPointsRational := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgNumbers)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.schemeHom x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.schemeHom (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.schemeHom := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgNumbers) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := AbelianVarietyArithmetic.AlgebraicNumberDescent.mem_base_of_galois_fixed K fun s => by
    have k : specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom = P.schemeHom := congrArg CoordinateFamily.schemeHom (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of AlgNumbers => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), CoordinateFamily.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of AlgNumbers => f y) hab)))
  · change specMap2 (algebraMap K AlgNumbers) ≫ Spec.map c ≫ j = P.schemeHom
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : AbelianVariety3 K) (i : L →+* R)

noncomputable def baseChange8 : AbelianVariety3 L where
  X := (Over.pullback (specMap2 j)).obj A.X
  grp := ((Over.pullback (specMap2 j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specMap2 j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specMap2 j)))

theorem exists_points_baseChange_equiv : ∃ u : CoordinateFamily A (i.comp j) ≃+ CoordinateFamily (baseChange8 j A) i,
    ∀ P, (u P).schemeHom ≫ pullback.fst A.X.hom (specMap2 j) = P.schemeHom := by
  have comp : specMap2 (i.comp j) = specMap2 i ≫ specMap2 j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (specMap2 j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specMap2 i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : CoordinateFamily A (i.comp j) →+ CoordinateFamily (baseChange8 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specMap2 j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specMap2 j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (baseChange8 j A).X) ..)
  have fst (P) : (u P).schemeHom ≫ pullback.fst A.X.hom (specMap2 j) = P.schemeHom := by
    change (pullback.lift (𝟙 _) (specMap2 i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => CoordinateFamily.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.schemeHom ≫ pullback.fst A.X.hom (specMap2 j)) ?_),
      CoordinateFamily.ext (pullback.hom_ext (fst _) ((Over.w (CoordinateFamily.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.schemeHom ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specMap2 j) (Over.w Q.hom)).trans comp.symm

end

theorem encard_torsion_eq {K : ComplexSubfield} (A : AbelianVariety3 K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : GeometricPoint2 A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : GeometricPoint2 A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (Torsion5.geometric_divisibility_and_torsion K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem encard_rational_torsion_eq_of_fixed {K : ComplexSubfield} (A : AbelianVariety3 K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : GeometricPoint2 A, n • P = 0 → ∀ s : absoluteGaloisGroup K, s • P = P) :
    {P : CoordinateFamily A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : CoordinateFamily A (RingHom.id K) →+ GeometricPoint2 A := CoordinateFamily.map A (algebraMap K AlgNumbers) rfl
  have inj : Function.Injective f := Hypotheses.map_injective_of_field ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K AlgNumbers) (algebraMap K AlgNumbers) rfl
  rw [← encard_torsion_eq A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := galois_fixed_point_descent K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem exists_full_rational_torsion : ExistsFullRationalTorsion := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := exists_period_lattice_realization g
  obtain ⟨Z, hZ⟩ := Hypotheses.GeometricPointStabilizers.exists_common_finite_support (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (encard_torsion_eq A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set AlgNumbers)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : ComplexSubfield := K ⊔ adjoin ℚ (Z : Set AlgNumbers)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : GeometricPoint2 A ≃+ GeometricPoint2 (baseChange8 j A), _ := exists_points_baseChange_equiv j A (algebraMap L AlgNumbers)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have hDimEq : dim (baseChange8 j A) = dim A := by
    have e := encard_torsion_eq (baseChange8 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, encard_torsion_eq A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, baseChange8 j A, hDimEq, hDimEq ▸ encard_rational_torsion_eq_of_fixed _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ P.schemeHom = P.schemeHom := congrArg Hypotheses.CoordinateFamily.schemeHom
    (hZ ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine CoordinateFamily.ext (pullback.hom_ext ?_ ((Over.w (CoordinateFamily.hom _)).trans (Over.w (CoordinateFamily.hom _)).symm))
  exact ((Category.assoc (specMap2 (s.1 : AlgNumbers →+* AlgNumbers)) _ _).trans
    (congrArg (specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem no_degree_independent_torsion_bound : NoDegreeIndependentTorsionBound := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := exists_full_rational_torsion g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end PeriodLatticeRealization
