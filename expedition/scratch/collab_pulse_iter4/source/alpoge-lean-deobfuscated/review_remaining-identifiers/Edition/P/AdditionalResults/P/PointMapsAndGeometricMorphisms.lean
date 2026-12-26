/- Reading edition
Relates additive maps on algebraic points to morphisms of base changed abelian varieties
using reducedness, agreement on points, and torsion coordinates.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements
import P.AdditionalResults.G.GroupObjectHomFromPointMaps

set_option autoImplicit false
namespace TorsionPoints2.P.GeometricPointMaps
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative Limits MonoidalCategory
open PeriodLatticeRealization (UniformizationData symplecticIndex IsGeometricHom)
variable {K : Ground2} {A B : AbelianVariety2 K} {e : Algebraic2 →+* ℂ} {g g' : ℕ} {F : UniformizationData (mollify A) e g} {F' : UniformizationData (mollify B) e g'}
  {φ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B)} {a : Matrix (symplecticIndex g') (symplecticIndex g) ℤ}

theorem inj (A : AbelianVariety2 K) (e : Algebraic2 →+* ℂ) : Function.Injective (AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ _) :=
  Hypotheses.map_injective_of_field ⟨A.X, A.grp, A.proper, A.integral⟩ e rfl
theorem tor (h : IsUniformizedHom F F' φ a) (n : ℕ+) (m : symplecticIndex g → ℤ) : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n :=
  inj B e (by
    rw [h _ (fun i => m i / n) ((F.map_torsion _).trans (by simp)), F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc])
theorem nsmul_eq_zero_of_mem_kernel (h : IsUniformizedHom F F' φ a) {n : ℕ} (i : HasScaledLeftInverse a n) {P : AbelianVarietyGalois.GeometricPoint2 (mollify A)} (z : φ P = 0) : n • P = 0 := by
  obtain ⟨-, b, hb⟩ := i
  obtain ⟨w, hw⟩ := F.uniformization2.surj (AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl P)
  obtain ⟨x, rfl⟩ := F.periodLattice4.2.2 w
  obtain ⟨m, hm⟩ := (F'.kernel _).1 ((h P x hw.symm).symm.trans (by rw [z, _root_.map_zero]))
  have e1 : intMatrixCast4 ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.periodLattice4.2.1 (hm.trans (by simp))
  have e2 : intMatrixCast4 ℝ b * intMatrixCast4 ℝ a = n • 1 := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hb
    rw [map_nsmul, _root_.map_one] at this
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans this
  have hMulVec := congrArg (intMatrixCast4 ℝ b *ᵥ ·) e1
  simp only [mulVec_mulVec, e2, smul_mulVec, one_mulVec] at hMulVec
  refine inj A e ?_
  rw [map_nsmul, ← hw, ← map_nsmul, _root_.map_zero, F.kernel]
  refine ⟨b *ᵥ m, (mulVec_smul _ n _).symm.trans (congrArg _ (funext fun i => ?_))⟩
  simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMulVec i)
theorem spec_map_id2 : specMap2 (RingHom.id Algebraic2) = 𝟙 _ := by simp [specMap2]
theorem hom_ext_of_agree_on_points {X : CategoryTheory.Over (Spec (.of Algebraic2))} (h1 : LocallyOfFiniteType X.hom) (h2 : AlgebraicGeometry.IsReduced X.left) (f f' : X ⟶ (baseChangedGroupObject B).X)
    (h : ∀ P : CategoryTheory.Over.mk (specMap2 (RingHom.id Algebraic2)) ⟶ X, P ≫ f = P ≫ f') : f = f' := by
  have := B.proper
  have : IsSeparated (baseChangedGroupObject B).X.hom := (inferInstance : IsSeparated (pullback.snd B.X.hom (specMap2 (algebraMap K Algebraic2))))
  exact CategoryTheory.Over.OverMorphism.ext (Hypotheses.GeometricBaseChange.eq_of_eq_on_rational_sections X.hom (baseChangedGroupObject B).X.hom ((CategoryTheory.Over.w f).trans (CategoryTheory.Over.w f').symm) fun s hs =>
    congrArg (fun z : CategoryTheory.Over.mk (specMap2 (RingHom.id Algebraic2)) ⟶ (baseChangedGroupObject B).X => z.left) (h (CategoryTheory.Over.homMk s (hs.trans spec_map_id2.symm))))
theorem fiber_and_square_reduced_finite_type {X S : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ S) (s : Spec (.of k) ⟶ S) (h1 : IsProper f) (h2 : GeometricallyIntegral f) :
    (LocallyOfFiniteType (pullback.snd f s) ∧ AlgebraicGeometry.IsReduced (pullback f s)) ∧
      LocallyOfFiniteType (pullback.fst (pullback.snd f s) (pullback.snd f s) ≫ pullback.snd f s) ∧
        AlgebraicGeometry.IsReduced (pullback (pullback.snd f s) (pullback.snd f s)) := by
  have : AlgebraicGeometry.IsIntegral (pullback f s) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.snd f s) (pullback.snd f s)) := inferInstance
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
theorem reduce2 (A : AbelianVariety2 K) : (LocallyOfFiniteType (baseChangedGroupObject A).X.hom ∧ AlgebraicGeometry.IsReduced (baseChangedGroupObject A).X.left) ∧
    LocallyOfFiniteType ((baseChangedGroupObject A).X ⊗ (baseChangedGroupObject A).X).hom ∧ AlgebraicGeometry.IsReduced ((baseChangedGroupObject A).X ⊗ (baseChangedGroupObject A).X).left :=
  fiber_and_square_reduced_finite_type A.X.hom (specMap2 (algebraMap K Algebraic2)) A.proper A.integral
section
variable (u : GeometricPoint2 A ≃* PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A))
noncomputable def toGeometricPoint3 (P : AbelianVarietyGalois.GeometricPoint2 (mollify A)) : PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A) := u P.hom
theorem to_geometric_point_add (P Q : AbelianVarietyGalois.GeometricPoint2 (mollify A)) : toGeometricPoint3 u (P + Q) = toGeometricPoint3 u P * toGeometricPoint3 u Q := _root_.map_mul u P.hom Q.hom
theorem to_geometric_point_nsmul (n : ℕ) (P : AbelianVarietyGalois.GeometricPoint2 (mollify A)) : toGeometricPoint3 u (n • P) = toGeometricPoint3 u P ^ n := _root_.map_pow u P.hom n
theorem to_geometric_point_zero : toGeometricPoint3 u 0 = 1 := _root_.map_one u
theorem to_geometric_point_bijective : Function.Bijective (toGeometricPoint3 u) := u.bijective
theorem geometric_point_comp_snd (P : AbelianVarietyGalois.GeometricPoint2 (mollify A)) : (toGeometricPoint3 u P).left ≫ pullback.snd A.X.hom (specMap2 (algebraMap K Algebraic2)) = 𝟙 _ :=
  (CategoryTheory.Over.w (toGeometricPoint3 u P)).trans spec_map_id2
end
variable {u : GeometricPoint2 A ≃* PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject A)} {u' : GeometricPoint2 B ≃* PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject B)} (hu : IsBaseChangeCompatible u) (hu' : IsBaseChangeCompatible u')
include hu hu'
theorem exists_morphism_of_point_map (h : IsGeometricHom φ) : ∃ f : baseChangedGroupObject A ⟶ baseChangedGroupObject B, ∀ P, toGeometricPoint3 u P ≫ f.hom.hom = toGeometricPoint3 u' (φ P) := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : (baseChangedGroupObject A).X ⟶ (baseChangedGroupObject B).X, f.left ≫ pullback.fst B.X.hom (specMap2 (algebraMap K Algebraic2)) = m :=
    ⟨CategoryTheory.Over.homMk (pullback.lift m (pullback.snd _ _) h1) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  subst hf
  have k : ∀ P, toGeometricPoint3 u P ≫ f = toGeometricPoint3 u' (φ P) := fun P => CategoryTheory.Over.OverMorphism.ext (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((h2 P (toGeometricPoint3 u P).left (hu P.hom) (geometric_point_comp_snd u P)).symm.trans (hu' (φ P).hom).symm))
    ((CategoryTheory.Over.w (toGeometricPoint3 u P ≫ f)).trans (CategoryTheory.Over.w (toGeometricPoint3 u' (φ P))).symm))
  obtain ⟨f', rfl⟩ := exists_hom_of_mul_comp (CategoryTheory.Over.mk (specMap2 (RingHom.id Algebraic2))) f
    (hom_ext_of_agree_on_points (inferInstance : LocallyOfFiniteType (𝟙 (Spec (.of Algebraic2)))) (inferInstance : AlgebraicGeometry.IsReduced (Spec (.of Algebraic2))))
    (hom_ext_of_agree_on_points (reduce2 A).2.1 (reduce2 A).2.2) fun P Q => by
      obtain ⟨P, rfl⟩ := (to_geometric_point_bijective u).2 P
      obtain ⟨Q, rfl⟩ := (to_geometric_point_bijective u).2 Q
      rw [← to_geometric_point_add, k, k, k, _root_.map_add, to_geometric_point_add]
  exact ⟨f', k⟩
theorem curve_valuation_ratio_cases (f : baseChangedGroupObject A ⟶ baseChangedGroupObject B) : ∃ φ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B), IsGeometricHom φ ∧ ∀ P, toGeometricPoint3 u P ≫ f.hom.hom = toGeometricPoint3 u' (φ P) := by
  choose ψ k using fun P => (to_geometric_point_bijective u').2 (toGeometricPoint3 u P ≫ f.hom.hom)
  refine ⟨AddMonoidHom.mk' ψ fun P Q => (to_geometric_point_bijective u').1 (by rw [to_geometric_point_add, k, k, k, to_geometric_point_add, mul_comp_hom]),
    ⟨f.hom.hom.left ≫ pullback.fst B.X.hom (specMap2 (algebraMap K Algebraic2)), ?_, fun P s s1 s2 => ?_⟩, fun P => (k P).symm⟩
  · have w : f.hom.hom.left ≫ pullback.snd B.X.hom (specMap2 (algebraMap K Algebraic2)) =
        pullback.snd A.X.hom (specMap2 (algebraMap K Algebraic2)) := CategoryTheory.Over.w f.hom.hom
    exact (Category.assoc _ _ _).trans ((whisker_eq _ pullback.condition).trans ((Category.assoc _ _ _).symm.trans (eq_whisker w _)))
  · obtain rfl : s = (toGeometricPoint3 u P).left := pullback.hom_ext (s1.trans (hu (AbelianVarietyGalois.CoordinateFamily.hom (A := mollify A) P)).symm) (s2.trans (geometric_point_comp_snd u P).symm)
    exact (hu' (ψ P).hom).symm.trans ((eq_whisker (congrArg (fun z : PointsOverEmbedding (RingHom.id _) (baseChangedGroupObject B) => z.left) (k P)) _).trans
      (Category.assoc _ _ _))
end TorsionPoints2.P.GeometricPointMaps

open CategoryTheory MonObj Matrix Multiplicative TorsionPoints2.P.GeometricPointMaps in
theorem TorsionPoints2.P.supplementary_consequence_of_linear (lin : TorsionPoints2.UniformizedHomMatrixCorrespondence) : TorsionPoints2.UniformizationHomDuality := by
  rintro K _ A B e g g' Φ Φ' u u' ⟨F, j, -, t⟩ ⟨F', j', -, t'⟩ hu hu'
  obtain ⟨l1, hLin⟩ := lin K A B e g g' F F'
  have hCompat : ∀ {f : baseChangedGroupObject A ⟶ baseChangedGroupObject B} {φ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B)} {a}, (∀ P, toGeometricPoint3 u P ≫ f.hom.hom = toGeometricPoint3 u' (φ P)) →
      IsUniformizedHom F F' φ a → IsTorsionCompatible (Φ.up u) (Φ'.up u') f a := fun {f φ a} h r n p => by
    obtain ⟨m, rfl⟩ := (ZMod.intCast_surjective (n := n)).comp_left p
    have : intMatrixCast4 (ZMod n) a *ᵥ (fun i => (m i : ZMod n)) = fun i => ((a *ᵥ m) i : ZMod n) := funext fun i => by simp [mulVec, dotProduct]
    show u (Φ.t n (ofAdd fun i => (m i : ZMod n))) ≫ f.hom.hom = u' (Φ'.t n (ofAdd (intMatrixCast4 (ZMod n) a *ᵥ fun i => (m i : ZMod n))))
    rw [this, t, t', ← tor r]
    exact h _
  refine ⟨fun f => ?_, fun a m => ?_, fun f f' a h h' => ?_, fun f f' => ?_⟩
  · obtain ⟨φ, p, h⟩ := curve_valuation_ratio_cases hu hu' f
    obtain ⟨a, c, r⟩ := hLin φ p
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s m => by
      rw [Subgroup.mem_bot.1 m, _root_.map_one, _root_.map_one, Matrix.mul_one, Matrix.one_mul]⟩, hCompat h r, fun n i P z => ?_⟩
    obtain ⟨P, rfl⟩ := (to_geometric_point_bijective u).2 P
    rw [← to_geometric_point_nsmul, nsmul_eq_zero_of_mem_kernel r i ((to_geometric_point_bijective u').1 (((h P).symm.trans z).trans (to_geometric_point_zero u').symm)), to_geometric_point_zero]
  · obtain ⟨φ, p, r⟩ := l1 a (by rw [← j, ← j']; exact m.1)
    obtain ⟨f, h⟩ := exists_morphism_of_point_map hu hu' p
    exact ⟨f, hCompat h r⟩
  · obtain ⟨φ, p, k⟩ := curve_valuation_ratio_cases hu hu' f
    obtain ⟨φ', p', k'⟩ := curve_valuation_ratio_cases hu hu' f'
    have q : ∀ P : AbelianVarietyGalois.GeometricPoint2 (mollify A), IsOfFinAddOrder P → φ P = φ' P := fun P o => by
      obtain ⟨n, n0, z⟩ := o.exists_nsmul_eq_zero
      obtain ⟨x, hx⟩ := ((Φ.tEmbedding ⟨n, n0⟩).2 P.hom).2 z
      have : u (Φ.t ⟨n, n0⟩ x) ≫ f.hom.hom = u (Φ.t ⟨n, n0⟩ x) ≫ f'.hom.hom := (h ⟨n, n0⟩ x.toAdd).trans (h' ⟨n, n0⟩ x.toAdd).symm
      rw [hx] at this
      exact (to_geometric_point_bijective u').1 ((k P).symm.trans (this.trans (k' P)))
    obtain rfl : φ = φ' := PeriodLatticeRealization.geometric_hom_ext_on_torsion p p' q
    refine hLimit4 (hom_ext_of_agree_on_points (reduce2 A).1.1 (reduce2 A).1.2 _ _ fun P => ?_)
    obtain ⟨P, rfl⟩ := (to_geometric_point_bijective u).2 P
    exact (k P).trans (k' P).symm
  · obtain ⟨φ, p, k⟩ := curve_valuation_ratio_cases hu hu' f
    obtain ⟨φ', p', k'⟩ := curve_valuation_ratio_cases hu hu' f'
    obtain ⟨f'', h⟩ := exists_morphism_of_point_map hu hu' (φ := φ + φ') (Hypotheses.IsAlgebraicPointMap.add p p')
    refine ⟨f'', hom_ext_of_agree_on_points (reduce2 A).1.1 (reduce2 A).1.2 _ _ fun P => ?_⟩
    obtain ⟨P, rfl⟩ := (to_geometric_point_bijective u).2 P
    rw [MonObj.comp_mul, h, k, k', AddMonoidHom.add_apply, to_geometric_point_add]
