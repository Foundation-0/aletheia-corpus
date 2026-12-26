/- Reading edition
Shows that chart coordinates of a point are preserved under ring homomorphisms and are
never identically zero, then derives the residue embedding extension statement.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.AdditionalResults.S.SchemeSectionEvalAndCoords

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height CategoryTheory AlgebraicGeometry ArithmeticThetaSystem

namespace PointThetaCorrespondence

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {m : ℕ}

def toProjectiveCoordCover3 (c : importedCharts A.X (Fin m)) : ProjectiveCoordCover A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem chart_coordinates_map (c : importedCharts A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : CoordinateFamily A (RingHom.id K)} {y : Fin m → K} (h : c.IsChartCoordinates P.schemeHom y) :
    c.IsChartCoordinates (CoordinateFamily.map A ψ (RingHom.comp_id ψ) P).schemeHom fun i => ψ (y i) :=
  ProjectiveCoordCover.FieldInequalityAt.map (toProjectiveCoordCover3 c) ψ h

theorem chart_coordinates_ne_zero (c : importedCharts A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.IsChartCoordinates P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem map_injective12 (c : importedCharts A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (CoordinateFamily.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := toProjectiveCoordCover3 c
  obtain ⟨x, hx⟩ := c'.exists_coords_of_local_ring P.schemeHom
  obtain ⟨y, hy⟩ := c'.exists_coords_of_local_ring Q.schemeHom
  have e : specMap2 ψ ≫ P.schemeHom = specMap2 ψ ≫ Q.schemeHom := congrArg CoordinateFamily.schemeHom h
  have hy' := ProjectiveCoordCover.FieldInequalityAt.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul c' (ProjectiveCoordCover.FieldInequalityAt.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => chart_coordinates_ne_zero c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.FieldInequalityAt P.schemeHom y := (ProjectiveCoordCover.FieldInequalityAt.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact CoordinateFamily.ext (congrArg (fun f => f.left) (ProjectiveCoordCover.FieldInequalityAt.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end PointThetaCorrespondence

open PointThetaCorrespondence in
theorem point_heights_of_theta_law : QuarticFormLawMatch → PointThetaCorrespondence := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have hSurj5 := hu.surj
  set ι := e.comp (algebraMap K AlgNumbers)
  let mappedFamily := CoordinateFamily.map A ι (RingHom.comp_id ι)
  have hPointMap : ∀ Q, (mappedFamily Q).schemeHom = specMap2 ι ≫ Q.schemeHom := fun Q => rfl
  have hCoverSurj : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := hSurj5 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.siegelProof.exists_differential_equiv_rat
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.coverEq, hR]⟩
  obtain ⟨a, ha⟩ := hCoverSurj (mappedFamily P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = mappedFamily (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = mappedFamily (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).schemeHom
    rw [ha, hPointMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).schemeHom = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => map_injective12 c ι (h.trans (map_zero mappedFamily).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.unitFactor2 (j • a)
    have k₂ := Z.unitFactor2 (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, hvEq⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover3 c) (chart_coordinates_map c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (ProjectiveCoordCover.FieldInequalityAt.smul (toProjectiveCoordCover3 c) (chart_coordinates_map c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun hvEq l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [ThetaCoordinateUniformization.fourFormProduct, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [chart_coordinates_ne_zero c hy, chart_coordinates_ne_zero c hy',
          chart_coordinates_ne_zero c hy, chart_coordinates_ne_zero c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end PeriodLatticeRealization.ConcreteEstimates
