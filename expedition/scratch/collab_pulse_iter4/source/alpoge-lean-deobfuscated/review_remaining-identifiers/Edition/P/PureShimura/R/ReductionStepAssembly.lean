/- Reading edition
Combines group, chart compatibility, fiber witness and further inputs to establish the
reduction statement.
-/

import P.PureShimura.W.WittFamilyEquivalenceAndChartPoints
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartAutomorphismCompatibility
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q T : CoordinateFamily e} {y y' : Vec2 D.n ℝ} {α : SquareMatrix D.n ℚ}
  {a a' η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {c c' : GaussianRayAgreement e.w C e.s 3} {h h' : SquareMatrix e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem reduction_step_of_inputs (grp : GroupStructureAndHeckeTori) (hGroupInput2 : RationalAutomorphismActsOnCharts) (output : boundedFiberWitnesses) (levelSubgroupEtaleReduction_holds : LevelSubgroupEtaleReduction) (frobeniusLift_package_of_inputs : LiftAdmissibleAndUnique) (fb : FrobeniusStructureUnique) (exists_decomp4 : FiniteGrowthAlgebra.iwasawaDecompStatement) : IsogenyRelationAxioms := fun D C g selectionMatrix => by
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, hGroupInput2⟩ := hGroupInput2 D C g selectionMatrix
  obtain ⟨baseCost, -, frobeniusLift_package_of_inputs⟩ := frobeniusLift_package_of_inputs D C g selectionMatrix
  obtain ⟨fbCost, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨liftCost, -, exists_decomp4⟩ := exists_decomp4 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + baseCost + fbCost + liftCost + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨hGrpBase, G2, hGrpSpec, -⟩ := grp p e he (by omega)
  replace hGroupInput2 := hGroupInput2 p e he (by omega)
  replace frobeniusLift_package_of_inputs := frobeniusLift_package_of_inputs p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := liftCondition_of_denominator_bounds hGrpSpec
  refine ⟨fun P o => ?_, fun P Q => ⟨eq_symm, fun r => ⟨rel_symm h3 r, fun T t => t.elim (trans6 h3 r) fun t => ?_,
    fun η => rel_mul_right h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => exists_rel_of_close_reduction h3 u (close_reductions_iff.1 t),
      fun Q => eq_of_rel_same_chart h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := cast_val_of_dvd (u.preserves_of_rel o.1)
    obtain ⟨F, v⟩ := exists_eq_of_related_left (P := (⟨y, a, (1 : SquareMatrix e.s.N ℂ) * E⟩ : CoordinateFamily e)) u
    have t := heightBound_of_chart m v k w
    refine ⟨cartan_embedding u u k (hRNonneg3.refl2 (u.preserves_of_rel o.1)), ⟨F, c, x, t⟩, ?_, fun η => eq_one_of_rel_mul_right h3 n o⟩
    obtain ⟨x', hxPrime⟩ := exists_close_lift_of_etale output levelSubgroupEtaleReduction_holds e.toLoc c.t ⟨c.eq_one_of_pow_eq_one_of_reduction, c.torsion_bound_of_projection_inputs⟩ c.intervalProjection2 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := exists_rel_of_close_reduction h3 t hxPrime ((1 : SquareMatrix e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := frobeniusLift_package_of_inputs 3 c m
    obtain ⟨-, hLocBound, -, hOutputMem, -⟩ := output.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ fact_prime (by omega) (coe_add_le_add2 _) _ _ _ (ok φ l).1 _ e.frobeniusOnValuationRing x' hLocBound hOutputMem
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((hCofWeight p e.H e.μ e.W * g).map e.W.subtype)⁻¹, cartan_embedding (related_of_eq s :) (related_of_eq s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, hCofWeight, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans (eq_symm t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
    exact exists_chartPoint_of_lift h3 n u.1 (eq_mul_right w η) (gen_mul_mem k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := exists_close_reduction_of_rel h3 u r v
    exact ⟨x'', h'', s, close_reductions_iff.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := chartPoint_exists_witness u
  obtain ⟨y', a', E', w', k', o'⟩ := chartPoint_exists_witness v
  obtain ⟨d, cd, α, hk, (rfl : y' = translateWitt α y), (rfl : a' = auxWidth p α * (a * η)), f⟩ := eq_trans (eq_symm (eq_mul_right w η)) w'
  obtain ⟨j, -, fl, t⟩ := translationBound_of_isogeny h3 u.1 v.1 cd hk o o'
  have hKMem : ∀ k ∈ levelCongruenceSet D p 3, k ∈ e.hImageMem4 := fun k u => ⟨1, 1, k, u, absoluteHeight_self, by rw [adelic_map_one, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [rat_cast_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (hGrpBase e.hImageMem4 (.inl (.inr rfl))).2
  have s := (I _ (hKMem a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, inner_frame_apply_eq_matrix_sum⟩ := (I _ (hKMem _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, gen_mul_inv h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := inner_frame_apply_eq_matrix_sum c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := hGroupInput2 _ _ (isogeny_trans (admissible_inv hk₀) hk) (by rwa [adelic_map_mul, f₀, ← mul_assoc, padic_inv_mul_of_admissible hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (exists_decomp4 ⊤ ℂ e.w.V (bound_of_lt_prime e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    left_cancel_of_onChart o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [left_cancel_of_onChart o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec,
        ← mul_assoc, admissible_mul_inv hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end PureShimura2.LatticeModel.A
