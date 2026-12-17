/- Reading edition
Uses a decomposition of bounded data into irreducible factors to bound coordinates of
sums, bound dimensions of independent invariant forms, show vanishing from small points,
and assemble block diagonal factorization.
-/

import P.SpecialPoints.P.ProductDecompositionOfDomains
import P.SpecialPoints.C.ComplexityBoundBookkeeping

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms)
open Setup6 (standardProductBasis constantLift scale2 segmentProfile toPoint2)
variable {F : ℕ → ℕ}

theorem singleton_base_criterion (g : MonotoneWithAckermannLowerBound F) (dec : BoundedIrreducibleDecomposition F) {D : Datum2} {R : ℕ} (sd : isBoundedDatum D R) : ∃ (m : ℕ) (E : Fin m → Datum2) (π : _) (ι : _), IsProductDecomp D E π ι ∧
    ∀ j, isBoundedDatum (E j) (A 2 (F R)) ∧ ReducedFourVertexData (F R) (π j) ∧ ReducedFourVertexData (F R) (ι j) ∧ (E j).n ≤ F R := by
  obtain ⟨m, E, π, ι, a, b⟩ := dec D R sd
  choose a1 a2 a3 hMulLeftLe ack_iterate_bound hGrowth10 a7 using a
  have s := isBoundedDatum_mono3 sd (le_apply_of_ground_relation g R)
  refine ⟨m, fun j => EntrywiseAnalyticAt.P.channelSide (smooth_hypersurfaces_result (ack_iterate_bound j) base_point_mem_domain), π, ι, ⟨fun j => ⟨fun e => (a2 j).1 ?_, (a2 j).2⟩, fun j => ⟨(ack_iterate_bound j).1, fun y u =>
    (EntrywiseAnalyticAt.P.rebased_domain_eq _).ge (smooth_hypersurfaces_result (ack_iterate_bound j) u)⟩, hGrowth10, fun i j => a7 j i, fun y u => (Finset.sum_congr rfl fun j _ =>
      (ModularFunctionBounds.GradedRelations.reindexRat_mul _ _ _).symm).trans (b y u), fun _ => rfl⟩, fun j => ⟨⟨Setup6.hundred_le_lam s.1, (isBoundedDatum_mono3 (a1 j) (le_ack_iterate2 2 _)).2.1,
        bounded_coords_map s.1 s.2.1.1 (a3 j) s.2.2⟩, a3 j, hMulLeftLe j, (a1 j).2.1.1⟩⟩
  obtain ⟨v, -, k, -⟩ := ((fourPermutations (E j)).2.2.2.2 _ (smooth_hypersurfaces_result (ack_iterate_bound j) base_point_mem_domain)).2.2.1 _ base_point_mem_domain
  rw [k, show realMatrix (π j) *ᵥ D.y₀ = 0 from e, mulVec_zero]

variable {D : Datum2} {m : ℕ} {E : Fin m → Datum2} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {B : ℕ} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (g : MonotoneWithAckermannLowerBound F) (c : IsProductDecomp D E π ι) (sd : isBoundedDatum D B)
  (h : ∀ j, BoundedFormData F (E j) (F (F B)) ∧ ReducedFourVertexData (F B) (π j) ∧ ReducedFourVertexData (F B) (ι j) ∧ (E j).n ≤ F B)
theorem bounded_coords_of_sum_embedding {R} {x : ∀ j, Vec2 (E j).n ℝ} (b : ScaleAtLeast65536 R) (l : m ≤ R) (h : ∀ j, hasBoundedCoords ℝ (A 2 R) (realMatrix (ι j) *ᵥ x j)) :
    hasBoundedCoords ℝ (A 3 R) (toOptionMvPolynomial ι x) := fun i => by
  have := weight_sum (f := fun j => (realMatrix (ι j) *ᵥ x j) i.1) (Setup6.hundred_le_lam (j := 2) b) (standardProductBasis ((Fintype.card_fin _).trans_le l)) fun j => h j i
  rwa [ack_iterate_comp, ← Finset.sum_apply] at this
section
include cn tensor2 g c sd h
theorem exists_finite_expansion {Γ} (l : GradingRep D Γ B) (k j) : ∃ (Γ' : _) (T : Finset _) (s : _ → _ → ℂ), GradingRep (E j) Γ' (F (F B)) ∧ ↑T ⊆ (E j).X ∧
    T.card ≤ F (F (F B)) * (k + 1) ^ domainComplexDimension (E j) ∧ (∀ t, s t ∈ CorrespondenceActsOnThetaBases (E j) Γ' k) ∧ ∀ f ∈ CorrespondenceActsOnThetaBases D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) →
      (fun t => f (toOptionMvPolynomial ι (update x j t))) ∈ CorrespondenceActsOnThetaBases (E j) Γ' k ∧ f (toOptionMvPolynomial ι x) = ∑ t ∈ T, f (toOptionMvPolynomial ι (update x j t)) * s t (x j) := by
  have b := (isBoundedDatum_mono3 sd (le_apply_of_ground_relation g B)).1
  obtain ⟨Γ', l', t⟩ := c.certificateBoxes (fun j => factorial_mul_mem_int (h j).2.1) (fun j => factorial_mul_mem_int (h j).2.2.1) cn tensor2 (Nat.factorial_pos _) l j
  have d := toPoint2 b (j := 0) le_rfl
  replace l' := subgroup_bound_mono l' (toF g (segmentProfile b (standardProductBasis (le_apply_of_ground_relation g B)) (scale2 b (segmentProfile b (constantLift b (by omega)) (segmentProfile b d d))
    (scale2 b (standardProductBasis (h j).2.2.2) (constantLift b (by omega))))))
  obtain ⟨T, s, t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := wittVariables (CorrespondenceActsOnThetaBases (E j) Γ' k) (E j).X fun n f p q => (h j).1.dim _ le_rfl Γ' k n f l' (fun i => swapLabel.2 (p i)) q
  exact ⟨Γ', T, s, l', t1, t2, hEstimate13, fun f p x q => ⟨t k f p x q, by simpa only [update_eq_self] using zilber_pink_of_orthogonal_to_both _ (t k f p x q) _ (q j)⟩⟩
theorem dimension_bound_of_independent_forms {Γ k n} {f : _ → Fin n → ℂ} (l : GradingRep D Γ B) (p : ∀ i, coefficientSpace D Γ 1 k (f · i)) (q : LinearIndependentCoords D f) :
    n ≤ hxPolar F B * (k + 1) ^ domainComplexDimension D := by
  choose Γ' T s _ t1 t2 _ zilber_pink_of_orthogonal_to_both using exists_finite_expansion cn tensor2 g c sd h l k
  have b := isBoundedDatum_mono3 sd ((le_apply_of_ground_relation g B).trans ((le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _)))
  have : LinearIndependent ℂ fun i (t : ∀ j, T j) => f (toOptionMvPolynomial ι fun j => t j) i := Fintype.linearIndependent_iff.2 fun a z =>
    Fintype.linearIndependent_iff.1 q a (funext fun y => by
      have w : (∑ i, a i • (f · i)) ∈ CorrespondenceActsOnThetaBases D Γ k := sum_mem fun i _ => Submodule.smul_mem _ _ (swapLabel.1 (p i))
      have := eq_zero_of_vanishing_on_grid t1 (f := fun x => (∑ i, a i • (f · i)) (toOptionMvPolynomial ι x)) (fun j x u v => (zilber_pink_of_orthogonal_to_both j _ w x u).2.trans
        (Finset.sum_eq_zero fun t r => mul_eq_zero_of_left (v t r) _)) (fun x u => by
          simpa using congrFun z fun j => ⟨x j, u j⟩) _ fun j => smooth_hypersurfaces_result (c.h j) y.2
      simpa [show toOptionMvPolynomial ι (fun j => realMatrix (π j) *ᵥ y.1) = y from c.p _ y.2] using this)
  have := this.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_pi] at this
  refine (this.trans (Finset.prod_le_prod' fun j _ => (Fintype.card_coe _).trans_le (t2 j))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (le_iter_ninety_nine_of_le_iter g (scale2 b.1 (j := 0) le_rfl (c.card_le_dim.trans b.2.1.1))) (Nat.pow_le_pow_right k.succ_pos c.sum_le2)
theorem vanishing_of_vanish_on_small_points {Γ k f} (a : k ≤ B) (l : GradingRep D Γ B) (p : coefficientSpace D Γ 1 k f) (q : ∀ y, fiberTranslationCentralizer D (hxPolar F B) y → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  choose Γ' _ _ t0 _ _ _ zilber_pink_of_orthogonal_to_both using exists_finite_expansion cn tensor2 g c sd h l k
  have e := (le_apply_of_ground_relation g (F B)).trans (le_apply_of_ground_relation g _)
  have b := isBoundedDatum_mono3 sd ((le_apply_of_ground_relation g B).trans e)
  intro y hy
  rw [← c.p y hy]
  refine eq_zero_of_vanishing_on_grid (X := fun j => (E j).X) (T := fun j => {t | fiberTranslationCentralizer (E j) (F (F (F B))) t}) (fun j t u => u.1.1) (f := fun x => f (toOptionMvPolynomial ι x))
    (fun j x u v => ?_) (fun x u => q _ ⟨c.isSpecialPoint_prod fun j => (u j).1, bounded_coords_mono (bounded_coords_of_sum_embedding b.1 (c.card_le_dim.trans b.2.1.1) fun j =>
      bounded_coords_map b.1 ((h j).2.2.2.trans e) (rational_matrix_bound_mono (h j).2.2.1 e) (u j).2) (le_iter_ninety_nine_of_le_iter g (j := 3) le_rfl)⟩) _ fun j => smooth_hypersurfaces_result (c.h j) hy
  simpa only [update_eq_self] using (h j).1.growthBound_scale _ le_rfl _ k (a.trans ((le_apply_of_ground_relation g B).trans (le_apply_of_ground_relation g _))) _ (t0 j)
    (swapLabel.2 (zilber_pink_of_orthogonal_to_both j f (swapLabel.1 p) x u).1) v _ (u j)
theorem exists_subgroup_with_columns (hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion) (fg : ModularFunctionBounds.ProjectiveEmbeddingFromForms) (sr : ∀ j, HasCoordinateColumns F (E j) (F (F B))) {M} (lv : logT M B) :
    ∃ Γ ≤ D.level2 M, ∃ k r u, ModularEmbeddingData (r := r) (hxPolar F) D B Γ k u := by
  have b := (isBoundedDatum_mono3 sd (le_apply_of_ground_relation g B)).1
  have hd := fun j => factorial_mul_mem_int (h j).2.1
  have hd' := fun j => factorial_mul_mem_int (h j).2.2.1
  have d1 : (F B).factorial ≤ A 1 (F B) := toPoint2 b (j := 0) le_rfl
  have d0 := (F B).factorial_pos
  generalize (F B).factorial = d at hd hd' d0 d1
  have hProdPos := mul_pos lv.1 (mul_pos d0 d0)
  have d2 : d * d ≤ A 2 (F B) := segmentProfile b d1 d1
  have hMddLe : M * (d * d) ≤ A 3 (F B) := segmentProfile b (standardProductBasis (lv.2.2.trans (le_apply_of_ground_relation g B))) d2
  choose Γ l k r u s using fun j => sr j _ le_rfl (M * (d * d) * (d * d)) ⟨mul_pos hProdPos (mul_pos d0 d0),
    (lv.2.1.mul_right _).mul_right _, toF g (j := 4) (segmentProfile b hMddLe (Setup6.up d2))⟩
  choose a ha using fun j => Finset.dvd_prod_of_mem k (Finset.mem_univ j)
  have hPartitionLe := (le_apply_of_ground_relation g B).trans ((le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _))
  have hSdProp := isBoundedDatum_mono3 sd hPartitionLe
  have hCardLe : (Finset.univ : Finset (Fin m)).card ≤ F (F (F B)) := (Finset.card_fin m).trans_le (c.card_le_dim.trans hSdProp.2.1.1)
  have K0 : 0 < ∏ j, k j := Finset.prod_pos fun j _ => (s j).coordForm.2.1
  have hPowCardLe : F (F (F B)) ^ (Finset.univ : Finset (Fin m)).card ≤ A 1 (F (F (F B))) := scale2 hSdProp.1 (j := 0) le_rfl hCardLe
  have K1 := (Finset.prod_le_pow_card _ k _ fun j _ => le_of_add_le_left (s j).sz.2.1).trans hPowCardLe
  generalize ∏ j, k j = K at ha K0 K1
  have a0 : ∀ j, 0 < a j := fun j => Nat.pos_of_mul_pos_left (K0.trans_eq (ha j))
  have a1 := fun j => (Nat.le_mul_of_pos_left (a j) (s j).coordForm.2.1).trans ((ha j).ge.trans K1)
  have nz := fun y (hy : y ∈ D.X) j => ne_zero_of_height_dominated hOrderAux (s j).coordForm.2 (smooth_hypersurfaces_result (c.h j) hy)
  have hBoundFamily := fun j => relIndex_projected_le (S := AuxiliaryBounds (π j)) (K := D.level2 (M * (d * d))) (fun γ t => (c.down2 hd hd' lv.2.1 t j).imp fun _ v =>
    ⟨roundedWeight_le_scaled lv.2.1 v.1, v.2⟩) (s j).sz.1.2.1.ne'
  have e := (Fintype.equivFin (∀ j, Fin (a j) → Fin (r j))).symm
  have v1 : GradingRep D (D.level2 (M * (d * d)) ⊓ ⨅ j, projectedSubgroup (AuxiliaryBounds (π j)) (D.level2 (M * (d * d))) (Γ j)) (hxPolar F B) := by
    have t : (M * (d * d)) ^ D.n ^ 2 ≤ F (F B) :=
      toF g (j := 4) (scale2 b hMddLe (scale2 b (j := 2) (standardProductBasis (sd.2.1.1.trans (le_apply_of_ground_relation g B))) (constantLift b (by omega))))
    refine subgroup_bound_mono (grading_rep_of_bounded_index (Y := A 1 (F (F (F B)))) inf_le_left ?_ hProdPos (lv.2.1.mul_right _))
      (le_iter_ninety_nine_of_le_iter g (j := 2) (segmentProfile hSdProp.1 le_rfl (standardProductBasis (t.trans (le_apply_of_ground_relation g _)))))
    rw [Subgroup.inf_relIndex_left]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (hBoundFamily j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (hBoundFamily j).2.trans (s j).sz.1.2.2).trans hPowCardLe)⟩
  have v2 : Fintype.card (∀ j, Fin (a j) → Fin (r j)) ≤ A 3 (F (F (F B))) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_le_pow_card _ _ (A 2 (F (F (F B)))) fun j _ =>
      scale2 hSdProp.1 (standardProductBasis (le_of_add_le_right (s j).sz.2.1)) (a1 j)).trans (scale2 hSdProp.1 le_rfl (standardProductBasis hCardLe))
  refine ⟨_, inf_le_left.trans (roundedWeight_le_scaled (dvd_mul_right _ _)), K, _, fun y => productTensor a (fun j => u j (realMatrix (π j) *ᵥ y)) ∘ e,
    ⟨v1, le_iter_ninety_nine_of_le_iter g (j := 4) (Setup6.ad hSdProp.1 (Setup6.up K1) v2), fun B' t y p => ?_⟩,
    ⟨fun i => swapLabel.2 (And.intro ?_ fun γ t y hy => ?_), K0, fun j f p => ?_⟩, fun y hy y' hy' ⟨z, z0, p⟩ => ?_⟩
  · have t1 := g.mono t
    have hEstimate13 := g.mono (g.mono t1)
    choose n z z0 w using fun j => (s j).sz.2.2 _ (g.mono t1) _ ⟨map6 (c.h j) p.1, bounded_coords_mono (bounded_coords_map (b.trans t1)
      (sd.2.1.1.trans (t.trans (le_apply_of_ground_relation g _))) (rational_matrix_bound_mono (h j).2.1 t1) (bounded_coords_mono p.2 (le_apply_of_ground_relation g _))) (toF g (j := 2) le_rfl)⟩
    have b' : ScaleAtLeast65536 (F (F (F B'))) := hSdProp.1.trans hEstimate13
    refine ⟨fun v => tensor_ne_zero3 n (e.surjective.injective_comp_right v), _, Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) =>
      pow_ne_zero (a j) (z0 j), fun i => ?_⟩
    beta_reduce
    rw [Function.comp_apply, ← monomial_product_scale (w := fun j i => z j * u j (realMatrix (π j) *ᵥ y) i) fun _ _ => rfl]
    exact weight_mono4 (bounded_flag_weight_prod (Setup6.hundred_le_lam (j := 1) (Setup6.hundred_le_lam (j := 1) b')) (standardProductBasis (standardProductBasis (hCardLe.trans hEstimate13))) fun j => bounded_flag_weight_prod (Setup6.hundred_le_lam (j := 1) b')
      ((Fintype.card_fin _).trans_le ((a1 j).trans (ack_monotone 1 hEstimate13))) fun _ => weight_mono4 (w j _) (le_ack_iterate2 1 _)) (le_iter_ninety_nine_of_le_iter g (j := 3) (by rw [ack_iterate_comp, ack_iterate_comp]))
  · exact EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix D).prod_mem (t := Finset.univ) fun j _ => (EntrywiseAnalyticAt.P.relMatrix D).prod_mem (t := Finset.univ) fun t _ =>
      hGrowthPullback (c.h j) (c.b j) (swapLabel.1 ((s j).coordForm.1 (e i j t))).1) fun y _ => by simp only [Function.comp_apply, productTensor, Finset.prod_apply]
  · choose _ δ t1 t2 using fun j => mem_projectedSubgroup.1 (Subgroup.mem_iInf.1 t.2 j)
    rw [c.automorphy_factor_eq_prod t2 hy, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => (congrArg _ (ha j)).trans (pow_mul _ _ _)]
    exact monomial_product_scale (fun j i => (congrArg (u j · i) (arithmetic_action_intertwines (t2 j) y).symm).trans
      ((swapLabel.1 ((s j).coordForm.1 i)).2 _ (t1 j) _ (smooth_hypersurfaces_result (c.h j) hy))) _
  · choose Γ' T σ t0 t1 _ hEstimate13 zilber_pink_of_orthogonal_to_both using exists_finite_expansion cn tensor2 g c sd h (Γ := D.level2 3) ⟨le_rfl, by
      rw [Subgroup.relIndex_self]; exact ⟨one_pos, le_trans (by norm_num) sd.1⟩⟩ (K * j)
    choose C hC using fun i t => exists_const_bound_of_integral ((fg (E i) _ _ _ _ _ (c.s i) (s i).sz.1 (s i).coordForm.2.1 (s i).coordForm.1 (s i).coordForm.2.2).2 _ _ (a i * j) _
      (t0 i) (by rw [← mul_assoc, ← ha]; exact swapLabel.2 (hEstimate13 i t)))
    refine ⟨(∑ x ∈ Fintype.piFinset T, ‖f (toOptionMvPolynomial ι x)‖) * ∏ i, ∑ t ∈ T i, |C i t|, fun y hy => ((congrArg (‖f ·‖) (c.p y hy)).ge.trans
      (exists_bounded_coeffs_det_ne_zero t1 (ω := fun i x => (∑ t ∈ T i, |C i t|) * (‖u i x‖ ^ a i) ^ j) (f := fun x => ‖f (toOptionMvPolynomial ι x)‖) (q := (0 ≤ ·))
        (fun i x z v z0 w => ?_) (fun _ _ _ _ => by positivity) (by positivity) (fun x v => Finset.single_le_sum
          (f := fun x => ‖f (toOptionMvPolynomial ι x)‖) (fun _ _ => norm_nonneg _) (Fintype.mem_piFinset.2 v)) _ fun i => smooth_hypersurfaces_result (c.h i) hy)).trans ?_⟩
    · rw [(zilber_pink_of_orthogonal_to_both i f p x v).2, Finset.sum_mul, Finset.mul_sum, ← pow_mul]
      exact norm_sum_le_of_le _ fun t r => norm_mul_le_of_le (w t r) ((hC i t _ (v i)).trans (by gcongr; exact le_abs_self _))
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← mul_assoc, e.surjective.pi_norm_comp]
    gcongr
    exact norm_pow_prod_le_monomial (nz y hy)
  choose δ t1 t2 using fun j => (s j).sep _ (smooth_hypersurfaces_result (c.h j) hy) _ (smooth_hypersurfaces_result (c.h j) hy')
    (exists_smul_of_tensor_eq a0 (nz y hy) z0 (e.surjective.injective_comp_right p) j)
  obtain ⟨γ, v, w⟩ := c.up hd hd' fun j => l j (t1 j)
  exact ⟨γ, ⟨v, Subgroup.mem_iInf.2 fun j => mem_projectedSubgroup.2 ⟨v, _, t1 j, w j⟩⟩, ((c.p _ hy').symm.trans
    (congrArg (toOptionMvPolynomial ι) (funext t2))).trans (c.action_eq_product (la v) w hy).symm⟩
end
include cn tensor2 g in
theorem levelPowerOperator_prod (hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion) (fg : ModularFunctionBounds.ProjectiveEmbeddingFromForms) : BlockDiagonalFactorization F := fun dec red hs D R sd => by
  obtain ⟨m, E, π, ι, c, h⟩ := singleton_base_criterion g dec sd
  have l : ∀ B ≥ R, A 2 (F R) ≤ F (F B) := fun B b => (toF g (j := 2) le_rfl).trans (g.mono (g.mono b))
  have k := fun B (b : B ≥ R) j => And.intro ((hs _ _ (h j).1 (c.s j)).1.mono le_rfl (l B b)) (And.intro (rational_matrix_bound_mono (h j).2.1 (g.mono b))
    (And.intro (rational_matrix_bound_mono (h j).2.2.1 (g.mono b)) ((h j).2.2.2.trans (g.mono b))))
  exact ⟨⟨sd, fun B b _ _ _ _ => dimension_bound_of_independent_forms cn tensor2 g c (isBoundedDatum_mono3 sd b) (k B b), fun B b _ _ a _ => vanishing_of_vanish_on_small_points cn tensor2 g c (isBoundedDatum_mono3 sd b) (k B b) a,
    fun B b M v => congruence_generation_mono ((red D B (isBoundedDatum_mono3 sd b)).2.2 M v.1 v.2.2) (ground_iterate_mono_index g (j := 1) (k := 99) (by omega) B)⟩,
    fun B b _ => exists_subgroup_with_columns cn tensor2 g c (isBoundedDatum_mono3 sd b) (k B b) hOrderAux fg fun j => (hs _ _ (h j).1 (c.s j)).2.mono le_rfl (l B b)⟩

end PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
