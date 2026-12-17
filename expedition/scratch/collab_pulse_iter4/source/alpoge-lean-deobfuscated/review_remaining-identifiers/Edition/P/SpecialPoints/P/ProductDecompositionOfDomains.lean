/- Reading edition
Studies a domain decomposed as a sum of irreducible factor domains via projections and
inclusions, proving membership, automorphy factor products, special point closure, and
compatibility of group actions and forms with coordinate updates.
-/

import P.SpecialPoints.R.RationalIntertwinerTransport

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms)
variable {D : Datum2} {m : ℕ} {E : Fin m → Datum2} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, Vec2 (E j).n ℝ} {y : Vec2 D.n ℝ} {γ : IntGL D.n} {g : ∀ j, IntGL (E j).n} {N d : ℕ}
variable (ι) in
def toOptionMvPolynomial (x : ∀ j, Vec2 (E j).n ℝ) : Vec2 D.n ℝ := ∑ j, realMatrix (ι j) *ᵥ x j
variable (D E π ι) in
structure IsProductDecomp : Prop where
  s : ∀ j, isIrreducibleDatum (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = realMatrix (π j) *ᵥ D.y₀
namespace IsProductDecomp
variable (c : IsProductDecomp D E π ι)
include c
theorem o' (j) : realMatrix (π j) * realMatrix (ι j) = 1 := by rw [← ratMatrixToReal_mul, c.o, realMatrix_one]
theorem z' (i j) (e : i ≠ j) : realMatrix (π i) * realMatrix (ι j) = 0 := by rw [← ratMatrixToReal_mul, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem proj_combine (i) : realMatrix (π i) *ᵥ toOptionMvPolynomial ι x = x i := proj_mulVec_sum_inclusions (π := fun j => realMatrix (π j)) (ι := fun j => realMatrix (ι j)) c.o' c.z' x i
theorem projection_mul_identity (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← functional_comp_realMatrix_mulVec]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem k2 (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, hGSum⟩ : ∃ G : RationalSubspace D.n, D.y₀ ∈ project2 G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : scaleFactor5.SpanProjection.fourPermutations D ≤ project2 (sInf {U | ∀ y ∈ D.X, y ∈ project2 U}) := Submodule.span_le.2 fun y m => mem_realSpan_sInf_iff.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ project2 V) → sInf {U | ∀ y ∈ D.X, y ∈ project2 U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span base_point_mem_domain), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      mem_realSpan_comap_iff.2 (by rw [← ad_rat_cast_real]; exact a (scaleFactor5.SpanProjection.ideal_bounded _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => mem_real_span_iff_rho_add_central.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.projection_mul_identity t φ)) m)⟩
  have hInvariant : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← hGSum _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← intertwines_mulVec ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      intertwines_mulVec ((c.h j).1 x).symm]
  have hLeftInv6 : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have hOrth : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (intertwines_mulVec ((c.h j).1 _).symm v).symm.trans (by rw [hLeftInv6]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ project2 (G.map (π j).mulVecLin) := by rw [map_real_span_mem, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (realSpan_le_iff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have hAdMem : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [hInvariant _ v m fun i e => by rw [hOrth i e, ad_zero, zero_mulVec], hLeftInv6] at this
  have hIotaMem : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => hAdMem u w).elim (fun e => by
    rw [eq_zero_of_ad_eq_zero (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (hAdMem v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hInvariant x _ (hIotaMem v) fun i e => by rw [hOrth i e, mulVec_zero], hLeftInv6])
theorem hSizeLower2 (j x) : ad D.L ℝ x * realMatrix (ι j) = realMatrix (ι j) * ad (E j).L ℝ (realMatrix (π j) *ᵥ x) :=
  (realSpan_le_iff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (realMatrix (ι j)) ∘ₗ adLinear D.L ℝ)
    (mulLinearMap ℝ (realMatrix (ι j)) ∘ₗ adLinear (E j).L ℝ ∘ₗ (realMatrix (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * realMatrix (ι j) = realMatrix (ι j) * ad (E j).L ℝ (realMatrix (π j) *ᵥ _) by rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, c.k2]) mem_realSpan_top
theorem isEquivariantEmbedding_component (hy : y ∈ D.X) (j) : IsEquivariantEmbedding2 (E j) D (realMatrix (ι j)) (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y) 1 := by
  have hLeftInv6 : ∀ v, realMatrix (π j) *ᵥ realMatrix (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (realMatrix (ι j) *ᵥ x) * realMatrix (ι j) = realMatrix (ι j) * ad (E j).L ℝ x := fun x => by rw [c.hSizeLower2, hLeftInv6]
  have b : ad D.L ℝ (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y) * realMatrix (ι j) = 0 := by rw [c.hSizeLower2, mulVec_sub, hLeftInv6, sub_self, ad_zero, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (realMatrix (π j)).mulVec) hLeftInv6, matrix_ext_of_dot_mul_vec fun u v => by
    rw [one_smul, killing_eq_trace_ad_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, hLower8 (c.hSizeLower2 j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (realMatrix (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((fourPermutations (E j)).2.2.2.2 _ (smooth_hypersurfaces_result (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (realMatrix (ι j) *ᵥ v)) * realMatrix (ι j) = realMatrix (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    exp_mem_subalgebra (intertwinerSubalgebra (realMatrix (ι j))) (A := ad D.L ℝ (realMatrix (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (realMatrix (ι j) *ᵥ v) *ᵥ (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y) = 0 := by
    rw [ad_mul_vec_antisymm, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := exp_mem_subalgebra (intertwinerSubalgebra (replicateCol (Fin 1) (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y))) (A := ad D.L ℝ (realMatrix (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (realMatrix (ι j) *ᵥ v)) *ᵥ (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y) = y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← intertwines_mulVec e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (isAut_of_mem_component (exp_ad_mem_component _)).2 y hy
theorem update_eq (j t) : toOptionMvPolynomial ι (update x j t) = realMatrix (ι j) *ᵥ t + (toOptionMvPolynomial ι x - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ toOptionMvPolynomial ι x) := by
  rw [c.proj_combine, toOptionMvPolynomial, toOptionMvPolynomial, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem combine_mem3 (h : ∀ j, x j ∈ (E j).X) : toOptionMvPolynomial ι x ∈ D.X := indicator2 (P := fun u => toOptionMvPolynomial ι u ∈ D.X) (x₀ := fun j => realMatrix (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ base_point_mem_domain)).mpr base_point_mem_domain) fun y j m => (congrArg (· ∈ D.X) (c.update_eq j _)).mpr ((c.isEquivariantEmbedding_component m j).mem _ (h j))
theorem action_eq_product (a : IsAut2 D.L D.y₀ γ) (r : ∀ j, queryKey (g j) * π j = π j * queryKey γ) (hy : y ∈ D.X) :
    act2 γ y = toOptionMvPolynomial ι fun j => act2 (g j) (realMatrix (π j) *ᵥ y) :=
  (c.p _ (arithmeticAction_mem_of_terms a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (arithmetic_action_intertwines (r j) y).symm)
theorem automorphy_factor_eq_prod (r : ∀ j, queryKey (g j) * π j = π j * queryKey γ) (hy : y ∈ D.X) :
    D.idx5 (domainActionMatrix D γ) y = ∏ j, (E j).idx5 (domainActionMatrix (E j) (g j)) (realMatrix (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).bracket2 (E j).y₀ * (realMatrix (π j)).map ofReal = (realMatrix (π j)).map ofReal * D.bracket2 D.y₀ := fun j => by
    rw [c.b j]; exact hLabelBound (c.h j) _
  have t : D.bracket2 D.y₀ = D.complexAdjoint D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.complexAdjoint D.y₀)) := by
    rw [Datum2.bracket2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.complexAdjoint D.y₀)) = T at t
  refine det_eq_prod_of_block_intertwining (π := fun j => (realMatrix (π j)).map ofReal) (ι := fun j => (realMatrix (ι j)).map ofReal) (Y := D.complexAdjoint D.y₀)
    (T := T * (domainActionMatrix D γ * D.e2 (D.co D.y₀ y) * D.bracket2 D.y₀) - T)
    (fun j => (complexMatrix_mul _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (complexMatrix_mul _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => intertwines_add (mul_intertwine3 (mul_intertwine3 (mul_intertwine3 (pl j) (action_matrix_intertwines (r j))) (by rw [c.b j, hSelection (c.h j) base_point_mem_domain hy]; exact hESq (c.h j) _)) (pl j))
      (intertwines_sub intertwines_one2 (pl j))) (by rw [mul_sub, ← mul_assoc (D.complexAdjoint _), ← t]; noncomm_ring) ?_
  simp only [Datum2.complexAdjoint, ad_complexify, ← complexMatrix_mul]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [hLower8 (c.hSizeLower2 j), real_ad_intertwine (c.h j)]).trans ((ad_sum _ _).symm.trans (congrArg _ (c.p _ base_point_mem_domain)))
theorem sum_le2 : ∑ j, domainComplexDimension (E j) ≤ domainComplexDimension D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (sum_rank_le_rank_of_intertwining (π := fun j => realMatrix (π j)) (ι := fun j => realMatrix (ι j))
    c.o' c.z' fun j => (c.hSizeLower2 j _).trans (by rw [← c.b j])))
theorem card_le_dim : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (ModularFunctionBounds.GradedRelations.exists_domainDim_eq_succ (c.s j)).elim fun _ e => by omega).trans
    (c.sum_le2.trans ModularFunctionBounds.GradedRelations.dimension_le)
theorem isSpecialPoint_prod (h : ∀ j, (E j).IsSpecialPoint (x j)) : D.IsSpecialPoint (toOptionMvPolynomial ι x) := (iff_ad_rational (c.combine_mem3 fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.projection_mul_identity (c.combine_mem3 fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [intertwines_mulVec (c.k2 j _), ← functional_comp_realMatrix_mulVec, ← functional_comp_realMatrix_mulVec, c.proj_combine, (iff_ad_rational (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem down2 (t : 3 ∣ N) (h : γ ∈ D.level2 (N * (d * d))) (j) : ∃ g ∈ (E j).level2 N, queryKey g * π j = π j * queryKey γ :=
  (zeroInitialVariables (c.o j) (fun x => by rw [c.k2, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := smooth_hypersurfaces_result (c.h j) (arithmeticAction_mem_of_terms a (c.combine_mem3 (hRowEq (X := fun i => (E i).X) (fun i => base_point_mem_domain) hx)))
    rwa [show realMatrix (π j) *ᵥ act2 γ _ = _ from (intertwines_mulVec (show realMatrix A * realMatrix (π j) = realMatrix (π j) * hgZero2 ℝ γ by
      rw [← cast_intGL_eq, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, e]) _).symm, c.proj_combine, update_self] at this) h
    (ModularFunctionBounds.IntegralityLevel2.commute_of_mem_congruenceSubgroup (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.k2, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).level2 (N * (d * d))) : ∃ γ ∈ D.level2 N, ∀ j, queryKey (g j) * π j = π j * queryKey γ := by
  have k : ∀ g : ∀ j, IntGL (E j).n, (∀ j, g j ∈ (E j).level2 (N * (d * d))) → ∃ A, (∀ j, queryKey (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, queryKey (g i) * π i = π i * (1 + ∑ j, ι j * ((queryKey (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, proj_mul_sum_inclusions c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (complement_mul_add c.o c.z _ _).trans (mul_one _), ⟨fun x => eq_of_projections_eq2 (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← mul_intertwine3 (l i) ((c.h i).1 x).symm, ← mul_intertwine3 ((c.h i).1 _).symm (l i), ← intertwines_mulVec (l i)]
      exact congrArg (· * π i) (cast_matrix_intertwines_ad (la (h i)) _)
    · rw [← mul_assoc, complement_mul_add c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.k2, Matrix.mul_assoc (ι _)]
      rw [complement_mul_add c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, ad_add, ad_sum]
      simp only [← mulVec_mulVec, fun j => hLower8 (c.k2 j)]
      rw [complement_mul_add c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((queryKey (g j) - 1) * π j)) = realMatrix (ι j) * ((hgZero2 ℝ (g j) - 1) * realMatrix (π j)) := fun j =>
        (ratMatrixToReal_mul _ _).trans (by
          rw [ratMatrixToReal_mul, show realMatrix (queryKey (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (cast_intGL_eq _) realMatrix_one)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.combine_mem3 fun j => arithmeticAction_mem_of_terms (la (h j)) (smooth_hypersurfaces_result (c.h j) hy)
    choose t e using fun j => product_entries_divisible (hd' j) (hd j) (sub_one_entry_dvd (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, hAImage, hAEval⟩ := k g h
  obtain ⟨A', r1, r2, hImageEq, hEvalFour⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := exists_congruence_lift_of_rational (eq_of_projections_eq2 (π := π) (ι := ι) (fun i => by rw [← mul_intertwine3 (p1 i) (r1 i), (augmentedCoords _).1, intertwines_one2])
    (by rw [← mul_assoc, p2, r2, mul_one])) hAImage hImageEq hAEval hEvalFour
  exact ⟨γ, u, p1⟩
theorem exists_factor_lattice (d0 : 0 < d) {Γ B} (l : GradingRep D Γ B) (j) : ∃ Γ', GradingRep (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, queryKey (update (fun i => (1 : IntGL (E i).n)) j a i) * π i = π i * queryKey γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, IntGL (E j).n × IntGL D.n →* IntGL D.n × IntGL (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : IntGL (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => IntGL (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (IntGL (E j).n × IntGL D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, queryKey (update (fun i => (1 : IntGL (E i).n)) j a i) * π i = π i * queryKey γ :=
    ⟨⨅ i, (AuxiliaryBounds (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).level2 (3 * (d * d)), ∃ γ ∈ D.level2 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : IntGL (E i).n)) fun i (a : IntGL (E i).n) => a ∈ (E i).level2 (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := relIndex_projected_le t l.2.1.ne'
  exact ⟨_, grading_rep_of_bounded_index (fun _ m => (mem_projectedSubgroup.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (mem_projectedSubgroup.1 m).2⟩
omit hd hd' in
theorem action_compat_update (cn : ProjectiveThetaImageInvariance) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : IsAut2 D.L D.y₀ γ)
    (r : ∀ i, queryKey (update (fun i => (1 : IntGL (E i).n)) j a i) * π i = π i * queryKey γ) :
    toOptionMvPolynomial ι (update x j (act2 a t)) = act2 γ (toOptionMvPolynomial ι (update x j t)) ∧
      (E j).idx5 (domainActionMatrix (E j) a) t = D.idx5 (domainActionMatrix D γ) (toOptionMvPolynomial ι (update x j t)) := by
  have v := c.combine_mem3 (hRowEq (X := fun i => (E i).X) hx ht)
  rw [c.action_eq_product u r v, c.automorphy_factor_eq_prod r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show domainActionMatrix (E i) 1 = 1 from cast_integral_matrix_one]; exact EntrywiseAnalyticAt.P.matrixPointMap_one cn (smooth_hypersurfaces_result (c.h i) v)) (by simp)]
  simp only [c.proj_combine, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, EntrywiseAnalyticAt.P.arithmeticAction_one_apply]
theorem certificateBoxes (cn : ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (d0 : 0 < d) {Γ B} (l : GradingRep D Γ B) (j) : ∃ Γ', GradingRep (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ CorrespondenceActsOnThetaBases D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (toOptionMvPolynomial ι (update x j t))) ∈ CorrespondenceActsOnThetaBases (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.exists_factor_lattice hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((c.isEquivariantEmbedding_component (c.combine_mem3 hx) j).polynomialGrowthFunctions tensor2 F.1) fun t _ => congrArg f (c.update_eq j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.action_compat_update cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.combine_mem3 (hRowEq (X := fun i => (E i).X) hx ht))
end IsProductDecomp
end PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
