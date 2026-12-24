/- Reading edition
Studies a rational subspace stable under adjoint actions, builds a commuting projection
whose kernel is that subspace, and shows compatible automorphisms move domain points only
within the subspace directions.
-/

import P.PureShimura.N.NilpotentOrbitSliceConstruction
import P.PureShimura.A.AutomorphicFormGrowthInputs
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.RationalSubspaceInvariance
open Matrix Complex Filter Topology PureShimura2.Datum2 PureShimura2.L
open PureShimura2.N.NilpotentOrbitSlice (graphPoint nilpotentCombo_apply complexCombo_eq G G_zero analyticAt_sliceMap tendsto_sliceMap_one isAutomorphism_sliceMap fderiv_sliceMap_zero isAutomorphism_e2_combo projector_fixes_sum)
variable {D : Datum2} {U : RationalSubspace D.n} {x₀ x y : Vec2 D.n ℝ} {Q : SquareMatrix D.n ℝ}

theorem ad_basePoint_mem (h : D.TorsionMatrixCompatibility U x₀) : ∀ z ∈ project2 U, ad D.L ℝ x₀ *ᵥ z ∈ project2 U := fun _ hz =>
  (realSpan_le_iff (W := (project2 U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem ad_mem_of_mem (h : D.TorsionMatrixCompatibility U x₀) {s : Vec2 D.n ℝ} (hs : s ∈ project2 U) : ∀ z ∈ project2 U, ad D.L ℝ s *ᵥ z ∈ project2 U := fun _ hz =>
  (realSpan_le_iff (W := (project2 U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ countable_algebraicClosure_rat u ∈ project2 U
    rw [ad_mul_vec_antisymm]
    exact neg_mem ((realSpan_le_iff (W := (project2 U).comap (ad D.L ℝ (countable_algebraicClosure_rat u)).mulVecLin)).2 (fun v hVMem =>
      show ad D.L ℝ (countable_algebraicClosure_rat u) *ᵥ countable_algebraicClosure_rat v ∈ project2 U from ad_cast_mulVec_cast (L := D.L) u v ▸ cast_mem_realSpan (h.2.1 u hu v hVMem)) hs)) hz
theorem complexify_mem_degreeBlock {z : Vec2 D.n ℝ} (h : z ∈ project2 U) : permutationTags z ∈ degreeBlock U :=
  mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.TorsionMatrixCompatibility U x₀) : ∃ Q : SquareMatrix D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ project2 U) ∧
    ∀ s, (∀ z ∈ project2 U, ad D.L ℝ s *ᵥ z ∈ project2 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (Vec2 D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ project2 U, z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (project2 U) W → IsCompl (project2 U) W) :=
    ⟨(toBilin' (killingMatrix2 D.L ℝ)).orthogonal (project2 U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', killing_symm, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ project2 U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (ComplexStructureProjections.mem_periodPoints_iff h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, killing_symm, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (ad_basePoint_mem h _ (ad_basePoint_mem h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b hbMem8 e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ project2 U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (hbMem8 i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((killing_ad_mulVec_left s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem genericFiberMap {s : Vec2 D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.complexAdjoint s) := by
  rw [complexAdjoint, ad_complexify]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def IsStabilizerPair (Q : SquareMatrix D.n ℝ) (x : Vec2 D.n ℝ) (g : SquareMatrix D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ permutationTags x = Q.map ofReal *ᵥ permutationTags x
theorem IsStabilizerPair.mul {g g' : SquareMatrix D.n ℂ} (h : IsStabilizerPair Q x g) (h' : IsStabilizerPair Q x g') : IsStabilizerPair Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem taggedIndex_e2_of_mem (h : D.TorsionMatrixCompatibility U x₀) (hKer5 : ∀ z, Q *ᵥ z = 0 ↔ z ∈ project2 U)
    (hCommute22 : ∀ s, (∀ z ∈ project2 U, ad D.L ℝ s *ᵥ z ∈ project2 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.complexAdjoint x)) {Z : Vec2 D.n ℂ} (hDataZ : Z ∈ degreeBlock U) : IsStabilizerPair Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction hDataZ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨genericFiberMap (hCommute22 _ (ad_mem_of_mem h (cast_mem_realSpan hu))), (complexify_mulVec2 _ _).symm.trans (by
        rw [(hKer5 _).2 (cast_mem_realSpan hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [ad_zero]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [ad_add]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [ad_smul]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ permutationTags x = 0 := by
    rw [ad_mul_vec_antisymm, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (permutationTags x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem complexStructure_projector_eigen (h : x ∈ D.X) : D.complexAdjoint x * D.bracket2 x = I • D.bracket2 x ∧ D.bracket2 x * D.complexAdjoint x = I • D.bracket2 x := by
  have h3 : D.complexAdjoint x ^ 3 = -D.complexAdjoint x := ComplexStructureProjections.ResidueVector h
  have c : Commute (D.complexAdjoint x) (D.bracket2 x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, bracket2]
  generalize D.complexAdjoint x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem proj_sub_eq_zero_of_relation (idealUnit : domainAutomorphismProperties) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.complexAdjoint x)) {g : SquareMatrix D.n ℂ} (h1 : isAutomorphismMatrix D g)
    (h2 : IsStabilizerPair Q x g) (t : movesTo D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.PreservesPeriodFlag (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.bracket2 x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := ComplexStructureProjections.minusProj_idempotent (ComplexStructureProjections.ResidueVector hx)
    have b' : D.bracket2 x * D.bracket2 x = D.bracket2 x := ComplexStructureProjections.mul_plusProj_of_mul_eq_I (complexStructure_projector_eigen hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((idealUnit D).2.2 y t.1).2.2.1 Q (((((idealUnit D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.complexAdjoint y *ᵥ (permutationTags y - g *ᵥ permutationTags x) = I • (permutationTags y - g *ᵥ permutationTags x) := by
    rw [← t.2, mulVec_mulVec, (complexStructure_projector_eigen t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (permutationTags y - g *ᵥ permutationTags x) = permutationTags (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, complexify_mulVec2]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, genericFiberMap c, ← mulVec_mulVec, mulVec_smul, e1, complexAdjoint, ad_complexify, ← complexify_mulVec2] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [permutationTags] using (congrArg im (congrFun e i)).symm

theorem exists_coordinates (a : D.NilpotentConeData) (h : x ∈ D.X) (V : Submodule ℂ (Vec2 D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ graphPoint a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → Vec2 D.n ℂ) (l : Vec2 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ graphPoint a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ graphPoint a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ graphPoint a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have hKerEqBot : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (NilpotentOrbitSlice.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective hKerEqBot
  have hRangeEqV : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hKerEqBot)
  rw [hRangeEqV, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := hRangeEqV.ge m
  obtain ⟨p', rfl⟩ := hRangeEqV.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem rational_subspace_slice_result (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (overflow_le_bucket_capacity : F.SpecialLieStructure) : EntrywiseAnalyticAt.localSliceParametrization := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := overflow_le_bucket_capacity D U x₀ hn
  obtain ⟨Q, hKer5, hCommute22⟩ := proj hn
  have hEvalMemDegreeBlock : ∀ z, graphPoint a ℂ z ∈ degreeBlock U := fun z => nilpotentCombo_apply a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]⟩)
  have hDegreeBlockStable : ∀ Z ∈ degreeBlock U, D.complexAdjoint x₀ *ᵥ Z ∈ degreeBlock U := fun Z hDataZ =>
    (Submodule.span_le (p := (degreeBlock U).comap (D.complexAdjoint x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (permutationTags x₀) *ᵥ permutationTags (countable_algebraicClosure_rat u) ∈ degreeBlock U
      rw [ad_complexify, ← complexify_mulVec2]
      exact complexify_mem_degreeBlock (hn.2.2 u hu)) hDataZ
  obtain ⟨k, ξ, l, hk, hXi, hl, hSliceRelation⟩ := exists_coordinates a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (hDegreeBlockStable _ (hEvalMemDegreeBlock z))) (hDegreeBlockStable _ (hDegreeBlockStable _ (hEvalMemDegreeBlock z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (hXi i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from ComplexStructureProjections.minusProj_idempotent (ComplexStructureProjections.ResidueVector h)]
  have c0 := genericFiberMap (hCommute22 _ (ad_basePoint_mem hn))
  refine ⟨k, ξ, hk.trans s2, hXi, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := genericFiberMap (hCommute22 x fun u hu => by
      rw [← sub_add_cancel x x₀, ad_add, add_mulVec]
      exact add_mem (ad_mem_of_mem hn hx.2 u hu) (ad_basePoint_mem hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((hKer5 _).1 (proj_sub_eq_zero_of_relation idealUnit hx.1 c (isAutomorphism_e2_combo a idealUnit z)
      (taggedIndex_e2_of_mem hn hKer5 hCommute22 c (complexCombo_eq a z ▸ hEvalMemDegreeBlock z)) t)) hx.2
  obtain ⟨Φ, hPhi, hPhiLowerBound, hPhiUpperBound⟩ := relfinrank_bounds_of_orbit_card D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (idealUnit D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, movesTo D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_sliceMap_one a ξ).eventually (hPhiUpperBound _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (isAutomorphism_sliceMap a idealUnit h hξ p)
      ⟨y, e'⟩
  rw [← G_zero a ξ] at hPhi hPhiLowerBound
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p)))
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (hPhi.hasStrictFDerivAt.comp 0 (analyticAt_sliceMap a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := hasGraphSizeBound D.n) (G a ξ) 0 p)) = p
    rw [fderiv_sliceMap_zero, hPhiLowerBound _ rfl, mulVec_add, projector_fixes_sum hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [G_zero] at t
  rw [(c _ _ ComplexStructureProjections.one_mem8 (ComplexStructureProjections.movesTo_one_self h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.subspaceSlice U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.subspaceSlice U x₀ := ⟨t.1, (hKer5 _).1 (proj_sub_eq_zero_of_relation idealUnit h c0 (isAutomorphism_sliceMap a idealUnit h hξ p) ((taggedIndex_e2_of_mem hn hKer5 hCommute22 c0
    (complexCombo_eq a p.1 ▸ hEvalMemDegreeBlock p.1)).mul (taggedIndex_e2_of_mem hn hKer5 hCommute22 c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (hXi i).1))) t)⟩
  have := hSliceRelation ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((idealUnit D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end PureShimura2.N.RationalSubspaceInvariance
