/- Reading edition
Shows definability of graph maps from their symmetric parts, proportionality of theta
values along orbits, and constructs local analytic charts around points using finitely
many nonvanishing theta coordinates.
-/

import P.Shimura.S.StabilizerUniformizationData

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 Filter Topology MixedDatum MixedShimura3.L
open Siegel2 (CoordinateFamily NonzeroScalarProportional hcLe2)
open Siegel2.AnalyticUniformization (sym upperTriangularCoords symLinear sym_unsym_of_transpose_eq unsym_sym upperHalf ackermannBound2)
open MixedShimura2 (co local_rules tau2 lowerUnit traceOrthogonalCenter hSignSq siegelBlockMatrices)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2 ratio_coords_invariant_of_relation)
variable {g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : FunctionalTranscendence.ActionDatum} {Φ : FunctionalTranscendence.Point3 G → B.P r}

theorem graph_definable_of_tau (a : OptimalSubvarietyInputs) {A : Set ℂ} {T : ℂ → CoordinateFamily (g + r)} (m : ∀ u ∈ upperHalf, T u ∈ siegelBlockMatrices g r) (h : scaleFactor6 (ex A) T)
    (j : scaleFactor6 (ex A) fun u => local_rules (hcLe2 (tau2 (T u)))) : scaleFactor6 (ex A) fun u => MixedShimura2.inducedMap (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), local_rules (P * Q) = local_rules P * local_rules Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have hMapSub : ∀ {a b : Type} (P Q : Matrix a b ℝ), local_rules (P - Q) = local_rules P - local_rules Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : scaleFactor6 (ex A) fun u => traceOrthogonalCenter (T u) := .ofEntries fun i j => h.partitionEntropy _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → scaleFactor6 (ex A) fun u => local_rules (fromRows ((traceOrthogonalCenter (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .ofEntries (Sum.rec (fun i j => mem_ex_of_norm_le (z.partitionEntropy i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : scaleFactor6 (ex A) fun u => local_rules (lowerUnit (T u)) := ((z' re abs_re_le_norm).sub2 (j.mul (z' im abs_im_le_norm))).congr_on_domain fun u _ => by
    rw [← mu, ← hMapSub, hcLe2, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [lowerUnit, Matrix.mul_assoc]
  have v2 : scaleFactor6 (ex A) fun u => local_rules (lowerUnit (T u)).toRows₂ := .ofEntries fun i j => v.partitionEntropy (Sum.inr i) j
  have s : scaleFactor6 (ex A) fun u => hSignSq (T u) := (scaleFactor6.ofEntries fun i j => h.partitionEntropy _ _).add (((v2.translateWitt.mul z).add (z.translateWitt.mul v2)).smul _)
  have w : scaleFactor6 (ex A) fun u => local_rules (hcLe2 (tau2 (T u)) * lowerUnit (T u)) := (j.mul v).congr_on_domain fun u _ => mu _ _
  have b : scaleFactor6 (ex A) fun u => local_rules (MixedShimura2.scaledBoxBudget (lowerUnit (T u)) (hcLe2 (tau2 (T u)) * lowerUnit (T u))) :=
    (((w.translateWitt.mul (.const (local_rules (J (Fin g) ℝ)))).mul v).sub2 ((v.translateWitt.mul (.const (local_rules (J (Fin g) ℝ)))).mul w)).congr_on_domain fun u _ => by
      rw [MixedShimura2.scaledBoxBudget, hMapSub, mu _ (lowerUnit _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).sub2 w
  refine scaleFactor6.congr_on_domain (.ofEntries fun i k => ?_) fun u h => (a.l.hMFourth g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (MixedShimura2.e3 g r).surjective i
  obtain ⟨k, rfl⟩ := (MixedShimura2.e3 g r).surjective k
  simp only [MixedShimura2.toSubmodule2, MixedShimura2.matrixBlock, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.partitionEntropy i k, c _, p.partitionEntropy i k, neg_mem ((p.translateWitt.mul (.const _)).partitionEntropy i k), c _, ((s.smul _).sub2 (b.smul _)).partitionEntropy i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : MixedShimura2.PreservesUpper g r M × κ) (𝒰 : Finset (MixedShimura2.PreservesUpper g r M × κ)) (U : FunctionalTranscendence.Uniform2 G (Option (MixedShimura2.PreservesUpper g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰
  x : U.x = fun v => ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v)
  hAnalytic2 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  zariski_closure_is_submonoid : U.Ω.Nonempty → ∃ P, FunctionalTranscendence.IsDefiningPrime U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ levelOrbit M {Φ v}
  discBound : ∀ β, FunctionalTranscendence.IsAdmissibleCurve2 U β → (scaleFactor6 (ex intStep) fun u => (MixedShimura2.inducedMap (Φ (β u)).1, permutationTags (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(hSignSq (Φ (β u)).1 i j).im| : ℂ)) ∈ ex intStep) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex intStep ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex intStep
theorem proportional_of_mem_orbit {𝒯 blockFamily2} (y : LieAndAnalyticInputs) (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒯) (b : B.D.Base M θ blockFamily2) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ levelOrbit M {z}) :
    NonzeroScalarProportional (stateAt (co M) θ z) (stateAt (co M) θ z') ∧ NonzeroScalarProportional (stateAt (co M) θ z') (stateAt (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((blockSumEmbedding.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [stateAt, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem exists_local_uniformization_at_point (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (anchor : AnalyticUniformizationInputs) (M0 : 0 < M) {c packing baseLevel4 𝒯} (hRelation3 : MixedShimura2.Good g M c packing) (b : B.D.Base M θ baseLevel4)
    (normExponent : Siegel2.F.ImportedModel (B.X r) (stateAt (co M) θ) 𝒯) {p} (hpMem11 : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 ∧
      ∀ W G Φ π, LocalUniformizationData M W G Φ π → Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm (stateAt (co M) θ)) (levelOrbit M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have blockSumEmbedding := a.b.hMLeB2 g r M c packing hRelation3
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (normExponent.ne p hpMem11)
  obtain ⟨supportFirst, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨supportSecond, hMemSupportSecond⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ supportFirst ×ˢ supportSecond ↔ stateAt (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, hMemSupportSecond, stateAt, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨hpMem11, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h hRel => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) (supportFirst ×ˢ supportSecond) ↔ z.1 ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) supportFirst ∧ z.2 ∈ nonvanishingLocus B.D.X θ supportSecond := fun z => by
    simp only [nonvanishingLocus, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, stateAt, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have hOptimalWitness : MixedShimura2.AnalyticUniformization.CoversThetaIndices packing supportFirst := ⟨(blockSumEmbedding.off _ hpMem11.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((blockSumEmbedding.off _ hpMem11.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (anchor.hom_isSaturated_mono g r M c packing hRelation3).2 _ hOptimalWitness _ c1
  obtain ⟨C, hC⟩ := y.chartBound_scale B.D
  obtain ⟨a', ρ, hWeightControlled, hAdmissibleSeq, hIsSetImage, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.ratIndicator _ hpMem11.2
  obtain ⟨U₂, -, hBoundU, hSum8, -⟩ := y.ub B.D C M a' ρ hWeightControlled hAdmissibleSeq h₁ h₂ hIsSetImage κ θ baseLevel4 M0 b T t1 supportSecond
    (fun k j => (hMemSupportSecond _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := exists_theta_polynomial_relation (.sectL _ c₀.2) (𝒰 := supportFirst ×ˢ supportSecond) (𝒰' := supportFirst) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := exists_theta_polynomial_relation (.sectR c₀.1 _) (𝒰 := supportFirst ×ˢ supportSecond) (𝒰' := supportSecond) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => sym_unsym_of_transpose_eq (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => upperTriangularCoords (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.hAnalytic2 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.hAnalytic2 v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have hAnalytic2 : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.hMax2 g r
    obtain ⟨repr2, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ siegelBlockMatrices g r)) (X v m).1)).comp
      (f := fun v => upperTriangularCoords (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.holomorphic i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => stateAt (co M) θ (Φ v) k) v := fun k v m => ((hAnalytic2 v m).1 k.1).mul ((hAnalytic2 v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ supportFirst ×ˢ supportSecond, stateAt (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize supportFirst ×ˢ supportSecond = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have hAnalyticOn : AnalyticOnNhd ℂ (fun v => ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, upperTriangularCoords (Φ v).1 ∈ U₁.Ω ∧ U₁.x (upperTriangularCoords (Φ v).1) = fun o => MvPolynomial.eval (ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [hBoundU, hSum8, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => ratio_coords_invariant_of_relation c₀ 𝒰 (proportional_of_mem_orbit y blockSumEmbedding b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, hAnalyticOn, fun v m => ?g2, fun K k => ?compactness3⟩,
    rfl, rfl, rfl, hAnalytic2, fun ne => ?nonempty3, ?algebraicity, fun v m v' m' e => ?leftAnalytic, fun β xl => ?rightAnalytic⟩
  case g1 =>
    have i := (((FunctionalTranscendence.action_identities_hold G v).2 γ m.1).2.2.2 1).1
    have j := ((h.mem_range_iff2 _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.hAnalytic2 v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (hAnalyticOn v m) k).differentiableAt
    obtain ⟨f, hf⟩ := MixedShimura2.AnalyticUniformization.exists_subfamily_separating (fun k => (fderiv ℂ (fun v => ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.hAnalytic2 v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (fderiv_eq_zero_of_polynomial_factorization (hAnalyticOn v m) (a1 v m.1).1 (U₁.hAnalytic2 _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.theta_tangent_eq_zero_of_proportional _ (f1 v m).1) e) (fderiv_eq_zero_of_polynomial_factorization (hAnalyticOn v m) (a1 v m.1).2 (U₂.hAnalytic2 _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.theta_tangent_eq_zero_of_proportional _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case compactness3 =>
    obtain ⟨K₁, hK1Mem, hK1Compact, hLower8⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, hK2Compact, hK2Bound⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (hK1Mem i), e' ▸ (hBoundU.le (l1 j)).2⟩
    obtain ⟨K', m1, hKPrimeSub, hKPrimeBound⟩ := h.boundedCoannihilator _ (fun z m => (i m).1) ((hK1Compact.image symLinear.continuous_of_finiteDimensional).prod
      (hK2Compact.image_of_continuousOn (C.hAnalytic2.1.continuousOn.mono fun v m => (hBoundU.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, hKPrimeSub, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := hLower8 _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := hK2Bound _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (hKPrimeBound v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((anchor.hSum8 _ _).2 γ (U₁.boundary_condition_of_approx γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (FunctionalTranscendence.act_of_mem δ (e2 v m.1).1)).trans (hIsSetImage.point2 δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case nonempty3 =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := normExponent.ratIndicator p hpMem11
    obtain ⟨P, p1, p2, hPSpec⟩ := (MixedShimura2.AnalyticUniformization.theta_ratio_closure _ _ (B.X r) (stateAt (co M) θ) 𝒰 c₀ c0).2 (fun x e => normExponent.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ hRel
      ⟨_, mem_orbit_hull (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (hPSpec _ m.2).2 (mem_orbit_hull (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (hPSpec z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := ratio_coords_invariant_of_relation c₀ 𝒰 (proportional_of_mem_orbit y blockSumEmbedding b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case algebraicity =>
    convert MixedShimura2.AnalyticUniformization.P.nonvanishing_locus_preconnected _ _ _ G.op h.convex_on a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case leftAnalytic =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, hRightNeZero⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨hFirstNeZero, hSecondNeZero⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := blockSumEmbedding.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero hFirstNeZero n1, funext fun k => by
      have := i (k, c₀.2); simp only [stateAt, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero hSecondNeZero hRightNeZero, funext fun k => by
      have := i (c₀.1, k); simp only [stateAt, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case rightAnalytic =>
    obtain ⟨hAnalytic, hMapsTo, t, hIndexCardLe⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => upperTriangularCoords (Φ (β u)).1) upperHalf := fun u m => (a1 _ (hMapsTo m).1).1.comp (hAnalytic u m)
    obtain ⟨t', -, hTSpec⟩ := norm_mem_iff_coords_mem.2 fun o => eval_mem_of_variables_mem (norm_mem_iff_coords_mem.1 (mem_exp_growth_of_bound (A := upperHalf) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (hIndexCardLe u m))) (Q₁ o)
    have xl : MixedShimura2.AnalyticUniformization.IsAdmissibleCurve2 U₁ fun u => upperTriangularCoords (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (hMapsTo m)).1, t', fun u m =>
      (f1 _ (hMapsTo m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (hTSpec u m m)⟩
    obtain ⟨t1, -, s1⟩ := anchor.discBound g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, hMSpec, -⟩ := anchor.hAdmissible42 g r M c packing hRelation3 _ hOptimalWitness _ c1 U₁ i₁ mu
    have e3 := fun u (m : u ∈ upperHalf) => sym_unsym_of_transpose_eq (A := tau2 (Φ (β u)).1) (hMapsTo m).2.1.1.2.1
    obtain ⟨t2, hT2Spec⟩ := anchor.analyticLift g (fun u => upperTriangularCoords (tau2 (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.hAnalytic2 _ (hMapsTo m).1).1.comp (hAnalytic u m)) (Sum.inl (_, _))) fun u m => (e3 u m).symm.subst (motive := (· ∈ Siegel2.siegelProof g)) (hMapsTo m).2.1.1.2
    obtain ⟨hProjFirst, k, hProjLast⟩ := y.exists_scalar_of_commute B.D (fun u => (Φ (β u)).2) (fun u m => (hMapsTo m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.hAnalytic2 _ (hMapsTo m).1).1.comp (hAnalytic u m)) (Sum.inr i)
    have hScaledPowMem : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * ackermannBound2 u ^ k : ℝ) : ℂ)) ∈ ex intStep := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex intStep).smul_mem (pow_mem height_fn_mem_strip k) (t : ℂ)
    obtain ⟨-, hBSpec, k', hKPrimeSpec⟩ := b.holomorphic c₀.2
    refine ⟨(((graph_definable_of_tau a (fun u m => (hMapsTo m).2.1.1) (((scaleFactor6.stack fun p => .of_scalar_mem (mem_strip_iff_growth.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).ratio_scalar_descends symLinear).congr_on_domain
      fun u m => (e1 _ (hMapsTo m).1).symm) (.ofEntries fun i j => mem_exp_growth_of_real_bound (hScaledPowMem t2 1) fun u _ m => (norm_real _).trans_le ?_)).ratio_scalar_descends (.inl ℂ _ _)).add
        ((scaleFactor6.stack fun i => .of_scalar_mem (mem_exp_growth_of_real_bound (hScaledPowMem hProjFirst k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (hProjLast u m)))).ratio_scalar_descends
          (.inr ℂ _ _))).congr_on_domain fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => mem_exp_growth_of_bound (C := t1) fun u m m' => ?_,
      mem_ex_of_norm_le (mem_strip_iff_growth.2 ((hMSpec _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (hMapsTo m).1, le_refl], inv_mem_strip_of_poly_bound anchor.hLower8 (C := |hBSpec| * (1 + |hProjFirst|) ^ k') (c := k * k')
        (fun u m => (((hAnalytic2 _ (hMapsTo m).1).2 _).comp (hAnalytic u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (hMapsTo m))) fun u m => (hKPrimeSpec _ (hMapsTo m).2.1.2).trans ?_⟩
    · rw [pow_one, ← e3 u m]; exact (hT2Spec u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (hMapsTo m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ ackermannBound2 u ^ k := one_le_pow₀ (by
        rw [ackermannBound2, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((hProjLast u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end MixedShimura3.LocalUniformization
