/- Reading edition
Defines when one period matrix is a translate of another by a column operation. It proves
uniqueness of the translating matrix and builds rational local charts in which weakly
special loci become linear subspaces.
-/

import P.Shimura.L.LocalCoordinateChartsOnPeriodDomain
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.PureShimura.P.ProductDatumBlockConstructions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 Filter Topology Module MixedDatum MixedShimura3.L
open Siegel2 (CoordinateFamily periodGraphInclusion conjugateTauMatrix)
open MixedShimura2 (tau2 siegelBlockMatrices periodBasisMatrix)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : CoordinateFamily (g + r)} {B : MixedDatum g} {x : B.P r}

def IsTranslationBound (T T' Y : CoordinateFamily (g + r)) : Prop := ∃ k : CoordinateFamily (g + r), k.det ≠ 0 ∧ periodGraphInclusion T' * k = periodBasisMatrix T * fromRows (1 : CoordinateFamily (g + r)) Y
theorem IsTranslationBound.exists_fourth_roots (d : (periodBasisMatrix T).det ≠ 0) (h : IsTranslationBound T T' Y) : ((periodBasisMatrix T)⁻¹ * periodGraphInclusion T').toRows₁.det ≠ 0 ∧
    Y * ((periodBasisMatrix T)⁻¹ * periodGraphInclusion T').toRows₁ = ((periodBasisMatrix T)⁻¹ * periodGraphInclusion T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (Siegel2.SymplecticIndex (g + r)) (Fin (g + r)) ℂ => (periodBasisMatrix T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((periodBasisMatrix T)⁻¹ * periodGraphInclusion T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem IsTranslationBound.unique_of_det_ne_zero (d : (periodBasisMatrix T).det ≠ 0) (h : IsTranslationBound T T' Y) (h' : IsTranslationBound T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.exists_fourth_roots d).1.isUnit).mul_right_cancel ((h.exists_fourth_roots d).2.trans (h'.exists_fourth_roots d).2.symm)
theorem IsTranslationBound.tau_translation_identity (h : IsTranslationBound T T' Y) : tau2 T' * (1 + tau2 Y) = tau2 T + conjugateTauMatrix (tau2 T) * tau2 Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [periodBasisMatrix, fromCols_mul_fromRows, Matrix.mul_one, periodGraphInclusion, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + tau2 Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, periodGraphInclusion, MixedShimura2.low, tau2, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, periodGraphInclusion, MixedShimura2.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, periodGraphInclusion, MixedShimura2.low, tau2, conjugateTauMatrix, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem exists_cover2 (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] CoordinateFamily (g + r)) (L : _ →ₗ[ℂ] Vec2 B.E.n ℂ), LocalChart2 (B.X r) x lexKey ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.flipFirstBlock x) (B.flipFirstBlock z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ IsTranslationBound x.1 z.1 (Y w)) ∧
    ∀ 𝔨, MixedShimura2.TorsionMatrixCompatibility 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = MixedShimura2.hFinMod 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ MixedShimura2.lieLocus 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨linearInput, hImage, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, hMulVec, hZeroBounded, hFrameZero, im⟩, hAnalytic2, ind, hRootsMem, -, sub⟩ := a.l.dataExists g r 𝔭 _ (linearInput.left_combined_of_linear_input a.l)
  have d := (a.l.hMFourth g r _ h.1).1
  have hBasePointMem : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace hRootsMem : ∀ w ∈ Ω, IsTranslationBound x.1 (Φ w) (Y w) := hRootsMem
  let ω := Function.invFunOn Φ Ω
  have hInvSpec : ∀ T ∈ siegelBlockMatrices g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans hImage).ge m)
  have hRel : ∀ T ∈ siegelBlockMatrices g r, IsTranslationBound x.1 T (Y (ω T)) := fun T m => by simpa only [(hInvSpec T m).2] using hRootsMem _ (hInvSpec T m).1
  have hInvLeft : ∀ w ∈ Ω, Φ w ∈ siegelBlockMatrices g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans hImage).le ⟨w, m, rfl⟩
    ⟨this, iY ((hRel _ this).unique_of_det_ne_zero d (hRootsMem w m))⟩
  obtain ⟨b, -, s⟩ := LinearGroup.ResidueSubspaceFamily.exists_basis_of_siegelModel B.sum_single_mul_eq
  obtain ⟨Λ, hΛ⟩ := exists_linear_map_for_period_coordinates s a.G.f.hCoefficientNorm a.G.f.hGradientInput y.ch y.aut (τ := tau2 x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := exists_analytic_extension2 fun k => coord_mem_of_change_basepoint y.ch y.aut h.2 hBasePointMem (p := id) (fun _ => id) (.stack fun i => .of_scalar_mem (coord_mem_rational_algebra i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have hChartImage : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(hInvSpec _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(hInvLeft _ m).1, m'⟩,
      funext (Sum.rec (congrFun (hInvLeft _ m).2) (congrFun e))⟩⟩
  have hTendstoComp : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have hAnalyticComp : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (MixedShimura2.pairEntry (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, LinearGroup.isChartPlace.concatLinear ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨tau2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω hFrameZero).symm.trans (hInvLeft 0 hZeroBounded).2)) (congrFun co_self)), fun z m z' m' e => Prod.ext ?g1
      (coord_injOn y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), hChartImage ▸ (hMulVec.linear_preimage _).inter
        ((coord_image_convex y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(coord_fixed_and_locally_open y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (coord_fixed_and_locally_open y.ch hBasePointMem m.2).1⟩, ?compactness3⟩, .stack (Sum.rec (fun i => ?nonempty3) fun i => ?algebraicity),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?leftAnalytic) fun i => ?rightAnalytic), ?elimCase⟩⟩, fun v e => ?fixInr,
    fun z m => ⟨?chartCase, rfl, fun w => ⟨fun e => e ▸ hRel _ m.1, fun e => iY ((hRel _ m.1).unique_of_det_ne_zero d e)⟩⟩, fun 𝔨 n => ?subCase⟩
  case g1 => exact (hInvSpec _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (hInvSpec _ m'.1).2)
  case g2 =>
    rw [hChartImage]
    filter_upwards [(hTendstoComp Sum.inl (ch z)).eventually (o.mem_nhds (hInvSpec _ m.1).1), (hTendstoComp Sum.inr (ch z)).eventually (coord_fixed_and_locally_open y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case compactness3 =>
    filter_upwards [(hTendstoComp Sum.inr (lexKey x)).eventually (coord_fixed_and_locally_open y.ch hBasePointMem h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (lexKey x)).eventually
        (Siegel4.HasPermutationExpansion.eventually_symmetrize_mem ((Siegel4.HasPermutationExpansion.symmetrize_eq h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [Siegel4.HasPermutationExpansion.hyPolar, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case nonempty3 =>
    have hAnalytic : scaleFactor6 (embed2 (B.X r) lexKey) fun z => periodGraphInclusion z.1 :=
      .stack (Sum.rec (fun i => .stack fun j => .of_scalar_mem (coord_mem_rational_algebra (Sum.inl (i, j)))) fun i => .const ((1 : CoordinateFamily (g + r)) i))
    have r1 := hAnalytic.ratio_scalar_descends (mulLeftLinearMap _ ℂ (periodBasisMatrix x.1)⁻¹)
    have r2 : scaleFactor6 (embed2 (B.X r) lexKey) fun z => Y (ω z.1) := .stack fun i => .solve (M := fun z : B.P r => ((periodBasisMatrix x.1)⁻¹ * periodGraphInclusion z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((periodBasisMatrix x.1)⁻¹ * periodGraphInclusion z.1).toRows₂ i)
      (.stack fun i => .stack fun j => .of_scalar_mem (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.stack fun j => .of_scalar_mem (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((hRel _ m.1).exists_fourth_roots d).1, (mulVec_transpose _ _).trans (congrFun ((hRel _ m.1).exists_fourth_roots d).2 i)⟩
    replace r2 := (r2.ratio_scalar_descends l).ratio_scalar_descends (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case algebraicity =>
    exact (coord_mem_of_change_basepoint y.ch y.aut hBasePointMem h.2 (S := B.X r) (c := lexKey) (fun _ m => m.2) (.stack fun i => .of_scalar_mem (coord_mem_rational_algebra (Sum.inr i)))).ratio_scalar_descends (LinearMap.proj i)
  case leftAnalytic => exact (hAnalytic2 i.1 i.2 _ (hInvSpec _ m.1).1).comp_of_eq (hAnalyticComp Sum.inl (ch z)) rfl
  case rightAnalytic => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (hAnalyticComp Sum.inr (ch z)) rfl
  case elimCase => exact congrArg₂ Sum.elim (congrArg MixedShimura2.pairEntry (hInvSpec _ m.1).2) (hψ _ m.2).2
  case fixInr =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case chartCase =>
    exact ((LinearGroup.isChartPlace.co_concat B.levelPowerOperator_prod y.ch (mem_X h.1) (mem_X m.1) h.2 m.2).trans
      (congrArg (LinearGroup.isChartPlace.hJT B.e · _) (hΛ _ m.1.2 _ (hRel _ m.1).tau_translation_identity))).symm
  case subCase =>
    obtain ⟨U, u1, hU, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (hInvSpec _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (hU _ (hInvSpec _ m.1).1)⟩

theorem exists_local_chart_with_linear_slices (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] CoordinateFamily (g + r)), LocalChart2 (B.X r) x lexKey ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ IsTranslationBound x.1 z.1 (Y w)) ∧
    ∀ l, TorsionMatrixCompatibility l x → ∃ W ≤ V, finrank ℂ W = hFinMod l x ∧ pairedLocus l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := exists_cover2 a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.hPartitionInput g r _ _ n.1).2.2.2.1 _ (block_kernel_compatible a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, hSplit⟩ := mixed_projection_maps_locus_onto a d n
  have s := fun U n => (y.overflow_le_bucket_capacity B.E U (B.flipFirstBlock x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.flipFirstBlock x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ pairedLocus l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (paired_point_mem_domain m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ pairedLocus l x, z ∈ B.X r := fun z k => mem_domain_of_paired_point k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have hKerInf : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (LinearGroup.isChartPlace.concat_inj_iff _ _ _ _).1 (coord_injOn y.ch y.aut (paired_point_mem_domain h) (paired_point_mem_domain m) (paired_point_mem_domain h)
        (((c z m).1.symm.trans k.2).trans co_self.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, mem_kernel_locus_of_tau_eq a h.1 m.1 (B.sum_single_mul_eq.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ co_self)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((projected_comap_dim_and_locus (B := B) a d (block_kernel_compatible a h.1)).2.2 _ i').2
      rw [toGeometricPoint3, block_kernel_eq_lift_bot, le_bot_iff.1 (project_lift_le a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.sum_single_mul_eq.1, real_span_bot,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.flipFirstBlock z = B.flipFirstBlock x := congrArg₂ _ j (coord_injOn y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans co_self.symm))
      exact ⟨(e z m).2 ⟨i, paired_point_mem_domain m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ co_self)⟩
  have hMapSlice : W.map L = B.E.slice (ignoreExtra l) (B.flipFirstBlock x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (paired_point_mem_domain m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((line_tendsto _ ζ).eventually (coord_fixed_and_locally_open y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [co_self, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (PureShimura2.L.projections_idempotent f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := hSplit b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [finrank_eq_finrank_inf_ker_add_finrank_map L W, mixed_dim_eq_kernel_add_projected a n.1.2.1, ← r', ← (s _ f1).2.1, hKerInf, hMapSlice, finrank_eq_finrank_inf_ker_add_finrank_map p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem local_statement_of_inputs (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : SpecialLocalParametrization := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := exists_local_chart_with_linear_slices a y d (mem_domain_of_paired_point n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, tangent4 {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.tangent4 w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ pairedLocus l x, MvPolynomial.eval (lexKey z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, hOneLeIOne, hThreeLeTwoPow, hOneLeCo, hKMulCoLe, hCubicBoundLe, hNoDvdTwoPow, hKMulNoLe, b, hScaledNoLe⟩ := t.chart2 w k
    refine ⟨Ω, Φ, hOneLeIOne, hThreeLeTwoPow, hOneLeCo, hKMulCoLe, hCubicBoundLe.trans e.symm, hNoDvdTwoPow, hKMulNoLe, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (hScaledNoLe u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, finrank_eq_finrank_inf_ker_add_finrank_map (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.eq_zero_of_fderiv_eq_zero t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(inf_compatible_and_locus_inter a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.eq_zero_of_fderiv_eq_zero t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.frameEquations fun P i => u P fun z m => i z m.1 m.2)

theorem countable_union_statement (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (d : FormCharacterization) : AnalyticCountableUnionCriterion := fun g r B κ _ Ω β 𝒳 o k hAnalytic2 s c h => exists_image_subset_of_countable_analytic_cover o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := exists_local_chart_with_linear_slices a y d (mem_domain_of_paired_point n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.holomorphic hAnalytic2 s
end MixedShimura3.LocalUniformization
