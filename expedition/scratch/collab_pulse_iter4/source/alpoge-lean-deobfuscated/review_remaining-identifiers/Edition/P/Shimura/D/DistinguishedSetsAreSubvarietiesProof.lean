/- Reading edition
Combines coordinate embeddings, analytic cover data and form separation inputs to show
that distinguished subsets of the period domain are closed subvarieties cut out by
automorphic forms.
-/

import P.Shimura.W.WeightedAutomorphicFormsOnPeriodDomain
import P.Shimura.A.AutomorphicFormsFromTaggedFunctions
import P.Shimura.P.ProportionalityAndAnalyticSections

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.Sc
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.productCoeff MixedShimura3.LocalUniformization Set Filter Topology MixedDatum
open MixedShimura2 (co)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
theorem proportional_preserves_ratio_coords {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : Siegel2.NonzeroScalarProportional (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ ratioCoords2 θ c₀ 𝒰 T' = ratioCoords2 θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : MixedDatum g} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {𝔲 : MixedShimura2.Sub r} {A : Set (Vec2 n ℂ)}
theorem form_of_map_bot {Γ k χ} {f : Frame2 D μ₀ → ℂ} (h : IsForm2 D.trivialValue2 μ₀ Γ k χ f) : IsForm2 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem hcLe2 (idealUnit : domainAutomorphismProperties) (fx : polynomialFrameExists) (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) : KernelTestBounds D μ₀ :=
  ⟨(idealUnit n D μ₀ h₀).1, fun μ m => ((idealUnit n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (anchor : AnalyticUniformizationInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (idealUnit : domainAutomorphismProperties) (gp : compatibleLevelsExist)
  (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition)
include a y anchor d t lc quadratic_limit_of_bounded_defect al idealUnit gp down2 fx im
theorem selectByKeyOrder (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {l x} (hProd5 : TorsionMatrixCompatibility l x) (s : A ⊆ hermitianDomain2 D μ₀) (eA : pairedLocus l x = e.σ '' A) :
    ∃ (Γ : _) (G : FunctionalTranscendence.ActionDatum) (ν : FunctionalTranscendence.Point3 G → _), AnalyticCoverData D μ₀ Γ A (weightZeroFrameFunctions D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.stabilizer2 g) (level_locus_subvariety_and_dim a d quadratic_limit_of_bounded_defect al g)))
  obtain ⟨M, M0, hThreeDvdM, hM0DvdM⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, hWitness, hWeightedBound⟩, Γ, gp⟩, quadratic_limit_of_bounded_defect, mu, a0⟩ := h M M0 hM0DvdM
  obtain ⟨𝒟⟩ := mu r 𝔲 e.hyPolar.1
  obtain ⟨κ, θ, hFirstBound, b⟩ := y.base B.D M M0 hThreeDvdM
  have hMinWeight := a.b.hMLeB2 g r M c hWitness hWeightedBound
  obtain ⟨⟨𝒯, hPeriodModel⟩, -⟩ := quadratic_limit_of_bounded_defect r 𝔲 𝒟 hThreeDvdM B _ θ hFirstBound b
  obtain ⟨G, Φ, π, hGSpec⟩ := interp a y d t lc anchor.hSum8 M0 hThreeDvdM hProd5
  have hOrthoNormSq := (a0 r 𝔲 𝒟 hThreeDvdM B _ θ hFirstBound b _ _ hProd5).1
  rw [eA] at hGSpec hOrthoNormSq
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → Vec2 n ℂ, ∀ μ ∈ hermitianDomain2 D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (MixedShimura2.inducedMap z.1, permutationTags z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := hGSpec.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have hTransBound := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans equiv_bot_iff_exists_gamma
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ weightZeroFrameFunctions D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := EmbeddingCompatibility.exists_frame_form_coord idealUnit h₀ e a y M k; ⟨f, mem_weightSpan_of_form u, v⟩
  have c2 : ∀ φ ∈ B.D.polynomialGrowthFunctions, (fun μ => φ (e.σ μ).2) ∈ weightZeroFrameFunctions D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := EmbeddingCompatibility.exists_frame_form_theta idealUnit h₀ e a y h; ⟨f, mem_weightSpan_of_form u, v⟩
  have hStateMem : ∀ k, (fun μ => stateAt (co M) θ (e.σ μ) k) ∈ weightZeroFrameFunctions D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.holomorphic k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨hGSpec.convex_on, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := hGSpec.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have hAnalytic2 : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (lexKey (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 (hGSpec.hAnalytic2 v m).1 _
    rw [(n1 v m).2] at f1
    refine weightZeroFunction_analyticAt u hAnalytic2 (((G.op.eventually_mem m).and (eventually_rank_eq hAnalytic2.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, hCombined3⟩ := (Siegel4.FiniteIndexZilberPink.closed_iff2.1 hOrthoNormSq.1).2 _ (X q m) fun ⟨β, u1, δ, hLeMul3, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (hTransBound p (s w) q m).1 ⟨β, u1, δ, hLeMul3, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, eval_mvPolynomial_mem hStateMem P, f2, fun p' ⟨γ, v, p, w, z⟩ => hCombined3 _ (orbit_hull_mono (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((hTransBound p (s w) p' (z ▸ gl_mulVec_mem_domain gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, hUniform, un⟩ := exists_local_uniformization_at_point a y anchor M0 hWeightedBound b hPeriodModel (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π hGSpec hOrthoNormSq
  have hProdMem : (fun μ => ∏ k ∈ 𝒰, stateAt (co M) θ (e.σ μ) k) ∈ weightZeroFrameFunctions D μ₀ := by
    have := prod_mem (S := weightZeroFrameFunctions D μ₀) fun k (_ : k ∈ 𝒰) => hStateMem k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, hODef⟩ : ∃ O, O = {μ ∈ hermitianDomain2 D μ₀ | ∏ k ∈ 𝒰, stateAt (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have hStateNeZero : ∀ μ ∈ O, stateAt (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (hODef.le m).2 _ c0
  have hOmegaMem := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => ratioCoords2 (stateAt (co M) θ) c₀ 𝒰 (e.σ μ), hODef.ge ⟨s u, hUniform.2⟩, ⟨_, hProdMem, hODef⟩, ⟨o.zariski_closure_is_submonoid, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (hOmegaMem v m).2], Option.rec (localized_mem_of_eqOn (mul_mem (mem_localized_of_mem (pow_mem (hStateMem c₀) 𝒰.card))
      (inv_mem_localized hProdMem fun μ m => (hODef.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => localized_mem_of_eqOn (mul_mem (mem_localized_of_mem (hStateMem k)) (inv_mem_localized (hStateMem c₀) hStateNeZero))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (hTransBound _ (s (hOmegaMem v m).1) _ (s (hOmegaMem v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [hODef, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := gl_mulVec_mem_domain gp.1 v (hODef.le m).1
    have := proportional_preserves_ratio_coords c₀ 𝒰 (proportional_of_mem_orbit y hMinWeight b (X μ (hODef.le m).1) ((hTransBound μ (hODef.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨hODef.ge ⟨m', this.1 (hODef.le m).2⟩, this.2⟩
  · rw [(hOmegaMem v m).2, (hOmegaMem v' m').2]; exact o.sep v m v' m' z
  have hcLe2 := hcLe2 idealUnit fx h₀ e
  have hCombined3 := fun χ m => form_of_map_bot (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, hImage⟩ := analytic_and_shift_chain_condition a idealUnit down2 fx im h₀ e gp le y.lv hMinWeight b hCombined3 c₀
  obtain ⟨ψ, p1, p2⟩ := exists_representing_function hcLe2 (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) hCombined3
  refine ⟨fun μ => φ (e.σ μ), localized_mem_of_eqOn (mul_mem (pow_mem (mem_localized_of_mem p1) N) (mul_mem
    (pow_mem (inv_mem_localized (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (hStateNeZero μ m)) i)
    (pow_mem (inv_mem_localized (c2 _ (b.holomorphic c₀.2)) fun μ m => right_ne_zero_of_mul (hStateNeZero μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := hcLe2.ex μ (hODef.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := hcLe2.ex μ (hODef.le m).1
    exact (g1 μ F z (hStateNeZero μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (hImage _ G Φ π 𝒰 U (image_mono s) hGSpec c0 o).2 β xl
    exact ⟨C, fun u u1 hLeMul3 => (congrArg (fun z => ‖φ z‖) (hOmegaMem _ (xl.2.1 (show 0 < u.im from one_pos.trans_le hLeMul3))).2).trans_le (h u u1 hLeMul3)⟩
theorem distinguished_set_is_subvariety (hOrderAux : formClosureAndSeparation) (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {l x} (hProd5 : TorsionMatrixCompatibility l x) (s : A ⊆ hermitianDomain2 D μ₀) (eA : pairedLocus l x = e.σ '' A)
    (ne : A.Nonempty) (us : IsUnipotentStable D A) {Γ} (ar : IsArithmeticSubgroup D μ₀ Γ) : Siegel2.F.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (MixedShimura2.hull2 (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := selectByKeyOrder a y anchor d t lc quadratic_limit_of_bounded_defect al idealUnit gp down2 fx im h₀ e hProd5 s eA
  let ⟨q, σ, q0, d1, d2⟩ := down2 n D μ₀ h₀ g r B 𝔲 e
  gen (hcLe2 idealUnit fx h₀ e) (FunctionalTranscendence.P.boundedDenominator_holds3 a.G.f.hMonomialLift) hOrderAux h₀ k idealUnit (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem distinguished_sets_are_subvarieties (hOrderAux : formClosureAndSeparation) (em : coordinateEmbeddingExists) (complexDimension2 : embeddingDomainCorrespondence) : distinguishedSetsAreSubvarieties := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, hLeMul3, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, hAdBound⟩ := (complexDimension2 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact distinguished_set_is_subvariety a y anchor d t lc quadratic_limit_of_bounded_defect al idealUnit gp down2 fx im hOrderAux h₀ e ⟨ad.1.left_combined_of_linear_input a.l, compatible_of_admissible ad.2⟩ (fun _ u => u.1) hAdBound ⟨μ, m⟩
    (fun s u p v => ⟨((idealUnit n D μ₀ h₀).2.1 p v.1).1 s (mem_weightTwo_of_mem_span u), by
      rw [add_le_max v.1 (mem_weightTwo_of_mem_span u)]; exact add_mem v.2 (Submodule.span_mono (image_mono hLeMul3) u)⟩) ar
end MixedShimura3.Sc
