/- Reading edition
Proves openness of full rank, symmetry and transitivity of proportionality, analyticity
and definability of sections through the domain, and combines these chart inputs into the
assembled local statement.
-/

import P.Shimura.T.ThetaLocalChartConstruction
import P.Shimura.F.FramePolynomialsAndPeriodCoordinates
import P.PureShimura.A.AlgebraicityOfInvariantAnalyticFunctions
import P.Shimura.G.GradedAutomorphismsOfHermitianDomain
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.LocalUniformization
open Matrix Complex PureShimura2 Filter Topology MixedDatum MixedShimura3.L
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm)
open Siegel2.AnalyticUniformization (upperHalf)
open MixedShimura2 (co local_rules hSignSq siegelBlockMatrices)
open MixedShimura2.AnalyticUniformization (nonvanishingLocus ratioCoords2)
variable {n g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {𝔲 : MixedShimura2.Sub r}

theorem exists_even_power_transformation_law (a : OptimalSubvarietyInputs) {𝒯} (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ MixedShimura2.degree_closure_realization g r M, ∀ T ∈ siegelBlockMatrices g r, ∀ k,
    co M (Siegel2.act2 β.1 T) k ^ (2 * E) = (Siegel2.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := blockSumEmbedding.mono
  refine ⟨e * (Fintype.card (Siegel2.LayeredIndex g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (MixedShimura2.fixes_low_of_mem_level_group a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((blockSumEmbedding.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (Siegel2.LayeredIndex g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem exists_preimage_isFrame_aut {γ : IntGL n} (h : IsAut2 D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ hermitianDomain2 D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ hermitianDomain2 D μ₀ ∧
    (IsAdaptedFrame2 D μ₀ (γ.1.map Int.cast *ᵥ μ) F → IsAdaptedFrame2 D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : local_rules (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.isAut_mulVec_mem_domain h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (PureShimura2.L.cast_integral_matrix_inv_products γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.hasHomRep_iff_complexify.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem eventually_rank_eq {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : polynomialFrameExists) (h₀ : μ₀ ∈ periodPoints2 D) {e : CoordinateRankEmbedding D μ₀ r B 𝔲} {Λ : Subgroup (IntGL n)} {k q : ℕ} {s : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → Frame2 D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, IsForm2 D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * evalMatrix2 σ (of F) ^ k)
include fx h₀ hf p
theorem analyticAt_comp_of_mem_image {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => lexKey (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' hermitianDomain2 D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (lexKey (Φ w)) (L i j)
  have hAnalytic2 : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ IsAdaptedFrame2 D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (eventually_rank_eq hAnalytic2.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (hAnalytic2.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ IsAdaptedFrame2 D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => evalMatrix2 σ (of (F w))) v := MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => MixedShimura2.AnalyticUniformization.P.analyticAt_eval3 h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem section_mem_expAlgebra (idealUnit : domainAutomorphismProperties) (im : linearPeriodDecomposition) {z : ℂ → B.P r} (hz : ∀ u ∈ upperHalf, z u ∈ e.σ '' hermitianDomain2 D μ₀)
    (t1 : scaleFactor6 (ex intStep) fun u => (MixedShimura2.inducedMap (z u).1, permutationTags (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(hSignSq (z u).1 i j).im| : ℂ)) ∈ ex intStep) :
    (fun u => ψ (z u)) ∈ ex intStep := by
  have m₀ : μ₀ ∈ hermitianDomain2 D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IsAdaptedFrame2 D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 neg_one_zpow_mul_self3 using hz
  choose! A t a1 a2 a3 hMulLeftLe ack_iterate_bound using fun u (m : u ∈ upperHalf) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := idealUnit n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ upperHalf, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex intStep := fun c φ h => by
    refine mem_ex_of_norm_le (pow_mem ((ex intStep).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← neg_one_zpow_mul_self3 u m]
    exact ((mul_le_mul (le_abs_self c) (hMulLeftLe u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hRegI : scaleFactor6 (ex intStep) fun u => I • permutationTags (t u) := .smul (.stack fun i => .of_scalar_mem (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have hRegMulVec : scaleFactor6 (ex intStep) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.ratio_scalar_descends l).sub2 hRegI).congr_on_domain fun u m => by
    rw [← neg_one_zpow_mul_self3 u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace hRegMulVec : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex intStep := norm_mem_iff_coords_mem.2 fun i => hRegMulVec (LinearMap.proj i)
  replace hRegMulVec : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex intStep := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex intStep).smul_mem (pow_mem (add_mem (one_mem _) hRegMulVec) N) (C' : ℂ)
  have hRegInv : scaleFactor6 (ex intStep) fun u => (A u)⁻¹.map ofReal := .ofEntries fun i j => mem_exp_growth_of_real_bound hRegMulVec fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have hRegAd : scaleFactor6 (ex intStep) fun u => ad D.L ℂ (-(I • permutationTags (t u))) := hRegI.ratio_scalar_descends (PureShimura2.L.adLinear D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', hFRest⟩ : ∃ F' : ℂ → Frame2 D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • permutationTags (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex intStep := ⟨_, fun _ => rfl, (((scaleFactor6.const 1).add hRegAd).translateWitt.mul (hRegInv.translateWitt.mul (.const (of F)))).partitionEntropy⟩
  have hMem : (fun u => evalMatrix2 σ (of (F' u))) ∈ ex intStep := eval_mem_of_variables_mem (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => hFRest x.1 x.2) σ
  have hExpMem : ∀ χ, (fun u => MixedShimura2.hIdem4 (splitting_map ℂ χ ⬝ᵥ -(I • permutationTags (t u)))) ∈ ex intStep := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖splitting_map ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [permutationTags] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have hFMem : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex intStep := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine mem_ex_of_norm_le ((ex intStep).smul_mem (hExpMem χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.of_real_mem_grade (a2 u m)))) _ _ (ack_iterate_bound u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine mem_ex_of_norm_le (mul_mem (pow_mem (sum_mem hFMem) q) (pow_mem hMem k)) fun u _ m => ?_
  rw [← neg_one_zpow_mul_self3 u m, p _ (F' u) (e' u ▸ (ack_iterate_bound u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem extendedGroupLaw {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (hJNe6 : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem analytic_and_shift_chain_condition (a : OptimalSubvarietyInputs) (idealUnit : domainAutomorphismProperties) (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (h₀ : μ₀ ∈ periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {Γ Λ} (gp : e.IsLevelCompatible M Γ) (le : Λ ≤ Γ)
    (lv : F.CanonicalHeights2) {packing baseLevel4} (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M packing) (b : B.D.Base M θ baseLevel4) {k : ℕ} {s : Finset (Vec2 n ℚ)} {f : Vec2 n ℚ → Frame2 D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, IsForm2 D μ₀ Λ k χ (f χ)) (c₀ : MixedShimura2.PreservesUpper g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, IsAdaptedFrame2 D μ₀ μ F → stateAt (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : SquareMatrix (complexDimension2 D μ₀) ℂ), evalMatrix2 σ (F * u) = u.det ^ q * evalMatrix2 σ F) ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → evalMatrix2 σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * evalMatrix2 σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ hermitianDomain2 D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' hermitianDomain2 D μ₀ → LocalUniformizationData M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ FunctionalTranscendence.ShiftChainCondition U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := down2 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, hEProp, hE⟩ := exists_even_power_transformation_law a blockSumEmbedding
  obtain ⟨j, hJ, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, IsAdaptedFrame2 D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * evalMatrix2 σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ q * evalMatrix2 σ (of (F₁ (l (MixedShimura2.inducedMap z.1, permutationTags z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', hEProp.ne', hJ.ne']
  · obtain ⟨β, u1, δ, hLeMul3, hLeMul5, u4⟩ := gp.2.1 γ (le u)
    have m' := (exists_preimage_isFrame_aut (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (MixedShimura2.fixes_low_of_mem_level_group a.l u1) (((lv _ M).1 δ).1 hLeMul3).1 hLeMul5 u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ hLeMul3 _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((exists_preimage_isFrame_aut (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (modularAction β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact extendedGroupLaw v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' hermitianDomain2 D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.hAnalytic2 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.hAnalytic2 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact analyticAt_comp_of_mem_image fx h₀ hf p (h.hAnalytic2 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, hFirstPart, hSecondPart⟩ := o.discBound β xl
  exact mem_strip_iff_growth.1 (mul_mem (pow_mem (section_mem_expAlgebra fx h₀ hf p idealUnit im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem hFirstPart _) (pow_mem hSecondPart _)))

theorem proportional_symm {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem proportional_trans {κ : Type} {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem chart_assembly (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (anchor : AnalyticUniformizationInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (normExponent : ProductModelAndOrbitCriterion) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (complexDimension2 : embeddingDomainCorrespondence) (idealUnit : domainAutomorphismProperties)
    (hOrderAux : formClosureAndSeparation) (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) : FormClosedImpliesCoordinateClosed := fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (normExponent g))
      (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (al g) (level_locus_subvariety_and_dim a d quadratic_limit_of_bounded_defect al g)))) fun M M0 ⟨⟨⟨c, packing, hCSpec⟩, normExponent⟩, quadratic_limit_of_bounded_defect, al, a0⟩ r 𝔲 𝒟 hNilpotentComm B κ _ θ baseLevel4 b
        n D μ₀ e Γ h₀ gp W cl => by
  have blockSumEmbedding := a.b.hMLeB2 g r M c packing hCSpec
  obtain ⟨-, normExponent⟩ := normExponent r 𝔲 𝒟 hNilpotentComm B κ θ baseLevel4 b
  obtain ⟨⟨𝒯, hTSpec⟩, quadratic_limit_of_bounded_defect, -⟩ := quadratic_limit_of_bounded_defect r 𝔲 𝒟 hNilpotentComm B κ θ baseLevel4 b
  have top : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial)
  obtain ⟨ad, un, hMem2⟩ := (complexDimension2 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have hTopProp : TorsionMatrixCompatibility (e.hLabelCoord ⊤) (e.σ μ₀) := ⟨ad.1.left_combined_of_linear_input a.l, PureShimura2.L.compatible_of_admissible ad.2⟩
  obtain ⟨G, Φ, π, hGSpec⟩ := interp a y d t lc anchor.hSum8 M0 hNilpotentComm hTopProp
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 hNilpotentComm B κ θ baseLevel4 b _ _ hTopProp (un le_top)).1
  have evalMatrix2 := (a0 r 𝔲 𝒟 hNilpotentComm B κ θ baseLevel4 b _ _ hTopProp).1
  rw [hMem2, top] at hGSpec z₁ evalMatrix2
  have X := fun μ m => hGSpec.im.2 ⟨μ, m, rfl⟩
  have st := (((hOrderAux n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ hermitianDomain2 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ levelOrbit M {x} → NonzeroScalarProportional (stateAt 𝒟.θ θ x) (stateAt 𝒟.θ θ z) := fun x m z m' i => (normExponent x m z m').2
    (orbit_hull_mono (W' := pairedLocus _ x) (Set.singleton_subset_iff.2 ⟨MixedShimura2.mem_own_lie_domain _ m.1, paired_point_mem_domain m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ hermitianDomain2 D μ₀, NonzeroScalarProportional (stateAt 𝒟.θ θ (e.σ μ)) (stateAt 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((normExponent _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, NonzeroScalarProportional (stateAt 𝒟.θ θ (e.σ μ)) (stateAt 𝒟.θ θ z)}
  have hCover : ∀ z ∈ V, ∃ μ ∈ W, z ∈ levelOrbit M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (MixedShimura2.eq_zero_iff_of_proportional (s₁ k) j).2 ((z₁.le (mem_orbit_hull ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (proportional_trans j (proportional_symm (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ coordForm (stateAt (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((quadratic_limit_of_bounded_defect ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨mem_domain_of_mem_leaf k, μ, i, proportional_trans j ((normExponent x m z (mem_domain_of_mem_leaf k)).2 (mem_orbit_hull k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := evalMatrix2.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := hCover z j
    (z₀.le (orbit_hull_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ levelOrbit M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F hF => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s hF
  obtain ⟨c₀, 𝒰, c0, hCover2, un⟩ := exists_local_uniformization_at_point a y anchor M0 hCSpec b hTSpec (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π hGSpec evalMatrix2
  obtain ⟨φ, g1, -, g2, compactness3⟩ := analytic_and_shift_chain_condition a idealUnit down2 fx im h₀ e gp le_rfl y.lv blockSumEmbedding b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ nonvanishingLocus (B.X r) (stateAt (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := hGSpec.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := hGSpec.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := hGSpec.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.eq_zero_of_dual_comp fun φ => (Submodule.mem_bot ℚ).1 (PureShimura2.L.mem_span_iff_functionals.1 s0 φ)
    rw [← e1, ← e2, PureShimura2.L.ad_zero, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' hCover2
  obtain ⟨P, zc⟩ := o.zariski_closure_is_submonoid ⟨v, m₁⟩
  obtain ⟨compactness3, hSpec⟩ := compactness3 _ G Φ π 𝒰 U subset_rfl hGSpec c0 o
  obtain ⟨U', -, u1, hLeMul3, P', -, hLeMul5⟩ := FunctionalTranscendence.P.boundedDenominator_holds3 a.G.f.hMonomialLift G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    compactness3 (fun γ u v m => g2 v m _ (U.exists_stabilize_of_monotone γ u v m).1 (U.exists_stabilize_of_monotone γ u v m).2.symm) hSpec
  rw [u1, hLeMul3] at hLeMul5
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 hLeMul5 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (MixedShimura2.eval_bind _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (MixedShimura2.AnalyticUniformization.theta_ratio_closure _ _ (B.X r) (stateAt (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨hCover2, by rw [← e1, ← show U.x v = ratioCoords2 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((MixedShimura2.eq_zero_iff_of_proportional l (proportional_of_mem_orbit y blockSumEmbedding b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := hCover z j
    refine (MixedShimura2.eq_zero_iff_of_proportional l (proportional_of_mem_orbit y blockSumEmbedding b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 hLeMul5 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F hF))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end MixedShimura3.LocalUniformization
