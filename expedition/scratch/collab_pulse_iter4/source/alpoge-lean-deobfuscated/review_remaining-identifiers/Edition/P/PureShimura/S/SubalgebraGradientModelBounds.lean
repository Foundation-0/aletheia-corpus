/- Reading edition
Derives gradient model statements for subalgebras from a uniform point stabilizer bound,
using bounded integer data and Cartan matrix weight arguments.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.S.SpecializationKernelsAndDeterminants
import P.PureShimura.E.EquivariantProjectionLatticeLift
import P.PureShimura.G.GaloisActionOnRationalTori

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix Complex PureShimura2.L PureShimura2.LT PureShimura2.LT.A

theorem gradient_models_of_stabilizer_bound (uniform_point_stabilizer_bound : GeometricPointStabilizers.uniformPointStabilizerBound) (cm : LinearGroup.IsogenyImageLevelCompatibility) : TangentSymplecticCorrespondence.CoprimeTorsionKernelCriterion := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := uniform_point_stabilizer_bound D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨hBoundLeft, hBoundRight⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := exists_rational_inverse_and_fixed_iff_ker hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 hBoundLeft hBoundRight
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨hAdjointPairs, hkAddTwo, hLower, hWeightedMul⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (matrixCentralizer t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixCentralizer]; simp] at hWeightedMul
  refine ⟨_, N, n1, K.absoluteHeight_iff.2 ⟨n0, hAdjointPairs, a1.2.2, ⟨harm.inv2 a1.2.2.1 hAdjointPairs, fun x b => ?_⟩, hkAddTwo, hLower⟩, a2, hWeightedMul a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show realMatrix _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← ratMatrixToReal_mul, mul_eq_one_comm.1 hAdjointPairs, realMatrix_one, one_mulVec]

theorem exists_other_weight {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.eligible A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.wronskianDet2 A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem reduction_lemma (ignoreExtra : SubdataAndModularForms.positiveRepresentationTraceBounds) : TangentSymplecticCorrespondence.RankEmbeddingsFromSampling := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, hn0⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (hn0 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := mem_span_iff_functionals.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (ratToComplex_ad_mulVec y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_centralizer_iff2.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_mul_vec_antisymm x y))).resolve_left u
  replace al := al j
  obtain ⟨F, hR, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := degree_blockSum_ge P
  refine ignoreExtra D ⟨fun e => z (funext fun i => int_eq_of_imaginary_smul ((third_joint_of_generation_and_bounds P σ i).symm.trans ?_) (galoisMap_ne_zero (t.e0 i))), hn0⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, hR, r2⟩
  · rw [show permutationTags D.y₀ = 0 from funext fun k => by simp [permutationTags, e]]; simp
  obtain ⟨μ', w, hNotFirst, hNotSecond⟩ := exists_other_weight P.isActiveSlot.1 hR r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have hNotRel : ¬ Place2 E σ ρ := fun h => (h.eq_zero_of_zsmul_eq_zero cm).elim (fun h => hNotFirst (weights_eq_of_agree P h)) fun h => hNotSecond (weights_neg_of_conj P h)
  obtain ⟨π, p1, p2, hPiFirst, hPiSecond, -⟩ := consequence_of_common_and_shared D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (hLowBound3 _ z) = ad D.L ℂ (hLowBound3 _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (hPiSecond _ v).trans (hPiFirst _ v)
    ext i j
    simpa [ad_ratToComplex, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : SquareMatrix D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.isActiveSlot.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (e_mem_generated i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ generatedLieSubmodule D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.projective_height_properties i (by simpa only [galoisMap_galoisMap_symm] using t.stabilizer_proj_eq_of_cond_indep F hNotRel (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end PureShimura2.LatticeModel.Reduction25
