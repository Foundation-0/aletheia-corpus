/- Reading edition
Shows trace of squared representation images of suitable semisimple elements lie in a
given subfield and deduces rational Killing-form values along intertwining rational
embeddings.
-/

import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.A.AdjointIntertwiningRealCast
import P.PureShimura.D.DescendedHeightWitnessEmbedding
import P.PureShimura.A.AutomorphismsAndCongruenceTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
open PureShimura2 PureShimura2.Datum2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.logDisc Submodule
open Module.End (eigenspace mem_eigenspace_iff)
open scoped PureShimura2.N.NilpotentOrbitDegeneration
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}

theorem embed2 {m : ℕ} (S : Subfield ℂ) (ρ : Vec2 H.n ℂ →ₗ[ℂ] SquareMatrix m ℂ) (h : ∀ u v, ρ (ad H.L ℂ u *ᵥ v) = ρ u * ρ v - ρ v * ρ u) {y : Vec2 H.n ℂ}
    (c : ad H.L ℂ y ^ 3 = -ad H.L ℂ y) : (ρ y * ρ y).trace ∈ S := by
  have ev : ∀ μ v, v ≠ 0 → ρ y *ᵥ v = μ • v → I * μ ∈ S := fun μ v v0 e => by
    let W := ⨆ ν ∈ {ν | I * (ν - μ) ∈ S}, eigenspace (ρ y).mulVecLin ν
    have m : ∀ ν w, I * (ν - μ) ∈ S → ρ y *ᵥ w = ν • w → w ∈ W := fun ν w a b =>
      mem_iSup_of_mem ν (mem_iSup_of_mem a (mem_eigenspace_iff.2 b))
    obtain ⟨P, p1, p2⟩ := proj W
    have pp : P * P = P := by simpa using p2 1 fun _ k => by rwa [one_mulVec]
    have sh : ∀ x a, I * a ∈ S → ad H.L ℂ y *ᵥ x = a • x → P * ρ x * P = ρ x * P := fun x a s k => p2 _ fun w u =>
      (iSup₂_le fun ν n w u => m (ν + a) (ρ x *ᵥ w) (by rw [add_sub_right_comm, mul_add]; exact add_mem n s) (by
        have := h y x
        rw [k, map_smul, eq_sub_iff_add_eq] at this
        rw [mulVec_mulVec, ← this, add_mulVec, smul_mulVec, ← mulVec_mulVec, show ρ y *ᵥ w = ν • w from mem_eigenspace_iff.1 u,
          mulVec_smul, add_smul, add_comm]) : W ≤ W.comap (ρ x).mulVecLin) u
    have st : ∀ x, P * ρ x * P = ρ x * P := fun x => by
      have k := congrArg (· *ᵥ x) c
      simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at k
      have s : ∀ a : ℂ, a * a = -1 → I * a ∈ S → _ := fun a q s => sh (ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x + a • ad H.L ℂ y *ᵥ x) a s (by
        rw [mulVec_add, k, mulVec_smul, smul_add, smul_smul, q, neg_one_smul, add_comm])
      have s0 := sh (x + ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x) 0 (by simp) (by rw [mulVec_add, k, add_neg_cancel, zero_smul])
      have s1 := s I I_mul_I (by simp)
      have s2 := s (-I) (by simp) (by simp)
      simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at s0 s1 s2
      linear_combination (norm := module) s0 - (2⁻¹ : ℂ) • s1 - (2⁻¹ : ℂ) • s2
    have t0 : (ρ y * P).trace = 0 := exists_pth_power_decomp ((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ρ)) (fun u v => by
      change trace (ρ _ * P) = 0
      rw [h, sub_mul, trace_sub, mul_assoc, mul_assoc, ← st v, ← st u, mul_assoc P, mul_assoc P, ← mul_assoc, ← mul_assoc (ρ v),
        trace_mul_comm, sub_self]) y
    have t1 : P.trace = Module.finrank ℂ W := (trace_toLin'_eq P).symm.trans (LinearMap.IsProj.trace
      ⟨fun x => (p1 _).1 ((mulVec_mulVec ..).trans (congrArg (· *ᵥ x) pp)), fun x k => (p1 x).2 k⟩)
    have t2 : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, m μ v (by simp) e⟩, fun k => v0 (congrArg Subtype.val k)⟩).ne'
    have hTraceMem : (ρ y * P - μ • P).trace ∈ S.toAddSubgroup.comap (AddMonoidHom.mulLeft I) := by
      rw [trace_eq_sum_roots_charpoly]
      refine multiset_sum_mem _ fun ν k => by_contra fun n => ?_
      obtain ⟨w, w0, k⟩ := exists_root_of_pow_eq.1 k
      have n0 : ν ≠ 0 := fun z => n (z ▸ zero_mem _)
      have f : P *ᵥ w = w := smul_right_injective _ n0 (show ν • _ = ν • _ by
        rw [← mulVec_smul, ← k, mulVec_mulVec, mul_sub, ← mul_assoc, st, mul_smul_comm, pp])
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, f, sub_eq_iff_eq_add, ← add_smul] at k
      exact w0 (disjoint_def.1 ((Module.End.eigenspaces_iSupIndep (ρ y).mulVecLin).disjoint_biSup (x := ν + μ)
        (y := {ν | I * (ν - μ) ∈ S}) fun z => n (by simpa using z)) w (mem_eigenspace_iff.2 k) ((p1 w).1 f))
    rw [trace_sub, t0, trace_smul, t1] at hTraceMem
    have := S.div_mem (neg_mem (show I * _ ∈ S from hTraceMem)) (natCast_mem S (Module.finrank ℂ W))
    rwa [zero_sub, mul_neg, neg_neg, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ t2] at this
  rw [trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun ν k => ?_
  obtain ⟨w, w0, k⟩ := exists_root_of_pow_eq.1 k
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self ν
  have : I * s ∈ S := by
    by_cases z : ρ y *ᵥ w + s • w = 0
    · simpa using ev (-s) w w0 (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z)
    · exact ev s _ z (by rw [mulVec_add, mulVec_mulVec, k, mulVec_smul, smul_add, smul_smul, add_comm])
  rw [show s * s = -(I * s * (I * s)) by linear_combination s * s * I_mul_I]
  exact neg_mem (mul_mem this this)
theorem hBoxBound2 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) {y : Vec2 H.n ℝ} (c : ad H.L ℝ y ^ 3 = -ad H.L ℝ y) :
    ∃ q : ℚ, (realMatrix φ *ᵥ y) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ realMatrix φ *ᵥ y = q := by
  have hc : ∀ Z, ad D.L ℂ ((realMatrix φ).map ofReal *ᵥ Z) * (realMatrix φ).map ofReal = (realMatrix φ).map ofReal * ad H.L ℂ Z := fun Z => by
    obtain ⟨u, v, rfl⟩ := exists_iterated_contraction Z
    have r : ∀ x, ad D.L ℂ (permutationTags (realMatrix φ *ᵥ x)) * (realMatrix φ).map ofReal = (realMatrix φ).map ofReal * ad H.L ℂ (permutationTags x) :=
      fun x => by rw [ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, real_ad_intertwine a]
    rw [mulVec_add, mulVec_smul, ad_add, ad_add, ad_smul, ad_smul, ← complexify_mulVec2, ← complexify_mulVec2]
    exact intertwines_add (r u) (intertwines_smul I (r v))
  obtain ⟨q, e⟩ := embed2 (Rat.castHom ℂ).fieldRange (adLinear D.L ℂ ∘ₗ ((realMatrix φ).map ofReal).mulVecLin) (fun u v =>
    (congrArg (ad D.L ℂ) (intertwines_mulVec (hc u) v).symm).trans (ad_bracket_eq_commutator _ _)) (y := permutationTags y) (by
      rw [ad_complexify]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans ((congrArg _ c).trans (map_neg ofRealHom.mapMatrix _)))
  refine ⟨q, ofReal_injective ?_⟩
  change (q : ℂ) = (ad D.L ℂ (_ *ᵥ _) * ad D.L ℂ (_ *ᵥ _)).trace at e
  rw [killing_eq_trace_ad_mul, ofReal_ratCast, e, ← complexify_mulVec2, ad_complexify, ← complexMatrix_mul]
  simp [trace]
theorem killing_form_pullback_proportional : realizedFrameIdentities := fun H D φ s a => by
  have u := (killing_det_ne_zero (R := ℚ) H.mem).isUnit
  obtain ⟨ω, e⟩ : ∃ ω, PureShimura2.killingMatrix2 H.L ℚ * ω = φᵀ * PureShimura2.killingMatrix2 D.L ℚ * φ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have w : ω ∈ PureShimura2.W.boundedIntegralGeneratorData H := fun z => ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, e, ← neg_inj, ← neg_mul (_ * _) ω, ← ad_transpose_killing, mul_assoc _ _ ω, e, Matrix.mul_assoc _ φ, a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, a, transpose_mul, Matrix.mul_assoc φᵀ,
      Matrix.mul_assoc φᵀ _ᵀ, ad_transpose_killing, Matrix.mul_neg, Matrix.neg_mul])
  obtain ⟨r, f, p, f1, -⟩ := PureShimura2.SubdataAndModularForms.A.exists_orthogonal_projector_decomposition H
  obtain ⟨i, n⟩ : ∃ i, f i *ᵥ H.y₀ ≠ 0 := by_contra fun k => s.1 (by
    rw [← one_mulVec H.y₀, ← f1, sum_mulVec]; exact Finset.sum_eq_zero fun i _ => by_contra fun n => k ⟨i, n⟩)
  obtain ⟨c, hc⟩ := (p i).2.2.2 _ (ModularFunctionBounds.GaloisTransferData.centralizer_cast_slot w)
  have hAdCube : ad H.L ℝ (f i *ᵥ H.y₀) ^ 3 = -ad H.L ℝ (f i *ᵥ H.y₀) := by
    rw [(p i).1.ad, Commute.mul_pow ((p i).1 _).symm, H.mem.1, pow_three, (p i).2.1, (p i).2.1, mul_neg]
  have hNilp := (height_bound_of_offdiag EntrywiseAnalyticAt.P.base_point_mem_domain).cartanForm_pos n
  rw [ModularFunctionBounds.SameWeightHeightLe.localForm_eq_neg_killing_of_commute (show ad H.L ℝ H.y₀ *ᵥ _ = 0 by rw [mulVec_mulVec, (p i).1, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero])] at hNilp
  replace hc : realMatrix ω *ᵥ f i *ᵥ H.y₀ = c • f i *ᵥ H.y₀ := by rw [mulVec_mulVec, hc, smul_mulVec]
  generalize f i *ᵥ H.y₀ = y at n hAdCube hNilp hc
  obtain ⟨q, h⟩ := hBoxBound2 a hAdCube
  obtain ⟨q', h'⟩ := hBoxBound2 (φ := (1 : SquareMatrix H.n ℚ)) (fun x => by simp) hAdCube
  rw [realMatrix_one, one_mulVec] at h'
  replace h : y ⬝ᵥ ((realMatrix φ)ᵀ * PureShimura2.killingMatrix2 D.L ℝ * realMatrix φ) *ᵥ y = q := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose, h]
  rw [← ModularFunctionBounds.SameWeightHeightLe.realMatrix_killingMatrix, show (realMatrix φ)ᵀ = realMatrix φᵀ from rfl, ← ratMatrixToReal_mul,
    ← ratMatrixToReal_mul, ← e, ratMatrixToReal_mul, ModularFunctionBounds.SameWeightHeightLe.realMatrix_killingMatrix, ← mulVec_mulVec, hc, mulVec_smul, dotProduct_smul, h'] at h
  obtain rfl : c = (q / q' : ℚ) := by
    rw [Rat.cast_div]; exact eq_div_of_mul_eq (h' ▸ neg_ne_zero.1 hNilp.ne') h
  refine ⟨q / q', ?_⟩
  rw [← e, show ω = (q / q') • 1 from sub_eq_zero.1 (by_contra fun z => n (Top.KernelBound.injective_realCast_of_ker (LinearMap.ker_eq_bot.2 (ModularFunctionBounds.SameWeightHeightLe.mulVec_injective_of_ne_zero s
    (ModularFunctionBounds.SameWeightHeightLe.sub_mem3 w fun x => by simp) z)) (show realMatrix _ *ᵥ y = realMatrix _ *ᵥ 0 by
      rw [sub_eq_add_neg, ← neg_smul, ModularFunctionBounds.SameWeightHeightLe.cast_add7, ModularFunctionBounds.SameWeightHeightLe.cast_smul6, realMatrix_one, add_mulVec, hc, smul_mulVec, one_mulVec, mulVec_zero,
        Rat.cast_neg, neg_smul, add_neg_cancel]))), mul_smul_comm, mul_one]

end PureShimuraBounds2.ThetaCoordinateBounds.MatrixSubspaceSizeProperties
