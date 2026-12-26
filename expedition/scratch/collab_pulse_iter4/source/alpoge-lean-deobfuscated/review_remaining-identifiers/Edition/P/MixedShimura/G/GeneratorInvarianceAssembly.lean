/- Reading edition
Proves that an inclusion of conjugated Lie algebras is an equality and combines frame and
transport inputs to show invariance under generators forces every family member into the
locus.
-/

import P.MixedShimura.R.RationalSpansAndIntegerPairings
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G

theorem pre_finiteness_statement_holds (hSum8 : AnalyticUniformization.hLambdaBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (hGLe4 : ThetaAndLieBounds.FactorNormBound) (hEstimate13 : uniformHeightOrSubspace.CellProjectionEstimates) (exists_point_coord : uniformHeightOrSubspace.gramFH2) (vanishingReduction2 : uniformHeightOrSubspace.VanishingPropagation) : PointMorphisms := by
  intro g r
  obtain ⟨κ, hκ⟩ := hGLe4 g 1 one_pos
  obtain ⟨C, hC, hT⟩ := hEstimate13 g
  obtain ⟨cF, hF⟩ := exists_point_coord g
  obtain ⟨c₂, h₂⟩ := vanishingReduction2 g
  obtain ⟨e, he⟩ := exists_pow_bound_const_mul C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS hTwo hq h0 hm hb hact hTransfer hε hEvalSmul
  have hImpl : ∀ τ, Siegel2.IsAdmissibleExtension 𝔥 τ → Siegel2.TorsionMatrixCompatibility 𝔥 τ := fun τ h => ((hBlock5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (hImpl _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (hTwo hx)
  obtain ⟨v, hVSpec⟩ := ((overflow_le_bucket_capacity g 𝔥 _ (hImpl _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hBPow : Control (B ^ (e + 1)) v := by
    refine bound_mono8 ((hT 𝔥 _ N' v (hImpl _ a0) hVSpec).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at hEvalSmul
  generalize B ^ (e + 1) = X at x1 hBPow hEvalSmul
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hF (uniformHeightOrSubspace.toReal2 v)
  have hw : ∀ T ∈ siegelBlockMatrices g r, AnalyticUniformization.upperTriangularCoords (tau2 T) ∈ heightSubmodule g ∧ imagPartMatrix (AnalyticUniformization.upperTriangularCoords (tau2 T)) = hcLe2 (tau2 T) := fun T hT => by
    have e1 := (hSum8 g).1 (tau2 T) hT.2
    exact ⟨by change sym _ ∈ siegelProof g; rw [e1]; exact hT.2, congrArg hcLe2 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨bound_mono8 (hS γ hγ).1 x1, bound_mono8 (hS γ hγ).2 x1⟩) hBPow _ hm (bound_mono8 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (hImpl _ a0) hVSpec).1 (le_trans (le_of_eq (by ring)) hEvalSmul) fun γ ⟨L, hLBound, hLSpec⟩ => by
      obtain ⟨hLeft, hRight⟩ := hTransfer γ ⟨L, hLBound.trans (by nlinarith), hLSpec⟩
      rw [← hact, ← (hw _ hLeft.1).2]
      refine ((hPhiSpec _ (hw _ hLeft.1).1).2 X _ hX (by rw [(hw _ hLeft.1).2]; exact bound_mono8 hLeft.2.2.1 x1)).2 fun p q => ?_
      refine hRight (fun T => Φ (AnalyticUniformization.upperTriangularCoords (tau2 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((hPhiSpec _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact bound_mono8 hT.2.2.1 x1)).1
          (entryBound_intCast_iff.2 hBPow) p q) fun T h => ?_
      rw [(hPhiSpec _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (hImpl _ (hq T h)) hVSpec).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (hBlock5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((locUnif g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (hImpl _ a0) hVSpec).2.2.2.1 _ (key τ hτ))⟩)

theorem eq_of_conjugate_and_le {G : ℕ} (γ : SubFamily G) {𝔩 liePrime : Lie G} (h : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) (hle : liePrime ≤ 𝔩) : liePrime = 𝔩 := by
  have e : ∀ A : MatrixFamily G ℚ, conjAction3 ℚ γ A = intToRat γ.1 * A * (intToRat γ.1)⁻¹ := fun A => by rw [← rat_matrix_inv]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨intToRat γ.1 * A.1 * (intToRat γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← conjAct_inv_conjAct γ A.1, ← conjAct_inv_conjAct γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => conjAction3 ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : intToRat γ.1 * B.1 * (intToRat γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem generator_invariance_proof (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullCompat : MumfordTateAlgebraStatement) (auxInput6 : ConjugationTransportStatement) (statement_of_frame_bot : SelfNormalizingFrameStatement) : GeneratorInvarianceStatement := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, hSup, hSample, hPeriod⟩ := statement_of_frame_bot g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ beta2 ⊥ T, conjAction3 ℚ (ρ γ) x ∈ beta2 ⊥ T := fun γ hγ x hx => by
    have a1 := (((hPullCompat g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.mem_lie_domain_iff_admissible.1 (hSup (n1.mem_lie_domain_iff_admissible.2 (h γ hγ)))
    have a3 := (auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 _ (D.rho_spec γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (routing_lower_bound (g + r)).1] at a3
    have hIneq := eq_of_conjugate_and_le _ a3 (sup_le (((hPullCompat g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have hMem := (hPeriod _ (D.rho_spec γ).1 x).1 hx
    rw [beta2, hIneq, ← rat_matrix_inv] at hMem
    exact hMem
  have h2 : ∀ γ, ∀ x ∈ beta2 ⊥ T, conjAction3 ℚ (ρ γ) x ∈ beta2 ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, conjAct_one]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, conjAct_mul]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (hPullCompat g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => hSample x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ degreeBlock (beta2 ⊥ T) := D.mon (beta2 ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((hPullCompat g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end MixedShimura2.Special2.MainReduction3
