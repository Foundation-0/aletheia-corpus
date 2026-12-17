/- Reading edition
Develops entrywise matrix analyticity and uses a basis of the adjoint i-eigenspace with
domain correspondences to construct normalized analytic frame coordinates.
-/

import P.SpecialSubvarieties.C.ComplexStructureEigenspaces

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.AnalyticFrames
open Matrix Complex Siegel4 Finset HermitianTransfer.B HermitianTransfer.FrameTransport
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

open Siegel2 (toC residue_partition_sum_mem realSliceMatrix co sliceToPoint conjugateTauMatrix slice periodGraphInclusion periodGraphQuotient)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def EntrywiseAnalyticAt (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem EntrywiseAnalyticAt.const (A : Matrix κ μ ℂ) : EntrywiseAnalyticAt (fun _ => A) x := fun _ _ => analyticAt_const
theorem EntrywiseAnalyticAt.add {f f' : E → Matrix κ μ ℂ} (h : EntrywiseAnalyticAt f x) (h' : EntrywiseAnalyticAt f' x) : EntrywiseAnalyticAt (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem EntrywiseAnalyticAt.sub2 {f f' : E → Matrix κ μ ℂ} (h : EntrywiseAnalyticAt f x) (h' : EntrywiseAnalyticAt f' x) : EntrywiseAnalyticAt (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem EntrywiseAnalyticAt.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : EntrywiseAnalyticAt f x) : EntrywiseAnalyticAt (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem EntrywiseAnalyticAt.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : EntrywiseAnalyticAt f x) (h' : EntrywiseAnalyticAt f' x) :
    EntrywiseAnalyticAt (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem EntrywiseAnalyticAt.of2 [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : EntrywiseAnalyticAt (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem EntrywiseAnalyticAt.stack [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : EntrywiseAnalyticAt f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem EntrywiseAnalyticAt.ratio_scalar_descends [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : EntrywiseAnalyticAt f x) :
    EntrywiseAnalyticAt (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.stack
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem EntrywiseAnalyticAt.det (h : EntrywiseAnalyticAt f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem EntrywiseAnalyticAt.inv2 (h : EntrywiseAnalyticAt f x) (d : (f x).det ≠ 0) : EntrywiseAnalyticAt (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (EntrywiseAnalyticAt.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem GeometricPointStabilizers (h : J₀ ∈ periodPoints2 L) : automorphicSpace L J₀ * (automorphicSpace L J₀ * automorphicSpace L J₀) = -automorphicSpace L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [automorphicSpace, ← ad_map_of_real]
  exact this

theorem x_transcendence_basis_of_generators (h : J₀ ∈ periodPoints2 L) : ∃ (B : Matrix (Fin n) (Fin (complexDimension2 L J₀)) ℂ) (C : Matrix (Fin (complexDimension2 L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, automorphicSpace L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((automorphicSpace L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ automorphicSpace L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((automorphicSpace L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [automorphicSpace, ← ad_map_of_real]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have one_le_I_two : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have hRangeEq : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have hSymCast : ∀ y : Fin n → ℝ, (automorphicSpace L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [automorphicSpace, ← ad_map_of_real]; simp [mulVec, dotProduct]
    refine ⟨⟨automorphicSpace L J₀ *ᵥ automorphicSpace L J₀ *ᵥ (fun i => (y i : ℂ)) + I • automorphicSpace L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        GeometricPointStabilizers h, neg_mulVec]
    · show ((automorphicSpace L J₀ *ᵥ automorphicSpace L J₀ *ᵥ (fun i => (y i : ℂ)) + I • automorphicSpace L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [hSymCast, hSymCast]
      simp)
  have d : Module.finrank ℂ F = complexDimension2 L J₀ := by
    rw [complexDimension2, Matrix.rank, ← hRangeEq, LinearMap.finrank_range_of_inj one_le_I_two, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem matrix_ext_of_mul_vec {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem left_supplement_of_base (pt : DomainPointsHaveHermitianLifts) (jet_block_map_eq_top : HermitianPointsHaveDomainLifts) : AnalyticFrameCoordinates := by
  intro g n m L J₀ c h
  obtain ⟨B, C, hBCSpec, hB⟩ := x_transcendence_basis_of_generators h
  have e0 : automorphicSpace L J₀ * B = I • B := matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (rhoLinear ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (rho_linear_injective c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CoordinateFamily g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.logHeight2 c.τ₀, rhoLinear ℂ c (ζ s) = residue_partition_sum_mem c.τ₀ s ∧
      automorphicSpace L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (periodGraphQuotient (conjugateTauMatrix c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (periodGraphInclusion (conjugateTauMatrix c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (residue_partition_sum_mem c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have hKillingAnti : killingMatrix2 L ℂ * automorphicSpace L J₀ = -((automorphicSpace L J₀)ᵀ * killingMatrix2 L ℂ) := eq_neg_of_add_eq_zero_right (ad_skew_killing _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ adLinear L ℂ ∘ₗ ζ).domRestrict (slice c.logHeight2 c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ killingMatrix2 L ℂ *ᵥ automorphicSpace L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ killingMatrix2 L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, hKillingAnti, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ killingMatrix2 L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (automorphicSpace L J₀ *ᵥ automorphicSpace L J₀ *ᵥ v + I • automorphicSpace L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            GeometricPointStabilizers h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have hAppliedB := a (B *ᵥ w)
        rw [ad_mul_vec_antisymm, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_skew_killing (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_mul_vec_antisymm, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at hAppliedB
        linear_combination (-I / 2) * hAppliedB - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ killingMatrix2 L ℂ *ᵥ v) * I_sq
      have hZetaZero : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (killing_det_ne_zero h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [hZetaZero, map_zero] at r
      exact Subtype.ext (((Siegel2.subalgebra_gradient_models g _ c.mem).2.1 0 (zero_mem _) (by simp [IsInfinitesimallySymplectic])).unique
        ⟨(split c s.2).1, by rw [realSliceMatrix, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [realSliceMatrix, residue_partition_sum_mem]⟩))
  obtain ⟨l1, hL1Spec, hRoutingCount, -⟩ := Siegel2.cayley_chart_properties g _ c.mem
  let U : Frame2 L J₀ → Matrix (Fin (complexDimension2 L J₀)) (Fin (complexDimension2 L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (automorphicSpace L J₀ * automorphicSpace L J₀ + I • automorphicSpace L J₀)) * of F
  let S : Frame2 L J₀ → CoordinateFamily g := fun F => ((slice c.logHeight2 c.τ₀).subtype ∘ₗ μ) ((1 + automorphicSpace L J₀ * automorphicSpace L J₀) * of F * (U F)⁻¹)
  have hZetaFixB : expAd L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [hRoutingCount, map_zero, expAd, ad_eq_ad_linear, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.Corresponds τ x → IsAdaptedFrame2 L J₀ x (expAd L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * killingMatrix2 L ℂ * (expAd L (ζ (co c.τ₀ τ)) * B) = Bᴴ * killingMatrix2 L ℂ * B ∧ ∀ F, IsAdaptedFrame2 L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = expAd L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := chart2 o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨one_le_I_two, hc⟩ := hc _ r
    have mu : ((slice c.logHeight2 c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : automorphicSpace L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * automorphicSpace L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← ad_bracket_eq_commutator, z, ad_eq_ad_linear, ad_eq_ad_linear, map_neg, map_smul]
    have ex : expAd L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [expAd, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : automorphicSpace L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : automorphicSpace L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize expAd L (-ζ (co c.τ₀ τ)) = X' at one_le_I_two
    generalize expAd L (ζ (co c.τ₀ τ)) = X at one_le_I_two hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (automorphicSpace L J₀ * automorphicSpace L J₀ + I • automorphicSpace L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + automorphicSpace L J₀ * automorphicSpace L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have hEigenB : Bᴴ * killingMatrix2 L ℂ * automorphicSpace L J₀ = I • (Bᴴ * killingMatrix2 L ℂ) := by
      rw [Matrix.mul_assoc, hKillingAnti, Matrix.mul_neg, ← Matrix.mul_assoc, show (automorphicSpace L J₀)ᵀ = (automorphicSpace L J₀)ᴴ by
        rw [automorphicSpace, ← ad_map_of_real]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => affine_representation_injective c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact matrix_ext_of_mul_vec fun v => by
        rw [ad_map_of_real, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 one_le_I_two, Matrix.one_mul, hBCSpec, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * killingMatrix2 L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * killingMatrix2 L ℂ = K at hEigenB
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, hEigenB,
        Matrix.smul_mul I K, hEigenB, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have hRightInv : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, one_le_I_two, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := matrix_ext_of_mul_vec fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [hRightInv, mulVec_mulVec, automorphicSpace, ← ad_map_of_real, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, hBCSpec, one_mulVec, u, hRightInv]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, hBCSpec, Matrix.one_mul]
    have hDetNeZero : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := cancel_left_of_full_rank f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ hDetNeZero, f2.symm ▸ f1⟩
    show ((slice c.logHeight2 c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ hDetNeZero.isUnit]
  have hAnalytic : ∀ F, EntrywiseAnalyticAt U F := fun F => (EntrywiseAnalyticAt.const _).mul (EntrywiseAnalyticAt.of2 F)
  refine ⟨fun τ => (expAd L (ζ (co c.τ₀ τ)) * B :), fun F => sliceToPoint c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (hAnalytic F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - conjugateTauMatrix c.τ₀).det ≠ 0 := fun e => (hL1Spec _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := EntrywiseAnalyticAt.ratio_scalar_descends (adLinear L ℂ ∘ₗ ζ) (((((EntrywiseAnalyticAt.of2 τ).sub2 (EntrywiseAnalyticAt.const _)).inv2 d)).sub2 (EntrywiseAnalyticAt.const (c.τ₀ - conjugateTauMatrix c.τ₀)⁻¹))
    exact (((((EntrywiseAnalyticAt.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (EntrywiseAnalyticAt.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := jet_block_map_eq_top g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : EntrywiseAnalyticAt S F := EntrywiseAnalyticAt.ratio_scalar_descends _ (((EntrywiseAnalyticAt.const _).mul (EntrywiseAnalyticAt.of2 F)).mul ((hAnalytic F).inv2 e2))
    exact ((EntrywiseAnalyticAt.const (conjugateTauMatrix c.τ₀)).add (((EntrywiseAnalyticAt.const _).add a).inv2
      (by rw [e1]; exact (hL1Spec _ (l1 _ o.1.1).1).2.2))).stack.analyticWithinAt
  · show (expAd L _ * B)ᴴ * _ * (expAd L _ * B) = (expAd L _ * B)ᴴ * _ * (expAd L _ * B)
    rw [hZetaFixB]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, hEqF⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (sliceToPoint c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, hEqF, rfl⟩

end HermitianTransfer.AnalyticFrames
