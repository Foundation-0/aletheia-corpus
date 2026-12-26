/- Reading edition
Shows that theta values and gradients at torsion characteristics transform proportionally
under congruence symplectic elements and that suitable characteristics give a nonsingular
matrix of theta gradients.
-/

import Mathlib
import P.MixedShimura.A.AnalyticUniformizationFramework
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

namespace ThetaGradientNondegeneracy
variable {g : ℕ}

lemma neg_inv2 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [det_neg]; intro hu; apply h
      rw [isUnit_iff_ne_zero] at hu ⊢; exact right_ne_zero_of_mul hu
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

def negElement (γ : SubFamily g) : SubFamily g :=
  ⟨-γ.1, by
    have h := γ.2
    rw [SymplecticGroup.mem_iff] at h ⊢
    simp only [transpose_neg, neg_mul, mul_neg, neg_neg]; exact h⟩

lemma map_neg_intCast (A : MatrixFamily g ℤ) : (-A).map (Int.cast : ℤ → ℂ) = -(A.map (Int.cast : ℤ → ℂ)) := by
  ext i j; simp

lemma den_neg (A : MatrixFamily g ℤ) (τ : CoordinateFamily g) : den (-A) τ = -den A τ := by
  unfold den; rw [map_neg_intCast]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₂₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, neg_add]

lemma arithmeticAction_neg2 (A : MatrixFamily g ℤ) (τ : CoordinateFamily g) : act2 (-A) τ = act2 A τ := by
  unfold act2; rw [den_neg, neg_inv2, map_neg_intCast]
  have h1 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₁ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ := by
    ext i j; rfl
  have h2 : (-(A.map (Int.cast : ℤ → ℂ))).toBlocks₁₂ = -(A.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ := by
    ext i j; rfl
  rw [h1, h2, neg_mul, ← neg_add, neg_mul_neg]

lemma of_dvd4 {N d : ℕ} {A B : MatrixFamily g ℤ} (h : CongruentMod N A B) (hd : d ∣ N) : CongruentMod d A B :=
  fun i j => (Int.natCast_dvd_natCast.2 hd).trans (h i j)

lemma shift (M : ℕ) (hM : 0 < M) (A : MatrixFamily g ℤ) (hA : CongruentMod (2 * M ^ 2) A 1) (c : LayeredIndex g M) :
    ∃ k : hNLeMul3 g → ℤ, A.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (((c i : ℕ) : ℤ) : ℂ) / M) =
      fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
  choose q hq using hA
  have hMNe : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA' : ∀ i j, (A i j : ℂ) = (((1 : MatrixFamily g ℤ) i j : ℤ) : ℂ) + 2 * (M : ℂ) ^ 2 * (q i j : ℂ) := by
    intro i j
    have h := hq i j
    rw [Matrix.sub_apply] at h
    have h' : A i j = (1 : MatrixFamily g ℤ) i j + 2 * (M : ℤ) ^ 2 * q i j := by push_cast at h; linarith
    rw [h']; push_cast; ring
  refine ⟨fun i => ∑ j, q i j * ((c j : ℕ) : ℤ), ?_⟩
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hA', add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j, (((1 : MatrixFamily g ℤ) i j : ℤ) : ℂ) * ((((c j : ℕ) : ℤ) : ℂ) / M) = (((c i : ℕ) : ℤ) : ℂ) / M := by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

end ThetaGradientNondegeneracy

open ThetaGradientNondegeneracy in
theorem theta_transform_proportional (hStepOne : ThetaAnalyticProperties) (hStepTwo : periodicity) (hStepThree : transformLaw) {g M : ℕ} (hM : 0 < M) (hTwoDvd2 : 2 ∣ M)
    (γ : SubFamily g) (hγ : CongruentMod (2 * M ^ 2) γ.1 1) (v : Point3 g) (hWitness : v ∈ heightSubmodule g) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : LayeredIndex g M,
      complexEquality (sym v) (fun i => ((c i : ℕ) : ℂ) / M) = κ * complexEquality (sym (act5 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) ∧
      den γ.1 (sym v) *ᵥ thetaGradient (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        κ • thetaGradient (sym (act5 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) := by
  have h4 : (4 : ℕ) ∣ 2 * M ^ 2 := by
    obtain ⟨k, rfl⟩ := hTwoDvd2; exact ⟨2 * k ^ 2, by ring⟩
  obtain ⟨κ, hκ, h⟩ := hStepThree g γ (of_dvd4 hγ h4) v hWitness
  refine ⟨κ, hκ, fun c => ?_⟩
  have hx : (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M := by
    funext i; simp
  obtain ⟨k, hk⟩ := shift M hM γ.1 hγ c
  obtain ⟨h1, h2⟩ := h (fun i => ((c i : ℕ) : ℂ) / M)
  obtain ⟨e1, e2⟩ := hStepTwo g M (sym (act5 γ v)) (fun i => ((c i : ℕ) : ℤ)) k hM
  have hs : repMatrix ℂ γ *ᵥ (fun i => ((c i : ℕ) : ℂ) / M) = fun i => (((c i : ℕ) : ℤ) : ℂ) / M + 2 * M * k i := by
    rw [hx]; exact hk
  rw [hs] at h1 h2
  rw [e1, ← hx] at h1
  rw [e2, ← hx] at h2
  exact ⟨h1, h2⟩

namespace ThetaGradientNondegeneracy
variable {g : ℕ}

lemma exists_nonzero_det_of_span_top {ι : Type} (w : ι → Fin g → ℂ)
    (hw : Submodule.span ℂ (Set.range w) = ⊤) : ∃ y : Fin g → ι, (of fun j a => w (y a) j).det ≠ 0 := by
  obtain ⟨κ, a, -, hSpan, hli⟩ := exists_linearIndependent' ℂ w
  rw [hw] at hSpan
  let b := Module.Basis.mk hli hSpan.ge
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨a ∘ e.symm, ?_⟩
  have hLinIndep : LinearIndependent ℂ (fun i => w (a (e.symm i))) := hli.comp e.symm e.symm.injective
  have hu : IsUnit (of fun i => w (a (e.symm i))) := linearIndependent_rows_iff_isUnit.1 hLinIndep
  have h : (of fun j a' => w ((a ∘ e.symm) a') j) = (of fun i => w (a (e.symm i)))ᵀ := by ext; rfl
  rw [h, det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma span_top_or_orthogonal_vector {ι : Type} (w : ι → Fin g → ℂ) :
    Submodule.span ℂ (Set.range w) = ⊤ ∨ ∃ ξ : Fin g → ℂ, ξ ≠ 0 ∧ ∀ i, w i ⬝ᵥ ξ = 0 := by
  rcases eq_or_ne (Submodule.span ℂ (Set.range w)) ⊤ with h | h
  · exact Or.inl h
  · right
    obtain ⟨f, hFNe, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hfx : ∀ x, f x = x ⬝ᵥ fun j => f fun k => if j = k then 1 else 0 := by
      intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, smul_eq_mul]
    refine ⟨fun j => f fun k => if j = k then 1 else 0, ?_, fun i => ?_⟩
    · intro h0; apply hFNe
      refine LinearMap.ext fun x => ?_
      rw [hfx, h0, dotProduct_zero]; rfl
    · rw [← hfx]; exact hf (Submodule.subset_span ⟨i, rfl⟩)

lemma exists_real_decomposition (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) (ξ : Fin g → ℂ) :
    ∃ η₁ η₂ : Fin g → ℝ, ∀ j, ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j = ξ j := by
  set Y := τ.map im
  set X := τ.map re
  have hY : IsUnit Y.det := isUnit_iff_ne_zero.2 hτ.2.det_pos.ne'
  set η₂ : Fin g → ℝ := -(Y⁻¹ *ᵥ fun j => (ξ j).im)
  have hYMul : Y *ᵥ η₂ = -(fun j => (ξ j).im) := by
    simp only [η₂, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨fun j => (ξ j).re + (X *ᵥ η₂) j, η₂, fun j => ?_⟩
  have hRe : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).re = (X *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.re_sum, X]
  have hIm : ((τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j).im = (Y *ᵥ η₂) j := by
    simp [mulVec, dotProduct, Complex.im_sum, Y]
  apply Complex.ext
  · rw [sub_re, hRe, ofReal_re]; ring
  · rw [sub_im, hIm, hYMul, ofReal_im]; simp

lemma symplecticJ_mulVec {R : Type} [CommRing R] (u : Fin g ⊕ Fin g → R) :
    Matrix.J (Fin g) R *ᵥ u = Sum.elim (fun j => -u (.inr j)) (fun j => u (.inl j)) := by
  funext i
  cases i <;> simp [Matrix.J, mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, Matrix.one_apply]

lemma eq_coe (τ : CoordinateFamily g) (z : SymplecticIndex g → ℝ) : realOrder τ z = complexEquality τ (fun i => ((z i : ℝ) : ℂ)) := by
  unfold realOrder complexEquality thetaTerm7
  dsimp only
  congr 1; funext n
  congr 1
  have hu : (fun j => ((n j : ℤ) : ℂ) + -((z (.inr j) : ℝ) : ℂ)) = fun j => ((n j : ℤ) : ℂ) - ((z (.inr j) : ℝ) : ℂ) := by
    funext j; ring
  rw [hu]
  have h2 : (fun j => -((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ)) =
      -((fun j => ((z (.inr j) : ℝ) : ℂ)) ⬝ᵥ (fun j => ((z (.inl j) : ℝ) : ℂ))) := by
    simp [dotProduct]
  rw [h2]; ring

end ThetaGradientNondegeneracy

namespace ThetaGradientNondegeneracy
variable {g : ℕ}

lemma hasDerivAt_theta_shift2 (hStepOne : ThetaAnalyticProperties) (M : ℕ) (v : Point3 g) (hWitness : v ∈ heightSubmodule g) (c : LayeredIndex g M) (η : SymplecticIndex g → ℝ) :
    HasDerivAt (fun t : ℝ => eval2 M (sym v) (0 + t • η) c)
      (-(2 * Real.pi * I) * ((fun i => ((η i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ
        (fromRows (sym v) (1 : CoordinateFamily g) *ᵥ thetaGradient (sym v) (fun i => ((c i : ℕ) : ℂ) / M)))) 0 := by
  set τ := sym v
  set xReal : SymplecticIndex g → ℝ := fun i => ((c i : ℕ) : ℝ) / M with hxr
  set xComplex : hNLeMul3 g → ℂ := fun i => ((c i : ℕ) : ℂ) / M with hxc
  set etaComplex : hNLeMul3 g → ℂ := fun i => ((η i : ℝ) : ℂ) with hChartAux
  set a : ℝ := xReal ⬝ᵥ J (Fin g) ℝ *ᵥ η with ha
  set K : ℂ := 2 * Real.pi * I * (-(a : ℂ) / 2) with hK
  obtain ⟨-, hv'⟩ := hStepOne g
  obtain ⟨hA, -, hD, -⟩ := hv' v hWitness xComplex
  have hd : DifferentiableAt ℂ (complexEquality τ) xComplex :=
    (hA.comp (analyticAt_const.prod analyticAt_id) : AnalyticAt ℂ (fun y => complexEquality τ y) xComplex).differentiableAt
  have hLineDeriv : HasDerivAt (fun t : ℝ => xComplex + t • etaComplex) etaComplex 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const etaComplex).const_add xComplex
  have hCompDeriv : HasDerivAt (fun t : ℝ => complexEquality τ (xComplex + t • etaComplex)) (fderiv ℂ (complexEquality τ) xComplex etaComplex) 0 :=
    (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hLineDeriv (by simp)
  have hph : HasDerivAt (fun t : ℝ => exp ((t : ℂ) * K)) K 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const K).cexp
  have H := hph.mul hCompDeriv
  have hFunEq : (fun t : ℝ => eval2 M τ (0 + t • η) c) =
      fun t : ℝ => exp ((t : ℂ) * K) * complexEquality τ (xComplex + t • etaComplex) := by
    funext t
    simp only [eval2, lowerTail, eq_coe]
    congr 1
    · unfold ex; congr 1
      rw [zero_add, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hxr, ← ha, hK]
      push_cast; ring
    · congr 1; funext i
      simp [hxc, hChartAux]
  rw [hFunEq]
  convert H using 1
  rw [hD]
  have hB : etaComplex ⬝ᵥ J (Fin g) ℂ *ᵥ xComplex = -(a : ℂ) := by
    rw [ha, symplecticJ_mulVec, symplecticJ_mulVec]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hChartAux, hxc, hxr]
    push_cast
    rw [← sub_eq_zero]
    simp only [mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro j _; ring
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hB]
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, zero_smul, add_zero, smul_eq_mul, hK]
  ring

lemma change_support_weight_bound (τ : CoordinateFamily g) (hτ : τ.IsSymm) (η₁ η₂ : Fin g → ℝ) (w : Fin g → ℂ) :
    (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) ⬝ᵥ J (Fin g) ℂ *ᵥ (fromRows τ (1 : CoordinateFamily g) *ᵥ w) =
      -(w ⬝ᵥ fun j => ((η₁ j : ℝ) : ℂ) - (τ *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) := by
  have e : (fun i => ((Sum.elim η₁ η₂ i : ℝ) : ℂ)) =
      Sum.elim (fun j => ((η₁ j : ℝ) : ℂ)) (fun j => ((η₂ j : ℝ) : ℂ)) := by
    funext i; cases i <;> rfl
  have hf : fromRows τ (1 : CoordinateFamily g) *ᵥ w = Sum.elim (τ *ᵥ w) w := by
    funext i; cases i <;> simp [mulVec, dotProduct, Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [e, hf, symplecticJ_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hd : ∀ p q r s : Fin g → ℂ, Sum.elim p q ⬝ᵥ Sum.elim r s = p ⬝ᵥ r + q ⬝ᵥ s := by
    intro p q r s; simp [dotProduct, Fintype.sum_sum_type]
  rw [hd, dotProduct_mulVec, ← mulVec_transpose, hτ.eq]
  simp only [dotProduct]
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro j _; ring

lemma hDimLoss (hScaledBasis : RelativeScaledBasisBound) (hStepOne : ThetaAnalyticProperties) {M : ℕ} (hM : 0 < M) (hTwoDvd2 : 2 ∣ M) (v : Point3 g) (hWitness : v ∈ heightSubmodule g) :
    ∃ y : Fin g → LayeredIndex g M, (of fun j a => thetaGradient (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 := by
  rcases span_top_or_orthogonal_vector (fun c : LayeredIndex g M => thetaGradient (sym v) (fun i => ((c i : ℕ) : ℂ) / M)) with h | ⟨ξ, hξ, hw⟩
  · exact exists_nonzero_det_of_span_top _ h
  · exfalso
    have hτ : sym v ∈ siegelProof g := hWitness
    obtain ⟨η₁, η₂, hη⟩ := exists_real_decomposition (sym v) hτ ξ
    have hXiEq : (fun j => ((η₁ j : ℝ) : ℂ) - (sym v *ᵥ fun k => ((η₂ k : ℝ) : ℂ)) j) = ξ := funext hη
    have hF := (hScaledBasis g M hM hTwoDvd2 (sym v) hτ).2.2.1 0 (Sum.elim η₁ η₂) 0 (fun c => by
      have := hasDerivAt_theta_shift2 hStepOne M v hWitness c (Sum.elim η₁ η₂)
      rw [change_support_weight_bound (sym v) hτ.1, hXiEq, hw c] at this
      simpa using this)
    apply hξ
    funext j
    rw [← hη j]
    have h1 : η₁ = 0 := funext fun k => by simpa using congrFun hF (.inl k)
    have h2 : η₂ = 0 := funext fun k => by simpa using congrFun hF (.inr k)
    subst h1 h2
    simp [mulVec, dotProduct]

end ThetaGradientNondegeneracy

theorem theta_gradient_statement_holds : ThetaGradientImplication := by
  intro hScaledBasis hStepOne hStepTwo hStepThree g M hM hTwoDvd2
  refine ⟨fun v hWitness => ThetaGradientNondegeneracy.hDimLoss hScaledBasis hStepOne hM hTwoDvd2 v hWitness, ?_⟩
  intro γ ε hε hγ v hWitness c₀ c
  have hThetaEq : ∀ τ : CoordinateFamily g, thetaConstantAtLevel M τ c₀ = complexEquality τ (fun i => ((c₀ i : ℕ) : ℂ) / M) := by
    intro τ; unfold thetaConstantAtLevel; rw [(hStepOne g).1]; congr 1; funext i; push_cast; rfl
  rcases hε with rfl | rfl
  · have hγ' : CongruentMod (2 * M ^ 2) γ.1 1 := by simpa using hγ
    obtain ⟨κ, -, h⟩ := theta_transform_proportional hStepOne hStepTwo hStepThree hM hTwoDvd2 γ hγ' v hWitness
    rw [hThetaEq, hThetaEq, (h c₀).1, (h c).2, smul_smul]
    congr 1; push_cast; ring
  · have hγ' : CongruentMod (2 * M ^ 2) (ThetaGradientNondegeneracy.negElement γ).1 1 := by
      intro i j
      have h0 := hγ i j
      have e : ((ThetaGradientNondegeneracy.negElement γ).1 - 1) i j = -((γ.1 - (-1 : ℤ) • 1) i j) := by
        simp [ThetaGradientNondegeneracy.negElement, Matrix.sub_apply]; ring
      rw [e]; exact (dvd_neg).2 h0
    obtain ⟨κ, -, h⟩ := theta_transform_proportional hStepOne hStepTwo hStepThree hM hTwoDvd2 (ThetaGradientNondegeneracy.negElement γ) hγ' v hWitness
    have hact : act5 (ThetaGradientNondegeneracy.negElement γ) v = act5 γ v := by
      unfold act5; show upperTriangularCoords (act2 (-γ.1) (sym v)) = upperTriangularCoords (act2 γ.1 (sym v)); rw [ThetaGradientNondegeneracy.arithmeticAction_neg2]
    have hden : den (ThetaGradientNondegeneracy.negElement γ).1 (sym v) = -den γ.1 (sym v) := ThetaGradientNondegeneracy.den_neg γ.1 (sym v)
    rw [hact, hden] at h
    have h2 := (h c).2
    rw [neg_mulVec] at h2
    have h3 : den γ.1 (sym v) *ᵥ thetaGradient (sym v) (fun i => ((c i : ℕ) : ℂ) / M) =
        -(κ • thetaGradient (sym (act5 γ v)) (fun i => ((c i : ℕ) : ℂ) / M)) := by rw [← h2, neg_neg]
    rw [hThetaEq, hThetaEq, (h c₀).1, h3, smul_neg, smul_smul, ← neg_smul]
    congr 1; push_cast; ring

end MixedShimura2.AnalyticUniformization
