/- Reading edition
Proves algebraic identities for a complex structure J, extends representations to spans
over fields, and shows the extended maps are anti-invariant, bracket preserving and
compatible with the commutator with J.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.KillingFormTransport
open Matrix Complex BinaryPolynomial2 PureShimura2.L
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex hcLe2 extendModuli siegelProof)
open Lie (monoElt)

section
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {J X Y E : A}
theorem eisenstein_transform_identity (j : J * J = -1) (h : J * X - X * J = (2 : K) • Y) : J * (X + (J * Y - Y * J)) = X * J := by
  refine smul_right_injective A (two_ne_zero (α := K)) ?_
  simp only [two_smul] at h ⊢
  linear_combination (norm := noncomm_ring) -(J * J * h) + J * h * J + j * (J * X) - 2 * (j * (X * J)) + (J * X) * j
theorem sq_eq_zero_of_commutator (j : J * J = -1) {s : K} (s0 : s ≠ 0) (h : J * E - E * J = s • E) : E ^ 2 = 0 := by
  have a : J * E + E * J = 0 := by
    refine (smul_eq_zero_iff_right s0).1 ?_
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← h]
    linear_combination (norm := noncomm_ring) j * E - E * j
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : s • E ^ 2 = E * (J * E - E * J) := by rw [h, pow_two, mul_smul_comm]
  have c : s • E ^ 2 = (J * E - E * J) * E := by rw [h, pow_two, smul_mul_assoc]
  rw [mul_smul, two_smul]
  linear_combination (norm := noncomm_ring) b + c + a * E - E * a
end

variable {D : Datum2} {g g' : ℕ} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : CoordinateFamily g} {i : MatrixFamily g ℚ}
section
variable {K : Type} [Field K] [CharZero K]
theorem cast_mem_span {x : Vec2 D.n ℚ} (h : x ∈ U) : (fun j => (x j : K)) ∈ scalarExtensionSpan U K := Submodule.subset_span ⟨x, h, rfl⟩
theorem rep_ext_mem_of_generators {W : Submodule K (MatrixFamily g K)} (h : ∀ x ∈ U, auxWidth K (ρ x) ∈ W) : ∀ x ∈ scalarExtensionSpan U K, guardedPhi ρ K x ∈ W :=
  (Submodule.span_le (p := W.comap (guardedPhi ρ K))).2 (by
    rintro _ ⟨x, a, rfl⟩
    show guardedPhi ρ K _ ∈ W
    rw [linearExtension_ratCast]; exact h x a)
theorem rep_ext_mem_adjoin : ∀ x ∈ scalarExtensionSpan U K, guardedPhi ρ K x ∈ Algebra.adjoin K (auxWidth K '' insert i (ρ '' U)) :=
  rep_ext_mem_of_generators (W := (Algebra.adjoin K (auxWidth K '' insert i (ρ '' U))).toSubmodule) fun x m =>
    Algebra.subset_adjoin ⟨_, .inr ⟨x, m, rfl⟩, rfl⟩
theorem adjoin_cast_le_scalarExtension : Algebra.adjoin K (auxWidth K '' insert i (ρ '' U)) ≤ scalarExtension K (adjoinGenerators U ρ i) :=
  Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)
theorem degree_block_eq_span : degreeBlock U = scalarExtensionSpan U ℂ := by simp only [degreeBlock, complexify_ratCast2]
theorem ad_cast_mul_vec (x x' : Vec2 D.n ℚ) :
    ad D.L K (fun j => (x j : K)) *ᵥ (fun j => (x' j : K)) = fun j => ((ad D.L ℚ x *ᵥ x') j : K) := by
  ext; simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem rep_ext_anti_invariant (h : Real D U ρ y τ) : ∀ x ∈ scalarExtensionSpan U K, degree4 (guardedPhi ρ K x) = -guardedPhi ρ K x := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    rw [linearExtension_ratCast]
    exact (cast_adjoint K _).symm.trans ((congrArg _ (isInfSymplectic_iff_adjoint_eq_neg.1 (h.2.2.2.1 x a).1)).trans (map_neg _ _))
  | zero => simp [degree4]
  | add _ _ _ _ p q => rw [map_add, neg_add, ← p, ← q]; simp only [degree4, transpose_add, mul_add, add_mul]
  | smul c _ _ p => rw [map_smul, ← smul_neg, ← p]; simp only [degree4, transpose_smul, mul_smul_comm, smul_mul_assoc]
theorem rep_ext_bracket (h : Real D U ρ y τ) : ∀ x ∈ scalarExtensionSpan U K, ∀ z ∈ scalarExtensionSpan U K,
    guardedPhi ρ K (ad D.L K x *ᵥ z) = guardedPhi ρ K x * guardedPhi ρ K z - guardedPhi ρ K z * guardedPhi ρ K x := fun x a z b => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    induction b using Submodule.span_induction with
    | mem z b =>
      obtain ⟨z, b, rfl⟩ := b
      rw [ad_cast_mul_vec, linearExtension_ratCast, linearExtension_ratCast, linearExtension_ratCast, (h.2.2.2.1 x a).2 z b]
      exact (map_sub (auxWidth K) _ _).trans (by rw [map_mul, map_mul]; rfl)
    | zero => simp
    | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, p, q]; noncomm_ring
    | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
  | zero => simp [ad_zero]
  | add _ _ _ _ p q => rw [ad_add, add_mulVec, map_add, map_add, p, q]; noncomm_ring
  | smul c _ _ p => rw [ad_smul, smul_mulVec, map_smul, map_smul, p, smul_sub, mul_smul_comm, smul_mul_assoc]
end

theorem genericFiberMap (h : Real D U ρ y τ) :
    ∀ x ∈ project2 U, hcLe2 τ * guardedPhi ρ ℝ x - guardedPhi ρ ℝ x * hcLe2 τ = (2 : ℝ) • guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  obtain ⟨r, a, b⟩ := h.2.2.2.2
  have : r = guardedPhi ρ ℝ := LinearMap.ext fun x =>
    (realSpan_le_iff (U := ⊤) (W := LinearMap.eqLocus r (guardedPhi ρ ℝ))).2 (fun x _ => (a x).trans (linearExtension_real_ratCast ρ x).symm) mem_realSpan_top
  exact this ▸ b

theorem real_rep_invariance_of_inputs (l1 : Siegel2.coefficientNorm2) : hodgeCompatibilityStatement := fun D g U ρ y τ h x a => ⟨by
  rw [involution_mulVec_eq, map_add, map_smul, ← genericFiberMap h _ (ad_mulVec_mem_of_generators h.1.1.2.2 x a), extendModuli, neg_mul, neg_neg, mul_assoc,
    eisenstein_transform_identity ((l1 g).1 _ h.2.1).1 (genericFiberMap h x a), mul_neg, ← mul_assoc, transpose_mul_J_eq, rep_ext_anti_invariant h x a]
  noncomm_ring, genericFiberMap h x a⟩

theorem complex_commutator_rep_ext (h : Real D U ρ y τ) :
    ∀ x ∈ degreeBlock U, complexifyMatrixHom (hcLe2 τ) * guardedPhi ρ ℂ x - guardedPhi ρ ℂ x * complexifyMatrixHom (hcLe2 τ) = (2 : ℂ) • guardedPhi ρ ℂ (D.complexAdjoint y *ᵥ x) := fun x a => by
  induction a using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, a, rfl⟩ := a
    have e := congrArg complexifyMatrixHom (genericFiberMap h _ (cast_mem_realSpan a))
    rw [map_sub, map_mul, map_mul, two_smul, map_add] at e
    rw [show D.complexAdjoint y *ᵥ permutationTags (countable_algebraicClosure_rat x) = _ from (complexify_ad _ _).symm, linearExtension_complexify, linearExtension_complexify, two_smul]
    exact e
  | zero => simp
  | add _ _ _ _ p q => rw [mulVec_add, map_add, map_add, smul_add, ← p, ← q]; noncomm_ring
  | smul c _ _ p => rw [mulVec_smul, map_smul, map_smul, smul_comm, ← p, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem norm_charpoly_root_le (h : y ∈ D.X) {x : Vec2 D.n ℂ} (e : D.bracket2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x) : ∃ s : ℂ, s ≠ 0 ∧ D.complexAdjoint y *ᵥ x = s • x := by
  have h3 : D.complexAdjoint y * D.complexAdjoint y ^ 2 = -D.complexAdjoint y := by
    have := congrArg complexifyMatrixHom (mem_periodPoints2 h).1
    rw [map_pow, map_neg] at this
    rw [← pow_succ', Datum2.complexAdjoint, ad_complexify]; exact this
  rcases e with e | e
  · refine ⟨I, I_ne_zero, ?_⟩
    have : D.complexAdjoint y * D.bracket2 y = I • D.bracket2 y := by
      simp only [Datum2.bracket2, mul_neg, mul_smul_comm, mul_add, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · refine ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩
    have : D.complexAdjoint y * D.pm y = -I • D.pm y := by
      simp only [Datum2.pm, mul_smul_comm, mul_sub, h3, ← pow_two]
      match_scalars
      · ring
      · linear_combination (2 : ℂ)⁻¹ * I_mul_I
    rw [← e, mulVec_mulVec, this, smul_mulVec]
theorem rep_ext_ring_equiv (t : ℂ ≃+* ℂ) (x : Vec2 D.n ℂ) : guardedPhi ρ ℂ (t ∘ x) = t.mapMatrix (guardedPhi ρ ℂ x) := by
  ext a b; simp [guardedPhi, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem height_bound_of_coordinate_selection (l1 : Siegel2.coefficientNorm2) (h : Real D U ρ y τ) {m : ℕ} (Φ : MatrixFamily g ℂ →ₐ[ℂ] SquareMatrix m ℂ) : SpecialSet2 y U (Φ.toLinearMap ∘ₗ guardedPhi ρ ℂ) :=
  fun x a => ⟨fun z b => by
    have := congrArg Φ (rep_ext_bracket h x (degree_block_eq_span.le a) z (degree_block_eq_span.le b))
    rwa [map_sub, map_mul, map_mul] at this, fun e t => by
    obtain ⟨s, s0, e⟩ := norm_charpoly_root_le h.1.1.1 e
    have c := complex_commutator_rep_ext h x a
    rw [e, map_smul, smul_smul] at c
    have j : complexifyMatrixHom (hcLe2 τ) * complexifyMatrixHom (hcLe2 τ) = -1 := by rw [← map_mul, ((l1 g).1 _ h.2.1).1, map_neg, map_one]
    show Φ (guardedPhi ρ ℂ _) ^ 2 = 0
    rw [rep_ext_ring_equiv, ← map_pow, ← map_pow, sq_eq_zero_of_commutator j (mul_ne_zero two_ne_zero s0) c, map_zero, map_zero]⟩

theorem generators_anti_invariant (h : UniformResiduesBelowDepth y U ρ τ i) : ∀ m ∈ insert i (ρ '' U), degree4 m = -m := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [isInfSymplectic_iff_adjoint_eq_neg.1 h.im.2.1, isInfSymplectic_iff_adjoint_eq_neg.1 (h.re.2.2.2.1 x a).1]
theorem i_mem_centralizer (h : UniformResiduesBelowDepth y U ρ τ i) : i ∈ centralizerAlgebra U ρ i := by
  rintro _ (rfl | ⟨x, a, rfl⟩)
  exacts [rfl, (h.im.2.2 x a).symm]
end PureShimura2.HasPermutationExpansion.KillingFormTransport
