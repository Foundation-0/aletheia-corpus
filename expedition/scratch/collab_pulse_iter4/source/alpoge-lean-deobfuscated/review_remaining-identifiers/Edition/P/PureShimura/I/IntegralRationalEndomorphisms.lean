/- Reading edition
Defines rational endomorphisms with nonzero determinant and integral multiples, proves
closure under products and for integral automorphisms, and shows adjoint polynomials
preserve real span conditions.
-/

import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements
import P.PureShimura.H.HolomorphicMatrixFamilyBounds
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.C.CuspShiftMovedPoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Metric Polynomial PureShimura2.L
open PureShimura2.Transfer4 (queryKey Lower2)
open PureShimura2.SubdataAndModularForms (hMem8)
variable {D : Datum2} {V : RationalSubspace D.n} {y : Vec2 D.n ℝ} {N N' : ℕ} {α α' : SquareMatrix D.n ℚ}

theorem intCast_mul3 {n : ℕ} (A B : SquareMatrix n ℤ) : queryKey (A * B) = queryKey A * queryKey B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem complexMatrix_mul (α β : SquareMatrix D.n ℚ) : hMem8 (α * β) = hMem8 α * hMem8 β := Matrix.map_mul (f := Rat.castHom ℂ)
variable (D) in
structure IsIntegralHom2 (N : ℕ) (α : SquareMatrix D.n ℚ) : Prop where
  hom : D.Hom D α
  det : α.det ≠ 0
  int : 0 < N ∧ ∃ A, queryKey A = (N : ℚ) • α
theorem IsIntegralHom2.mul (h : IsIntegralHom2 D N α) (h' : IsIntegralHom2 D N' α') : IsIntegralHom2 D (N * N') (α * α') := by
  obtain ⟨a, A, e⟩ := h.int
  obtain ⟨a', A', e'⟩ := h'.int
  refine ⟨⟨harm.mul h.hom.1 h'.hom.1, fun y hy => ?_⟩, (det_mul _ _).trans_ne (mul_ne_zero h.det h'.det), mul_pos a a', A * A', ?_⟩
  · show realMatrix (α * α') *ᵥ y ∈ D.X
    rw [ratMatrixToReal_mul, ← mulVec_mulVec]
    exact h.hom.2 _ (h'.hom.2 y hy)
  · rw [intCast_mul3, e, e', smul_mul_smul_comm, Nat.cast_mul]
theorem IsIntegralHom2.castMap2 {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : IsIntegralHom2 D 1 (castMap2 γ) :=
  ⟨⟨cast_matrix_intertwines_ad h, fun y hy => (congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) y).symm ▸ PrimeFiltrationFamily.arithmetic_action_mem_domain h hy⟩, (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products (R := ℚ) γ).1).ne_zero,
    one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
theorem IsIntegralHom2.down2 (h : IsIntegralHom2 D N α) : Lower2 ((killingMatrix2 D.L ℤ).det.natAbs ^ 2 * N) α := by
  obtain ⟨a, A, e⟩ := h.int
  have hDetNeZero : ((killingMatrix2 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  have hCastSmul : ∀ (k : ℤ) (M : SquareMatrix D.n ℤ), queryKey (k • M) = (k : ℚ) • queryKey M := fun k M => Matrix.ext fun i j => Int.cast_mul _ _
  have u := mul_nonsing_inv α h.det.isUnit
  have hTransposeMul : αᵀ * queryKey (killingMatrix2 D.L ℤ) = queryKey (killingMatrix2 D.L ℤ) * α⁻¹ := by
    have : αᵀ * queryKey (killingMatrix2 D.L ℤ) * α = queryKey (killingMatrix2 D.L ℤ) := harm.killingMatrix2 h.hom.1 u
    rw [← mul_one (αᵀ * _), ← u, ← mul_assoc, this]
  have hAdjugateMul : queryKey (killingMatrix2 D.L ℤ).adjugate * queryKey (killingMatrix2 D.L ℤ) = ((killingMatrix2 D.L ℤ).det : ℚ) • 1 := by
    rw [← intCast_mul3, adjugate_mul, hCastSmul]; exact congrArg _ (Matrix.map_one _ Int.cast_zero Int.cast_one)
  have hTransposeEq : queryKey Aᵀ = (N : ℚ) • αᵀ := congrArg transpose e
  have c : (((killingMatrix2 D.L ℤ).det.natAbs ^ 2 * N : ℕ) : ℚ) = (killingMatrix2 D.L ℤ).det * ((killingMatrix2 D.L ℤ).det * N) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, sq, mul_assoc]
  refine ⟨mul_pos (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 hDetNeZero)) 2) a, h.det, (killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).det • A,
    (killingMatrix2 D.L ℤ).det • ((killingMatrix2 D.L ℤ).adjugate * (Aᵀ * killingMatrix2 D.L ℤ)), ?_, ?_⟩
  · rw [hCastSmul, hCastSmul, e, c, mul_smul, mul_smul]
  · rw [hCastSmul, intCast_mul3, intCast_mul3, hTransposeEq, smul_mul_assoc, hTransposeMul, mul_smul_comm, ← mul_assoc, hAdjugateMul, smul_mul_assoc, one_mul, c, mul_smul, mul_smul,
      smul_comm (N : ℚ)]

theorem restrictedStabilizer (o : D.TorsionMatrixCompatibility V y) {a : Vec2 D.n ℚ} (ha : a ∈ V) (h : α ∈ Algebra.adjoin ℚ {ad D.L ℚ a})
    (f : ∀ b, ad D.L ℚ a *ᵥ b = 0 → α *ᵥ b = b) {x : Vec2 D.n ℝ} (hx : x - y ∈ project2 V) : realMatrix α *ᵥ x - y ∈ project2 V := by
  rcases eq_or_ne a 0 with rfl | a0
  · rw [show α = 1 from ext_iff_mulVec.2 fun b => (f b (by rw [ad_zero, zero_mulVec])).trans (one_mulVec b).symm, realMatrix_one, one_mulVec]
    exact hx
  have st : ∀ v ∈ project2 V, realMatrix (ad D.L ℚ a) *ᵥ v ∈ project2 V := fun v hWitness => by rw [← ad_rat_cast_real]; exact realSpan_isSub o.2.1 _ (cast_mem_realSpan ha) v hWitness
  have s0 : realMatrix (ad D.L ℚ a) *ᵥ x ∈ project2 V := by
    rw [← sub_add_cancel x y, mulVec_add]
    refine add_mem (st _ hx) ?_
    rw [← ad_rat_cast_real, ad_mul_vec_antisymm]
    exact neg_mem (o.2.2 a ha)
  have k : ∃ c : ℚ, α *ᵥ a = c • a ∧ realMatrix α *ᵥ x - (c : ℝ) • x ∈ project2 V ∧ ∀ v ∈ project2 V, realMatrix α *ᵥ v ∈ project2 V := by
    clear f
    induction h using Algebra.adjoin_induction with
    | mem β m =>
      obtain rfl := Set.mem_singleton_iff.1 m
      exact ⟨0, (ad_mulVec_self a).trans (zero_smul _ _).symm, by rwa [Rat.cast_zero, zero_smul, sub_zero], st⟩
    | algebraMap r =>
      have e : ∀ v : Vec2 D.n ℝ, realMatrix (algebraMap ℚ (SquareMatrix D.n ℚ) r) *ᵥ v = (r : ℝ) • v := fun v => by
        rw [algebraMap_eq_diagonal, realMatrix, diagonal_map Rat.cast_zero]
        exact funext fun i => mulVec_diagonal _ _ _
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by rw [e, sub_self]; exact zero_mem _,
        fun v hWitness => by rw [e]; exact Submodule.smul_mem _ _ hWitness⟩
    | add β β' _ _ i i' =>
      obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      have e : realMatrix (β + β') = realMatrix β + realMatrix β' := Matrix.ext fun _ _ => Rat.cast_add _ _
      refine ⟨c + d, by rw [add_mulVec, c1, d1, add_smul], ?_, fun v hWitness => by rw [e, add_mulVec]; exact add_mem (finiteness_branch_of_auxiliary_results v hWitness) (d3 v hWitness)⟩
      rw [e, add_mulVec, Rat.cast_add, add_smul, add_sub_add_comm]
      exact add_mem c2 d2
    | mul β β' _ _ i i' =>
      obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := i
      obtain ⟨d, d1, d2, d3⟩ := i'
      refine ⟨d * c, by rw [← mulVec_mulVec, d1, mulVec_smul, c1, mul_smul], ?_,
        fun v hWitness => by rw [ratMatrixToReal_mul, ← mulVec_mulVec]; exact finiteness_branch_of_auxiliary_results _ (d3 v hWitness)⟩
      have := add_mem (finiteness_branch_of_auxiliary_results _ d2) (Submodule.smul_mem _ (d : ℝ) c2)
      rwa [mulVec_sub, mulVec_smul, smul_sub, sub_add_sub_cancel, mulVec_mulVec, ← ratMatrixToReal_mul, smul_smul, ← Rat.cast_mul] at this
  obtain ⟨c, c1, c2, -⟩ := k
  obtain rfl : 1 = c := smul_left_injective ℚ a0 ((one_smul _ _).trans ((f a (ad_mulVec_self a)).symm.trans c1))
  rw [Rat.cast_one, one_smul] at c2
  rw [← sub_add_sub_cancel _ x]
  exact add_mem c2 hx

end PureShimura2.GeometricPointStabilizers.bigN
