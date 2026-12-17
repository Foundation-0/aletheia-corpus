/- Reading edition
Develops rational matrix height estimates and congruence lifting criteria, then counts
representatives to bound the index of the subgroup compatible with an embedding.
-/

import P.Shimura.C.CongruenceLiftsAndTranslationFibers
import P.SpecialPoints.R.RationalMatrixHeightBounds
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2.N
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S AddSubgroup Kronecker
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat SubFamily)
open MixedShimura2 (toSubmodule2 scaledBoxBudget matrixBlock e3 IsPowerProductForm ReducedFourVertexData tau2 local_rules FixesLowVectors IsLowFixingSymplectic)
open GrowthBounds (ScaleAtLeast65536 E Le)
open PureShimuraBounds2 (HeightAtMost2)
open PureShimuraBounds2.B (tracedHeight matrixTracedHeight)

class complementDigitSum (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def SizeAtMost2 {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, HeightAtMost2 (E ν Ω) (A x y)
def HasLinearLift (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [hSpecial7 : Fact (ScaleAtLeast65536 Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem HasLinearLift.mono (h : HasLinearLift ν Ω P) (l : ν ≤ ν' := by omega) : HasLinearLift ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index l Ω)).trans e)
theorem HasLinearLift.ex (h : HasLinearLift ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, GrowthBounds.le_E_succ_of_Le hSpecial7.1 (Le.factorial3 (.pairSub le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem factorial_levels_and (h : HasLinearLift ν Ω P) (h' : HasLinearLift ν Ω Q) : HasLinearLift ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem mono_of_pos (h : HasLinearLift ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : HasLinearLift ν Ω Q := fun M o e => i M o (h M o e)
theorem factorial_levels_forall {P : a → ℕ → Prop} (h : ∀ i, HasLinearLift ν Ω (P i)) : HasLinearLift ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem twice_last_radius_le_twice_total : 2 ≤ E ν Ω := le_trans (by norm_num) (hSpecial7.1.E ν)
namespace SizeAtMost2
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem smooth_hypersurfaces_result (h : SizeAtMost2 ν Ω A) : matrixTracedHeight 0 (E ν Ω) A := fun x y => .pairSub (h x y) le_rfl
theorem mono (h : SizeAtMost2 ν Ω A) (l : ν ≤ ν' := by omega) : SizeAtMost2 ν' Ω A := fun x y => PureShimuraBounds2.B.heightAtMost_mono (h x y) (GrowthBounds.E_mono_index l Ω)
theorem translateWitt (h : SizeAtMost2 ν Ω A) : SizeAtMost2 ν Ω Aᵀ := fun x y => h y x
theorem neg2 (h : SizeAtMost2 ν Ω A) : SizeAtMost2 ν Ω (-A) := fun x y => (h.smooth_hypersurfaces_result x y).neg2.outputMatrix (hSpecial7.1.E ν)
theorem topPath : SizeAtMost2 ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans twice_last_radius_le_twice_total⟩
theorem one2 [DecidableEq a] : SizeAtMost2 ν Ω (1 : Matrix a a ℚ) := fun x y => (matrixTracedHeight.one2 (j := 0) x y).outputMatrix (hSpecial7.1.E ν)
theorem add (h : SizeAtMost2 ν Ω A) (h' : SizeAtMost2 ν Ω A') : SizeAtMost2 (ν + 1) Ω (A + A') := fun x y => (h.smooth_hypersurfaces_result.add h'.smooth_hypersurfaces_result x y).heightAtMost_E_succ hSpecial7.1
theorem sub2 (h : SizeAtMost2 ν Ω A) (h' : SizeAtMost2 ν Ω A') : SizeAtMost2 (ν + 1) Ω (A - A') := fun x y => (h.smooth_hypersurfaces_result.sub2 h'.smooth_hypersurfaces_result x y).heightAtMost_E_succ hSpecial7.1
theorem smul (h : HeightAtMost2 (E ν Ω) q) (h' : SizeAtMost2 ν Ω A) : SizeAtMost2 (ν + 1) Ω (q • A) := fun x y => (matrixTracedHeight.smul (.pairSub h le_rfl) h'.smooth_hypersurfaces_result x y).heightAtMost_E_succ hSpecial7.1
theorem tensor2 {C : Matrix c d ℚ} (h : SizeAtMost2 ν Ω A) (h' : SizeAtMost2 ν Ω C) : SizeAtMost2 (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.smooth_hypersurfaces_result x.1 y.1).mul (h'.smooth_hypersurfaces_result x.2 y.2)).heightAtMost_E_succ hSpecial7.1
theorem matrixBlock {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : SizeAtMost2 ν Ω A) (h' : SizeAtMost2 ν Ω B) (k : SizeAtMost2 ν Ω C) (k' : SizeAtMost2 ν Ω Y) :
    SizeAtMost2 ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem sizeAtMost_fromRows {C : Matrix c b ℚ} (h : SizeAtMost2 ν Ω A) (k : SizeAtMost2 ν Ω C) : SizeAtMost2 ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem neg_symplectic_matrix {g : ℕ} : SizeAtMost2 ν Ω (-J (Fin g) ℚ) := neg2 (matrixBlock topPath one2.neg2 one2 topPath)
variable [Fintype b] [complementDigitSum Ω b]
theorem of_mul_vec_single [DecidableEq b] (h : ∀ k i, HeightAtMost2 (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : SizeAtMost2 ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : SizeAtMost2 ν Ω A) (h' : SizeAtMost2 ν Ω C) : SizeAtMost2 (ν + 1) Ω (A * C) := fun x y =>
  (matrixTracedHeight.mul (hSpecial7.1.E ν) (GrowthBounds.le_E_of_le ν complementDigitSum.le) h.smooth_hypersurfaces_result h'.smooth_hypersurfaces_result x y).heightAtMost_E_succ hSpecial7.1
theorem sum2 {f : b → Matrix a c ℚ} (h : ∀ i, SizeAtMost2 ν Ω (f i)) : SizeAtMost2 (ν + 1) Ω (∑ i, f i) := fun x y =>
  (matrixTracedHeight.sum2 (hSpecial7.1.E ν) (GrowthBounds.le_E_of_le ν complementDigitSum.le) (fun i => (h i).smooth_hypersurfaces_result) x y).heightAtMost_E_succ hSpecial7.1
theorem trace_height_bound {C : Matrix b b ℚ} (h : SizeAtMost2 ν Ω C) : HeightAtMost2 (E (ν + 1) Ω) C.trace :=
  (tracedHeight.sum2 (hSpecial7.1.E ν) (.pairSub (GrowthBounds.le_E_of_le ν complementDigitSum.le)) fun i => h.smooth_hypersurfaces_result i i).heightAtMost_E_succ hSpecial7.1
theorem inv2 [DecidableEq b] {C : Matrix b b ℚ} (h : SizeAtMost2 ν Ω C) : SizeAtMost2 (ν + 1) Ω C⁻¹ := fun x y =>
  (PureShimuraBounds2.B.HeightLinearAlgebra.inv_height_bound (hSpecial7.1.E ν) (GrowthBounds.le_E_of_le ν complementDigitSum.le) h.smooth_hypersurfaces_result x y).heightAtMost_E_succ hSpecial7.1
theorem exists_bounded_inner_inverse [Fintype a] [complementDigitSum Ω a] (h : SizeAtMost2 ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ SizeAtMost2 (ν + 1) Ω C :=
  PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height a b _ A (hSpecial7.1.E ν) (GrowthBounds.le_E_of_le ν complementDigitSum.le) (GrowthBounds.le_E_of_le ν complementDigitSum.le) h
end SizeAtMost2
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem linear_map_preserves_divisibility {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, SizeAtMost2 ν Ω X) → SizeAtMost2 ν Ω (f X)) : HasLinearLift (ν + 1) Ω fun M => ∀ X, Support2 M X → Support2 N (f X) := by
  classical
  refine mono_of_pos (factorial_levels_forall (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (tracedHeight.ite6 (j := 0) _ tracedHeight.one2).outputMatrix (hSpecial7.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (GrowthBounds.le_E_succ_of_Le hSpecial7.1 (.mul (.pairSub u) (.pairSub n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [complementDigitSum Ω a]
theorem commute_of_deep_congruence {K e : Matrix a a ℚ} (baseChangeSubmodule : SizeAtMost2 ν Ω K) (isFormula_set_eq : SizeAtMost2 ν Ω e) : HasLinearLift (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → Support2 M (g - 1) → Support2 1 g' →
    gᵀ * K * g = K → (hqMem3 ℝ K * θ').PosDef → hqMem3 ℝ e * θ = θ * hqMem3 ℝ e → hqMem3 ℝ e * θ' = θ' * hqMem3 ℝ e → hqMem3 ℝ g * θ = θ' * hqMem3 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (PureShimuraBounds2.B.abs_le_of_heightAtMost (SizeAtMost2.trace_height_bound (ν := ν + 4) (((baseChangeSubmodule.inv2.mul isFormula_set_eq.translateWitt.mono).mul baseChangeSubmodule.mono).mul isFormula_set_eq.mono)))
    push_cast; linarith, GrowthBounds.le_E_succ_of_Le hSpecial7.1 (.add (.add (.mul .discriminant_estimates_le_bound (.pairSub le_rfl)) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)⟩
  obtain ⟨N, hN, eventuallyDivisible, l⟩ := HasLinearLift.ex (linear_map_preserves_divisibility (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (baseChangeSubmodule.inv2.mono.mul (x _).translateWitt).mul baseChangeSubmodule.mono)
  refine mono_of_pos (linear_map_preserves_divisibility (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN eventuallyDivisible
    fun X x => ((x _).mul isFormula_set_eq.mono).sub2 (isFormula_set_eq.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : Support2 N (g * e * g' - e) := by
    convert (h _ m).realSquareMatrix m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : hqMem3 ℝ g * hqMem3 ℝ g' = 1 := by rw [← ratCastMatrix_mul2, i, ratCastMatrix_one]
  have x : hqMem3 ℝ (g * e * g') * θ' = θ' * hqMem3 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [ratCastMatrix_mul2, ratCastMatrix_mul2, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (hqMem3 ℝ g'), ← mul_assoc (hqMem3 ℝ g'), this, one_mul]
  have hInvPreserved : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, inv_mul_of_pos_def_mul p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← hInvPreserved]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := norm2 (x := y + e) p (by rw [show hqMem3 ℝ (y + e) = hqMem3 ℝ y + hqMem3 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases norm2 (x := y - e) p (by rw [show hqMem3 ℝ (y - e) = hqMem3 ℝ y - hqMem3 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).realSquareMatrix d.one2 i i
  have hTraceNonneg : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have hTraceDiffLe : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at hTraceNonneg ⊢
    linarith
  rw [← hj] at z hTraceDiffLe
  simp only [zsmul_eq_mul, Nat.cast_succ] at z hTraceDiffLe
  have hKSuccPos : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right hKSuccPos).1 z)
  nlinarith
theorem preserve_range_of_deep_congruence [complementDigitSum Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (baseChangeSubmodule : SizeAtMost2 ν Ω K) (hASize2 : SizeAtMost2 ν Ω A) :
    HasLinearLift (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → Support2 M (g - 1) → Support2 1 g' → gᵀ * K * g = K → (hqMem3 ℝ K * θ).PosDef → (hqMem3 ℝ K * θ').PosDef → θ * hqMem3 ℝ A = hqMem3 ℝ A * t →
      θ' * hqMem3 ℝ A = hqMem3 ℝ A * t' → hqMem3 ℝ g * θ = θ' * hqMem3 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, hSymm13, hCBound, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ SizeAtMost2 (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((hASize2.translateWitt.mul baseChangeSubmodule).mul hASize2.mono).exists_bounded_inner_inverse
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (PureShimuraBounds2.B.HeightLinearAlgebra.height_at_most_inv ⟨twice_last_radius_le_twice_total, one_le_two.trans twice_last_radius_le_twice_total⟩) (z.add z.translateWitt), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (hqMem3 ℝ K * θ).PosDef → θ * hqMem3 ℝ A = hqMem3 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      hqMem3 ℝ (A * C * Aᵀ * K) * θ = θ * hqMem3 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : hqMem3 ℝ K⁻¹ * hqMem3 ℝ K = 1 := by rw [← ratCastMatrix_mul2, inv_mul_of_pos_def_mul p, ratCastMatrix_one]
    have hC := congrArg (hqMem3 ℝ) hC
    have hK := congrArg (hqMem3 ℝ) hK
    have hSymm13 := congrArg (hqMem3 ℝ) hSymm13
    suffices hqMem3 ℝ (A * C * Aᵀ * K * A) = hqMem3 ℝ A ∧ _ from ⟨cast_injective5 this.1, this.2⟩
    simp only [ratCastMatrix_mul2, cast_transpose] at *
    generalize hqMem3 ℝ K = K, hqMem3 ℝ A = A, hqMem3 ℝ C = C, hqMem3 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_ext_of_mul_vec fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, hSymm13, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have e3 := congrArg transpose (congrArg (K * ·) e2)
    have s := posDef_transpose_eq p
    simp only [transpose_mul, hK, hSymm13, transpose_transpose, Matrix.mul_assoc] at e3 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at e3
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) e3
  refine mono_of_pos (commute_of_deep_congruence baseChangeSubmodule.mono (((hASize2.mono.mul hCBound).mul hASize2.translateWitt.mono).mul baseChangeSubmodule.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
structure Condition (Ω : ℕ) : Prop where
  ρ : ∀ i ν, SizeAtMost2 ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, SizeAtMost2 ν Ω e.α
  w : ∀ ν, SizeAtMost2 ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, SizeAtMost2 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : SizeAtMost2 2 Ω (killingMatrix2 B.D.L ℚ)
theorem rho_eq_sum_basis (v : Vec2 n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem rho_block_height_bounds {x} (h : SizeAtMost2 ν Ω (e.ρ x)) : SizeAtMost2 ν Ω (symplecticBlock e x) ∧ SizeAtMost2 ν Ω (translationBlock e x) ∧ SizeAtMost2 ν Ω (hOrderAux e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (e3 g r (.inl i)) (e3 g r (.inr (.inr j))), fun i j => h (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j)))⟩
variable [complementDigitSum Ω (Fin n)] [complementDigitSum Ω (Fin B.D.n)] [complementDigitSum Ω (Fin r)] [complementDigitSum Ω (SymplecticIndex g)] [complementDigitSum Ω (SymplecticIndex (g + r))] [complementDigitSum Ω (Fin r × Fin n)]
  [complementDigitSum Ω (SymplecticIndex g × SymplecticIndex g ⊕ Fin B.D.n)] [complementDigitSum Ω (SymplecticIndex (g + r) × SymplecticIndex (g + r) ⊕ Fin B.D.n)] (ζ : Condition e Ω)
include ζ
theorem Condition.rw {X : SquareMatrix n ℚ} (h : SizeAtMost2 ν Ω X) : SizeAtMost2 (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [rho_eq_sum_basis]; exact .sum2 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem Condition.valClosure (j ν) : SizeAtMost2 ν Ω (valClosure e j) := .of_mul_vec_single fun k i => by rw [mul_vec_eq_translation_block_column]; exact (rho_block_height_bounds (ζ.ρ k ν)).2.1 i j
theorem Condition.leading_block_matrix_bound : SizeAtMost2 2 Ω (FirstAuxIndex e) := .of_mul_vec_single fun k i => by
  rw [vectorized_block_mulVec, ← neg_neg (J _ ℚ)]; exact (rho_block_height_bounds (ζ.ρ k 1)).1.mul SizeAtMost2.neg_symplectic_matrix.neg2 i.2 i.1
theorem Condition.weight_polynomial_matrix_bound : SizeAtMost2 4 Ω (hMulBound6 D ℚ) := by
  have w : SizeAtMost2 2 Ω (W D ℚ) := .sum2 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [hMulBound6, ← one_add_one_eq_two]
  exact w.mono.mul ((SizeAtMost2.one2.add .one2).sub2 w)
theorem integral_of_congruent_intertwiners : HasLinearLift 6 Ω fun M => ∀ β β' δ γ, IsTranslationBound e β δ γ → β * β' = 1 → Support2 M (β - 1) → Support2 2⁻¹ β' → Support2 M (δ - 1) → Support2 1 γ := by
  obtain ⟨l, hl, sl⟩ := (SizeAtMost2.sizeAtMost_fromRows (A := of fun (p : SymplecticIndex (g + r) × SymplecticIndex (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).exists_bounded_inner_inverse
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, rho_eq_sum_basis e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have one_le_I_two : l * A = 1 := matrix_ext_of_mul_vec fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, eventuallyDivisible, h1⟩ := (linear_map_preserves_divisibility (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans twice_last_radius_le_twice_total) fun X x => sl.mul (x _)).ex
  refine mono_of_pos (factorial_levels_and (linear_map_preserves_divisibility (f := fun X : SquareMatrix B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (GrowthBounds.up eventuallyDivisible)
    fun X x => (x _).mul (ζ.α _)) (factorial_levels_forall fun k => linear_map_preserves_divisibility
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (GrowthBounds.le_E_succ_of_Le hSpecial7.1 (.mul (.pairSub eventuallyDivisible) .discriminant_estimates_le_bound)) fun X x => ((x _).mul (ζ.ρ k _)).sub2 ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices Support2 (1 : ℕ) (γ - 1) by simpa using this.one2.add one_supported_on_one
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, one_le_I_two, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : OptimalSubvarietyInputs) (h₀ : μ₀ ∈ periodPoints2 D)
include a
theorem exists_bounded_column_splitting : ∃ F, IsColumnSplitting e F ∧ ∀ j, SizeAtMost2 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := exists_column_splitting e a
  obtain ⟨C, h, s⟩ := SizeAtMost2.exists_bounded_inner_inverse (A := of fun i (p : Fin r × Fin n) => valClosure e p.1 i p.2) fun i p => ζ.valClosure p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (SymplecticIndex g) ℚ, (of fun i (p : Fin r × Fin n) => valClosure e p.1 i p.2) * X = ∑ j, valClosure e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.weight_polynomial_matrix_bound.mul fun k i => s _ _
include h₀
theorem congruence_preserves_block_ranges : HasLinearLift 19 Ω fun M => ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ (γ : SubFamily g) δ, PureShimura2.IsAut2 B.D.L B.D.y₀ δ → Siegel2.CongruentMod M γ.1 1 → sameValueAt M δ.1 1 →
    hqMem3 ℝ (intToRat γ.1) * hcLe2 (tau2 (e.σ μ).1) = hcLe2 (tau2 (e.σ μ').1) * hqMem3 ℝ (intToRat γ.1) → (e.σ μ').2 = act2 δ (e.σ μ).2 → ∀ x,
      (∃ y, symplecticBlock e y = intToRat γ.1 * symplecticBlock e x * (intToRat γ.1)⁻¹ ∧ e.α *ᵥ y = castMap2 δ *ᵥ e.α *ᵥ x) ∧ intToRat γ.1 * translationBlock e x ∈ LinearMap.range (translationBlock e) := by
  obtain ⟨F, hF, sF⟩ := exists_bounded_column_splitting ζ a
  refine mono_of_pos (factorial_levels_and (preserve_range_of_deep_congruence (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-killingMatrix2 B.D.L ℚ)) ?_
    (.matrixBlock (SizeAtMost2.neg_symplectic_matrix.tensor2 .neg_symplectic_matrix) .topPath .topPath ζ.k.neg2) (ζ.leading_block_matrix_bound.sizeAtMost_fromRows (ζ.α 2)))
    (factorial_levels_forall fun i => factorial_levels_forall fun j => commute_of_deep_congruence (ν := 10) .neg_symplectic_matrix ((ζ.valClosure i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, killing_matrix_transpose, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.hLTwo g).2.1 γ).1
  have s' : (intToRat γ.1)ᵀ * -J (Fin g) ℚ * intToRat γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : Support2 M (intToRat γ.1 - 1) := supportedOn_sub_one_of_dvd p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (intToRat γ.1 ⊗ₖ intToRat γ.1) 0 0 (castMap2 δ)) (fromBlocks (intToRat γ⁻¹.1 ⊗ₖ intToRat γ⁻¹.1) 0 0 (castMap2 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (rational_symplectic_mul_inv γ).1, (rational_matrix_mul_inv δ).1, -SymplecticGroup.coe_inv]) (kronecker_block_sub_one_supported p (int_cast_supported_on_one _) (supportedOn_sub_one_of_dvd q))
      (.matrixBlock (((int_cast_supported_on_one _).tensor2 (int_cast_supported_on_one _)).mono 1 (by simp)) supportedOn_zero supportedOn_zero (int_cast_supported_on_one _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (hLe4 d).killingMatrix2 (rational_matrix_mul_inv δ).1])
      (block_posDef_and_intertwining e a h₀ m rfl).1 (block_posDef_and_intertwining e a h₀ m' rfl).1 (block_posDef_and_intertwining e a h₀ m rfl).2 (block_posDef_and_intertwining e a h₀ m' rfl).2 (by
        simp only [cast_kronecker_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, act2, ← cast_rational_matrix_eq_int_cast, (hRatioBound5.1 (hLe4 d)).twistMatrix (g' := hqMem3 ℝ (castMap2 δ⁻¹)) (by rw [← ratCastMatrix_mul2, (rational_matrix_mul_inv δ).1, ratCastMatrix_one]), mul_assoc, ← ratCastMatrix_mul2,
          (rational_matrix_mul_inv δ).2, ratCastMatrix_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, vectorized_block_mulVec, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + symplecticBlock e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.exists_intertwiner_iff_commutes a).2 fun i j => h' i j _ _ _ _ (rational_symplectic_mul_inv γ).1 p (int_cast_supported_on_one _) s' (neg_symplectic_mul_period_posDef e a m') (hF.column_section_commutes_period a h₀ m i j) (hF.column_section_commutes_period a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((mul_translation_block_eq_iff e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem exists_integral_intertwiner : HasLinearLift 19 Ω fun M => ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ (β : SubFamily (g + r)) δ, FixesLowVectors β → PureShimura2.IsAut2 B.D.L B.D.y₀ δ →
    Siegel2.CongruentMod M (MixedShimura2.castBlock β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j))) → sameValueAt M δ.1 1 →
      e.σ μ' = (Siegel2.act2 β.1 (e.σ μ).1, act2 δ (e.σ μ).2) → ∃ γ, Support2 1 γ ∧ IsTranslationBound e (intToRat β.1) (castMap2 δ) γ := by
  refine mono_of_pos (factorial_levels_and (factorial_levels_and (congruence_preserves_block_ranges ζ a h₀) (integral_of_congruent_intertwiners ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos twice_last_radius_le_twice_total).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 hCompat w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.hOptimalInput g r).2.2.1 β p
  have s := ((a.G.f.hLTwo g).2.1 γ).1
  have hb : Support2 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (submatrixLinearMap _ _) e2).trans (submatrix_vector_block ..)]
    exact supportedOn_of_dvd (Z := β.1.submatrix _ _) c2
  have hc := int_cast_supported_on_one c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = toSubmodule2 t A v S) (i : IsInfinitesimallySymplectic A) => blocks_eq_of_rho_eq e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (rational_symplectic_mul_inv β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (graph_equivariant_under_action a p (sigma_coordinates e m).1.1).2
      simp only [map_rat_matrix_mul, map_dual_mul_ratCast, show Siegel2.act2 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (sigma_coordinates e m).2.2, (sigma_coordinates e m').2.2, map_scalar_extension] at this
      rwa [← e2, ← u]) (powAct a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) hCompat (matrix_ext_of_map_dual_eq fun φ => by
    rw [map_rat_matrix_mul, map_dual_mul_ratCast, period_probe_eq_leading_block e a m, period_probe_eq_leading_block e a m', show symplecticBlock e (φ ∘ realScaledPeriod μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (rho_eq_block_matrix e a h₀ _)
      (rho_block_decomposition e a _).2.1).1, inv_eq_right_inv (rational_symplectic_mul_inv γ).1, mul_assoc, (rational_symplectic_mul_inv γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (translationBlock e), symplecticBlock e x * v ∈ LinearMap.range (translationBlock e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← transformedAction e a h₀ x (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (blocks_of_graded_projections e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (translationBlock e), ∀ v' ∈ LinearMap.range (translationBlock e), scaledBoxBudget v v' ∈ LinearMap.range (hOrderAux e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← pairing_eq_central_block_of_bracket e a h₀ (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one x)).1 (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (blocks_of_graded_projections e a y).2.1, (blocks_of_graded_projections e a x).2.1]⟩
  obtain ⟨φ, q⟩ := exists_uniform_period_probe e a
  obtain ⟨-, hAddEq, hKeyAux⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [IsInfinitesimallySymplectic])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (pairing_zero_left_right_and_self _).2.1, smul_zero, mul_one, smul_smul] at hAddEq hKeyAux
  have hBMemRange : b ∈ LinearMap.range (translationBlock e) := by
    rw [← sub_eq_iff_eq_add'.2 hAddEq]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (hOrderAux e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at hKeyAux
    rw [← sub_eq_iff_eq_add'.2 hKeyAux]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ hBMemRange _ (h _).2)))
  rw [← (blocks_of_graded_projections e a z).2.2] at hz
  have hZSpec := rho_inv_mul_rho (D := D) z
  generalize BinaryPolynomial2 D ℚ *ᵥ z = z at hz hZSpec
  obtain ⟨u, hu⟩ := main_of_finiteness_inputs e (β := MixedShimura2.jacobiBlockMatrix (intToRat γ.1) b 0) (δ := castMap2 δ) fun x => by
    obtain ⟨⟨y, hYSpec, y2⟩, hSubmoduleMem⟩ := h x
    obtain ⟨v, hVEq⟩ := add_mem (sub_mem hSubmoduleMem (r1 y _ hBMemRange)) (Submodule.smul_mem _ (-slotDegree D ℚ x) hBMemRange)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ hBMemRange _ hSubmoduleMem)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ hBMemRange _ (r1 y _ hBMemRange)))
    obtain ⟨u, u1, hUSpec⟩ := mk e a (-slotDegree D ℚ x) y v t
    exact ⟨u, by rw [rho_eq_block_matrix e a h₀ x, powAct a s _ _ _ _ _ (rho_block_decomposition e a x).2.1, u1, hVEq, ht, hYSpec, smul_zero, add_zero], hUSpec.trans y2⟩
  have e3 : MixedShimura2.jacobiBlockMatrix 1 0 (hOrderAux e z) * MixedShimura2.jacobiBlockMatrix (intToRat γ.1) b 0 = intToRat β.1 := by
    rw [(((a.l.hOptimalInput g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [scaledBoxBudget]
  have one_le_I_two : Support2 2⁻¹ (MixedShimura2.jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) (hOrderAux e z) - 1) :=
    block_transform_sub_one_supported (by simpa using supportedOn_zero) supportedOn_zero (by simpa using supportedOn_zero) (by simpa [hz] using hc.scaleChain 2⁻¹)
  have hAdOneBound : Support2 1 (ad D.L ℚ z) := by
    have := e.localShiftPoint z hZSpec fun i j => by
      obtain ⟨k, hk⟩ := one_le_I_two i j
      rw [complex_rho_grade_two_blocks e a hZSpec, show toSubmodule2 0 0 0 (hOrderAux e z) i j = (MixedShimura2.jacobiBlockMatrix 1 (0 : IsPowerProductForm g r ℚ) (hOrderAux e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (MixedShimura2.e3 g r).surjective i
        obtain ⟨j, rfl⟩ := (MixedShimura2.e3 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [MixedShimura2.jacobiBlockMatrix, toSubmodule2, matrixBlock, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (one_supported_on_one.add hAdOneBound).realSquareMatrix (h' _ (intToRat β⁻¹.1 * MixedShimura2.jacobiBlockMatrix 1 0 (hOrderAux e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, e3, (rational_symplectic_mul_inv β).2]))
    (block_transform_sub_one_supported (supportedOn_sub_one_of_dvd (e1 ▸ c1)) hb ((hb.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix (int_cast_supported_on_one _)) (supportedOn_zero.sub2 ((((hb.translateWitt.realSquareMatrix symplectic_form_supported_one).mul hb).scaleChain _).mono k ?_)))
    ((int_cast_supported_on_one _).mul_of_left_integral ?_) (supportedOn_sub_one_of_dvd hCompat)), by simpa [e3] using (grade_two_translation_lift e a h₀ hZSpec).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using one_le_I_two.add (one_supported_on_one.mono 2 (by simp))
theorem exists_bounded_lifting_level : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : IntGL n, IsAut2 D μ₀ (γ.1.map Int.cast) → IsAut2 D μ₀ (γ⁻¹.1.map Int.cast) → sameValueAt N γ.1 1 →
    ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧ IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ) := by
  obtain ⟨F, hF, sF⟩ := exists_bounded_column_splitting ζ a
  obtain ⟨s, hs, hSRight⟩ := (ζ.α 0).exists_bounded_inner_inverse
  replace hs : e.α * s = 1 := (filteredWindow e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (valClosure e j * F j)ᵀ * -J (Fin g) ℚ * (valClosure e j * F j) = K
  have baseChangeSubmodule : SizeAtMost2 9 Ω K := hK ▸ SizeAtMost2.sum2 fun j => (((ζ.valClosure j _).mul (sF j)).translateWitt.mul .neg_symplectic_matrix).mul ((ζ.valClosure j _).mul (sF j).mono)
  have pd : ∀ μ ∈ hermitianDomain2 D μ₀, (hqMem3 ℝ K * hcLe2 (tau2 (e.σ μ).1)).PosDef := fun μ m => by
    convert posDef_sum_conj (neg_symplectic_mul_period_posDef e a m) (E := fun j => hqMem3 ℝ (valClosure e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show hqMem3 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change hqMem3 ℝ _ * _ = _
    rw [ratCastMatrix_mul2 _ (valClosure e j * F j), ratCastMatrix_mul2 _ (-J _ ℚ), cast_transpose, mul_assoc, hF.column_section_commutes_period a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ hermitianDomain2 D μ₀) => denominator_mul_inv_height_pow_le (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : MatrixFamily g ℚ)])
    (by simp) (pd μ m) (neg_symplectic_mul_period_posDef e a m)
  obtain ⟨M, hM, hMSpec, h⟩ := (commute_of_deep_congruence (ν := 11) baseChangeSubmodule.mono (baseChangeSubmodule.inv2.mul .neg_symplectic_matrix)).ex
  have hLinear : IsLinearMap ℚ (inducedAction2 e F) := ⟨by simp [inducedAction2, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [inducedAction2, Finset.smul_sum]⟩
  obtain ⟨N, hN, eventuallyDivisible, ⟨h1, h2⟩, h3, h4⟩ := HasLinearLift.ex (ν := 22) (factorial_levels_and (factorial_levels_and (linear_map_preserves_divisibility hLinear hM hMSpec fun X x => .sum2 fun j =>
    ((ζ.valClosure j _).mul (x _)).mul (sF j).mono) (linear_map_preserves_divisibility (f := fun X : SquareMatrix n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans twice_last_radius_le_twice_total) fun X x => ((ζ.α _).mul (x _)).mul hSRight.mono)) (factorial_levels_and
    (linear_map_preserves_divisibility (f := fun X : SquareMatrix n ℚ => translationBlock e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos twice_last_radius_le_twice_total
      fun X x => (rho_block_height_bounds (ζ.rw (x 18))).2.1)
    (linear_map_preserves_divisibility (f := fun X : SquareMatrix n ℚ => hOrderAux e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos twice_last_radius_le_twice_total
      fun X x => (rho_block_height_bounds (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, eventuallyDivisible, fun γ A A' c => ?_⟩
  have q := of_is_aut_int_cast e a h₀ A
  have q' := of_is_aut_int_cast e a h₀ A'
  obtain ⟨i, i'⟩ := rational_matrix_mul_inv γ
  have c : Support2 N (castMap2 γ - 1) := supportedOn_sub_one_of_dvd c
  have c' : Support2 N (castMap2 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.realSquareMatrix (B := castMap2 γ⁻¹) (int_cast_supported_on_one _)).neg2
  generalize castMap2 γ = u, castMap2 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, Support2 N (X - 1) → Support2 M (inducedAction2 e F X - 1) ∧ Support2 1 (inducedAction2 e F X) ∧ Support2 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [hLinear.map_sub, show inducedAction2 e F 1 = 1 by simpa [inducedAction2] using hF.1] at this
    exact ⟨this, by simpa using this.one2.add one_supported_on_one, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).one2.add one_supported_on_one⟩
  have hMapMulVec : realScaledPeriod (hqMem3 ℂ u *ᵥ μ₀) = hqMem3 ℝ u *ᵥ realScaledPeriod μ₀ := eq_of_rational_linear_probes fun φ => by
    rw [dual_comp_ratCast_mulVec]
    exact .trans (by rw [mulVec_smul]; rfl) (dual_comp_ratCast_mulVec (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : inducedAction2 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.profileSeq a h₀ q
    have k' := mul_eq_one_comm.1 (inv_mul_of_pos_def_mul (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.induced_action_mul_translation_block a q' y).2 o, (hF.induced_action_mul_translation_block a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, period_probe_eq_leading_block e a m, period_probe_eq_leading_block e a q.mem, hMapMulVec, dual_comp_ratCast_mulVec, hF.gaussianDeriv a h₀ q i])
    linear_combination (norm := noncomm_ring) (inducedAction2 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (inducedAction2 e F u)ᵀ * k' * J (Fin g) ℚ * inducedAction2 e F u)
  have b := (h3 _ c).neg2
  have d := (h4 _ c).scaleChain (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(blocks_eq_of_rho_eq e a (rho_weight_vector e a)).2.1, sub_zero] at b
  rw [(blocks_eq_of_rho_eq e a (rho_weight_vector e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := exists_lift_of_integral2 (by simpa using Support2.add (block_transform_sub_one_supported (h1 _ c).1.one2 b.one2 ((b.one2.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).sub2 ((((b.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix b.one2).scaleChain _).mono 1 (by simp)))) one_supported_on_one)
    ((((a.l.hOptimalInput g r).1 ℚ).1 _).2 ⟨_, sp, -translationBlock e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • hOrderAux e (u *ᵥ D.w), (rho_block_decomposition e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := exists_intGL_of_integral_inverse (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.flagWeightsSatisfy_of_poly e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : IsTranslationBound e (intToRat β.1) (castMap2 δ) u := ⟨e2 ▸ q.flagWeightsSatisfy_of_poly e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, is_aut_of_preserves_lie_and_mem (fun x => matrix_ext_of_mul_vec fun y => ?_) (sigma_coordinates e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← alpha_mul_ad_comm, ← R.flagWeightsSatisfy_of_poly, q.hm.monoElt]
  · convert (sigma_coordinates e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [act2, ← cast_rational_matrix_eq_int_cast, ← mulVec_smul, ← alpha_real_scaled_period e m, ← alpha_real_scaled_period e q.mem, hMapMulVec, mulVec_mulVec, ← ratCastMatrix_mul2, R.1]
omit ζ a h₀ in
theorem exists_bounded_representatives {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem card_square_matrix_zmod (n N : ℕ) : Nat.card (SquareMatrix n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem index_bound_of_representatives (x : LieAndAnalyticInputs) {M c 𝒯} (hM : 0 < M) (G : MixedShimura2.Good g M c 𝒯) (coordWeight : (E 19 Ω).factorial ∣ M) {S : Finset (SubFamily (g + r))}
    (hS : ∀ γ, FixesLowVectors γ → ∃ γ' ∈ S, FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M) :
    e.IsLevelCompatible M (absoluteGaloisGroup2 e M) ∧ ShimuraComponentBounds.Index2 D μ₀ (absoluteGaloisGroup2 e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, eventuallyDivisible, l⟩ := exists_bounded_lifting_level ζ a h₀
  have d := exists_integral_intertwiner ζ a h₀ M hM coordWeight
  have b := a.b.hMLeB2 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ MixedShimura2.degree_closure_realization g r M → FixesLowVectors β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, ∀ β ∈ MixedShimura2.degree_closure_realization g r M, ∀ δ ∈ B.D.level2 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.hLiftCongr β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := exists_column_splitting e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.hLiftCongr β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, e.σ μ' ∈ MixedDatum.levelOrbit M {e.σ μ} ↔ ∃ γ ∈ absoluteGaloisGroup2 e M, μ' = hqMem3 ℂ (castMap2 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.hOptimalInput g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.hLTwo _).1]
        rw [← ((a.l.hMFourth g r _ (sigma_coordinates e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (rational_symplectic_mul_inv β).2, ((a.G.f.hLTwo _).2.2.1 _).1])
        (by simp only [w, act2]; rw [mulVec_mulVec, (cast_integral_matrix_inv_products δ).2, one_mulVec]))
      have := R.mul R'
      rw [(rational_symplectic_mul_inv β).1, (rational_matrix_mul_inv δ).1] at this
      obtain ⟨γ, rfl⟩ := exists_intGL_of_integral_inverse i i' this.one2
      have v := R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, sigma_injective_on_domain e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun hCore : ShimuraComponentBounds.Index2 D μ₀ (absoluteGaloisGroup2 e M) _ => ⟨⟨⟨hCore.1, hCore.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, hCore⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.isAut_unipotent_real a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := exists_bounded_representatives (Q := fun γ => ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧
      IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)) (fun γ _ => hgZero2 (ZMod N) γ) fun γ i γ' i' h => l _ (isAut_inv_mul i i') (by simpa using isAut_inv_mul i' i) (inv_mul_congruent_of_reduction_eq h)
    choose β δ p1 p2 hStep16 using fun (γ : IntGL n) (h : ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧
      IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := exists_bounded_representatives (Q := (· ∈ absoluteGaloisGroup2 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), hgZero2 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, inv_mul_congruent_of_reduction_eq (congrArg Prod.snd h)⟩, by
        rw [rational_symplectic_mul, show castMap2 _ = _ from cast_integral_matrix_mul _ _, show castMap2 _ = _ from cast_integral_matrix_mul _ _]
        exact ((hStep16 γ i).inv2 (rational_symplectic_mul_inv _).2 (rational_matrix_mul_inv _).2 (rational_matrix_mul_inv _).1).mul (hStep16 γ' i')⟩
    rw [Nat.card_prod, card_square_matrix_zmod, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((card_square_matrix_zmod _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [cast_rational_matrix_eq_int_cast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (mem_fiber_iff_span_translation e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, one_add_ad_acts_by_translation e a m h₀ (span_u_mem_grade_two o), ← cast_rational_matrix_eq_int_cast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, one_add_ad_acts_by_translation e a m h₀ (span_u_mem_grade_two o), ← cast_rational_matrix_eq_int_cast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.sigma_equivariant a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← ratCastMatrix_mul2, (rational_matrix_mul_inv γ).2, ratCastMatrix_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (mem_fiber_iff_span_translation e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura3.ProjectiveVarieties2.N
namespace ShimuraComponentBounds.EffectiveIndex
open Matrix PureShimura2 MixedShimura3 MixedShimura3.ProjectiveVarieties2 MixedShimura3.ProjectiveVarieties2.N
open PureShimuraBounds2 (MonotoneWithAckermannLowerBound ReducedFourVertexData)
open Siegel2 (SymplecticIndex)
open GrowthBounds (ScaleAtLeast65536 E Le)
def BoundedCosetRepresentatives : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (Siegel2.SubFamily (g + r)),
  G.card ≤ (Fintype.card (Siegel2.LayeredIndex g M)).factorial * (4 * M) ^ Fintype.card (MixedShimura2.PreservesUpper g r M) ∧
    ∀ γ, MixedShimura2.FixesLowVectors γ → ∃ γ' ∈ G, MixedShimura2.FixesLowVectors γ' ∧ γ'⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M
theorem matrix_size_of_algebraic_bound (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : ReducedFourVertexData R A) (ν : ℕ) : N.SizeAtMost2 ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, hStep16⟩ := h i j
  have := (algebraic_height_properties R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, hStep16, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact PureShimuraBounds2.B.heightAtMost_mono ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (GrowthBounds.le_E_of_le ν (GrowthBounds.le_E 1 R))
theorem effective_embedding_index_bound (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (go : MixedShimura2.growthFunctionExists 9) (cos : BoundedCosetRepresentatives) : forAllCoordinateEmbeddings fun _ D μ₀ _ _ _ _ e => ∀ R, separatedImageBound e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.IsLevelCompatible M (absoluteGaloisGroup2 e M) ∧ Index2 D μ₀ (absoluteGaloisGroup2 e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, hSqTermNonneg, wR, -⟩, hSecondPart, ⟨⟨b, ⟨nRPrime, hSlackBound⟩, -⟩, -⟩, sα, hRhoSpec, -⟩ M hM coordWeight
  replace b : ScaleAtLeast65536 R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans hSecondPart
  have r1 : r ≤ R := le_add_self.trans hSecondPart
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → complementDigitSum (E 1 R) a := fun a _ h =>
    ⟨h.trans (GrowthBounds.le_E_one_of_Le b (.add (.mul (.add (.pairSub le_rfl) (.pairSub le_rfl)) (.add (.pairSub le_rfl) (.pairSub le_rfl))) (.pairSub le_rfl)))⟩
  have hLeSq : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (SymplecticIndex g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (SymplecticIndex (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (SymplecticIndex g × SymplecticIndex g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (SymplecticIndex (g + r) × SymplecticIndex (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) nRPrime)
  have hCoeffBound : ∀ {m} {L : LieLattice2 m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.SizeAtMost2 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    PureShimuraBounds2.B.heightAtMost_mono (PureShimuraBounds2.B.heightAtMost_of_int (h i j k) (lt_of_lt_of_le (by norm_num) b)) (GrowthBounds.le_E 1 R)
  rw [← GrowthBounds.E_comp 19 1] at coordWeight
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (GrowthBounds.up (GrowthBounds.E_mono 9 (GrowthBounds.le_E_one_of_Le b (.add (.pairSub g1) .discriminant_estimates_le_bound))))).trans coordWeight⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos twice_last_radius_le_twice_total).trans coordWeight)
  obtain ⟨h, i, T, hTSpec, hT⟩ := index_bound_of_representatives (e := e) ⟨fun i => matrix_size_of_algebraic_bound algebraic_height_properties (hRhoSpec i), matrix_size_of_algebraic_bound algebraic_height_properties sα, fun ν i _ => PureShimuraBounds2.B.heightAtMost_mono (wR i) (GrowthBounds.le_E_of_le ν (GrowthBounds.le_E 1 R)),
    hCoeffBound hSqTermNonneg, fun i j => by
      convert ((hCoeffBound hSlackBound i).mul (hCoeffBound hSlackBound j)).trace_height_bound using 1
      simp [killingMatrix2, trace, mul_apply]⟩ a h₀ x hM G coordWeight hS
  refine ⟨h, i, T, hTSpec.trans ?_, hT⟩
  have k : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .pairSub (GrowthBounds.le_E_of_le _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .pairSub (GrowthBounds.le_E_of_le _ le_add_self)
  rw [GrowthBounds.E_comp]
  exact GrowthBounds.le_E_succ_of_Le (b.mono le_self_add) (.mul (.pow (.pow (.pairSub (GrowthBounds.E_mono _ le_self_add)) (u nR)) (u nR)) (.mul (.of_le2 cS
    (.mul (.factorial3 (.pow m (.add (u g1) (u g1)))) (.pow (.mul .discriminant_estimates_le_bound m) (.mul (.add (.mul (u r1) (u r1)) .discriminant_estimates_le_bound) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u nRPrime)) (u nRPrime))))
theorem assemble_effective_index_bound (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (go : MixedShimura2.growthFunctionExists 9) (cos : BoundedCosetRepresentatives) (F : ℕ → ℕ) (f : MonotoneWithAckermannLowerBound F) : CompatibleLevelSubgroup F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM coordWeight =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := effective_embedding_index_bound a x algebraic_height_properties go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (iterate_bound_step (m := 0) f b le_rfl)).trans coordWeight)
  ⟨_, h, i, T, c.trans (iterate_bound_step (m := 0) f (le_add_right b) le_rfl), t⟩
end ShimuraComponentBounds.EffectiveIndex
