/- Reading edition
Shows that traces of integer matrices commuting with a complex structure are sums of
bounded imaginary roots of a monic polynomial, and transfers small-height subspace
generators along coordinate reindexing.
-/

import P.PureShimura.E.EigenvalueBoundsWithAckermannControl
import P.Siegel.C.ComplexStructureOfSiegelPoints

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.IsTranslationBound
open Matrix PureShimura2 PureShimura2.FiniteCoords.PeriodDomainPowers PureShimura2.LinearGroup.HeightBoundedSubspaces Polynomial
open ThetaMatrixArithmetic (queryKey)

abbrev frameZeroSet {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem nsmul_eq_zero_of_mem_kernel {n R : ℕ} (g : GrowthBounds.ScaleAtLeast65536 R) (l : n ≤ R) : ∃ c ≤ GrowthBounds.E 1 R, stripRegion n c := by
  obtain ⟨c, lc, H⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (matrixCentralizer s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaMatrixArithmetic.traceOrthogonal _ from fun _ => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (queryKey z) (matrixCentralizer s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def firstRadius (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem trace_bounded_of_compatible {m x : ℕ} {J Q : SquareMatrix m ℝ} {B : SquareMatrix m ℤ} (j : J * J = -1) (c : J * frameZeroSet B = frameZeroSet B * J) (p : Q.PosDef) (s : (frameZeroSet B)ᵀ * Q = -(Q * frameZeroSet B))
    (b : ∀ i j, |B i j| ≤ x) : firstRadius m x (J * frameZeroSet B).trace := by
  let f : SquareMatrix m ℝ →+* SquareMatrix m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (frameZeroSet B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have hTrace : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (frameZeroSet B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := eval_smul_of_homogeneous (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (frameZeroSet B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_iff_charpoly2] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨eigenvalue_re_eq_zero_of_skew p s (show consistentBlockSum (f (frameZeroSet B)) μ from e ▸ z), norm_eval_le_monomial_bound b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← eigenvalue_iff_charpoly2, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, hTrace, hTrace]
    simp

variable {ι : Type}
theorem one2 [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * frameZeroSet B = frameZeroSet B * J) (p : Q.PosDef)
    (s : (frameZeroSet B)ᵀ * Q = -(Q * frameZeroSet B)) (b : ∀ i j, |B i j| ≤ x) : firstRadius m x (J * frameZeroSet B).trace := by
  have z : frameZeroSet (B.submatrix e e) = (frameZeroSet B).submatrix e e := rfl
  have := trace_bounded_of_compatible (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * frameZeroSet B).submatrix e e).trace = (J * frameZeroSet B).trace from e.sum_comp (J * frameZeroSet B).diag] at this

def hMax2 {n : ℕ} (ε : ι × ι ≃ Fin n) : Vec2 n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem entrywise_apply {n : ℕ} (ε : ι × ι ≃ Fin n) (v : Vec2 n ℚ) (a b : ι) : hMax2 ε v a b = v (ε (a, b)) := rfl

theorem comap_bounded_of_small {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : ThetaMatrixArithmetic.Small2 (V : Set (Matrix ι ι ℚ)) x) : LinearGroup.SpannedByBounded (V.comap (hMax2 ε)) x := fun v hWitness => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (hMax2 ε) | ∃ a, v = matrixCentralizer a ∧ ∀ i, |a i| ≤ x}).map (hMax2 ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : hMax2 ε (matrixCentralizer fun k => z (ε.symm k).1 (ε.symm k).2) = queryKey z := Matrix.ext fun a b => by simp [entrywise_apply, matrixCentralizer, queryKey]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h hWitness)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem joint_consequence_of_inputs {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : LinearGroup.SpannedByBounded (V.comap (hMax2 ε)) x) (l : x ≤ y) : ThetaMatrixArithmetic.Small2 (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, hMax2 ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [entrywise_apply]⟩
  refine Submodule.mem_comap.1 (indicator2 h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem discriminant_estimates_le_bound (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open Siegel2 GrowthBounds in
theorem small_traceZero_subspace (h R x : ℕ) (τ : CoordinateFamily h) (U : Submodule ℚ (MatrixFamily h ℚ)) (hundred_le_lam : GrowthBounds.ScaleAtLeast65536 R) (hR : 4 * h ≤ R) (hτ : τ ∈ siegelProof h)
    (hU : ∀ z ∈ U, IsInfinitesimallySymplectic z ∧ hcLe2 τ * toR z = toR z * hcLe2 τ) (hs : ThetaMatrixArithmetic.Small2 (U : Set (MatrixFamily h ℚ)) x) :
    ThetaMatrixArithmetic.Small2 {z | z ∈ U ∧ (hcLe2 τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨hFirstCond, hSum, hCubic, -⟩ := (complex_structure_properties h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ SymplecticIndex h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : SymplecticIndex h × SymplecticIndex h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, hcBound⟩ := nsmul_eq_zero_of_mem_kernel (n := m * m) (hundred_le_lam.E 1) (le_E_one_of_Le hundred_le_lam (.mul (.pairSub hm) (.pairSub hm)))
  rw [E_comp] at lc
  obtain ⟨A, a1, a2, a3⟩ := exists_bounded_basis_matrix2 (comap_bounded_of_small ε hs)
  let l : MatrixFamily h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (hcLe2 τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, firstRadius m x (l (hMax2 ε (matrixCentralizer (A j)))) := fun j => by
    have z : toR (hMax2 ε (matrixCentralizer (A j))) = frameZeroSet (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, entrywise_apply, matrixCentralizer]
    obtain ⟨u1, hu1Spec⟩ := hU _ (a2 j)
    have hSymplectic : IsInfinitesimallySymplectic (toR (hMax2 ε (matrixCentralizer (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change firstRadius m x (hcLe2 τ * toR _).trace
    rw [z] at hu1Spec hSymplectic ⊢
    refine one2 e hFirstCond hu1Spec hCubic ?_ fun _ _ => a1 _ _
    rw [IsInfinitesimallySymplectic] at hSymplectic
    rw [Siegel2.extendModuli]
    linear_combination (norm := noncomm_ring) -(hSymplectic * hcLe2 τ) - J (Fin h) ℝ * hu1Spec
  choose q t cartanForm_map_one complement_mul_add theta_structure_properties htSum using r
  obtain ⟨G, g1, g2⟩ := PureShimura2.FiniteCoords.PeriodDomainPowers.rel q cartanForm_map_one complement_mul_add (fun p => t p.1 p.2) fun p => theta_structure_properties p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (le_E 2 R)
  refine joint_consequence_of_inputs (V := U ⊓ LinearMap.ker l) ε (PureShimura2.FiniteCoords.PeriodDomainPowers.sub2 hcBound _ A G x _ a1 g1 (fun v hWitness => (a3 v).1 hWitness.1) fun s => ?_) ((discriminant_estimates_le_bound _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (le_E_succ_of_Le (k := 2) hundred_le_lam (.add (.mul (.pairSub hm') (.pairSub hm')) (.add (.mul (.add (.mul (.pow (.add .discriminant_estimates_le_bound (.pairSub hm'))
      (.mul (.mul (.pairSub hm') (.pairSub hm')) (.pairSub hm'))) (.pow (.pairSub hm') .discriminant_estimates_le_bound)) .discriminant_estimates_le_bound) (.pairSub lc)) .discriminant_estimates_le_bound))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (hMax2 ε (s ᵥ* ThetaMatrixArithmetic.queryKey A)) : ℝ) := by
    simp only [vecMul_cast_eq_sum2, map_sum, map_smul, htSum, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end TorsionPoints2.P.IsTranslationBound
