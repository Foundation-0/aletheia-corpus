/- Reading edition
Studies block matrices for the parabolic Lie algebra, including block extraction,
commutator formulas and linearity. It shows that suitable Lie automorphisms fixing the
centre act by a symplectic matrix plus a conjugating unipotent element.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.PureShimura.R.RationalComplexStructuresAndLieAutomorphisms

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.RelationInput
open Matrix PureShimura2.LinearGroup PureShimura2.LinearGroup.ResidueSubspaceFamily
open Siegel2 (MatrixFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic intToRat toR)
open MixedShimura2 (toSubmodule2 scaledBoxBudget jacobiBlockMatrix matrixBlock e3 IsPowerProductForm ReducedFourVertexData IsParabolicInfinitesimal LieBlockAlgebraStatement JacobiGroupLiftStatement ComplexStructureEquivariance low FixesLowVectors lowerRightBlock2 castBlock siegelBlockMatrices toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : MatrixFamily g ℚ} {v v' u b : IsPowerProductForm g r ℚ} {S S' : ReducedFourVertexData r ℚ}

theorem eq_of_mul_eq_forall (j : Fin r) (h : ∀ u : IsPowerProductForm g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem eq_of_symplectic_trace_pairings_eq (h : ∀ q : IsPowerProductForm g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem trace_mul_bracket_eq_neg_two_mul_trace (h : S.IsSymm) (p q : IsPowerProductForm g r ℚ) : (S * scaledBoxBudget p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [scaledBoxBudget, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem ratio_scalar_descends (j : Fin r) (α : IsPowerProductForm g r ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ) (h : ∀ m : ReducedFourVertexData r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : IsPowerProductForm g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : MatrixFamily g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : IsPowerProductForm g r ℚ), α (p * (single j k 1 : ReducedFourVertexData r ℚ)) = α p * (single j k 1 : ReducedFourVertexData r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : ReducedFourVertexData r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : IsPowerProductForm g r ℚ) = x • ((single i j 1 : IsPowerProductForm g r ℚ) * (single j k 1 : ReducedFourVertexData r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def vectorBlockProjection : MatrixFamily (g + r) ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => e3 g r (.inl i)) fun j => e3 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : MatrixFamily (g + r) ℚ →ₗ[ℚ] ReducedFourVertexData r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => e3 g r (.inr (.inl i))) fun j => e3 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem vector_block_of_blockMatrix : vectorBlockProjection (toSubmodule2 c a v S) = v := by ext; change toSubmodule2 c a v S _ _ = _; simp [toSubmodule2, matrixBlock]
theorem symm_block_of_blockMatrix : pS (toSubmodule2 c a v S) = S := by ext; change toSubmodule2 c a v S _ _ = _; simp [toSubmodule2, matrixBlock]
theorem pairing_zero_right2 : scaledBoxBudget v 0 = 0 := by simp [scaledBoxBudget]
theorem zero_mem_symplectic_lie3 : IsInfinitesimallySymplectic (0 : MatrixFamily g ℚ) := by simp [IsInfinitesimallySymplectic]
structure harm (φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) : Prop where
  par : ∀ A, IsParabolicInfinitesimal A → IsParabolicInfinitesimal (φ A)
  monoElt : ∀ A B, IsParabolicInfinitesimal A → IsParabolicInfinitesimal B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  hSurj13 : ∀ B, IsParabolicInfinitesimal B → ∃ A, IsParabolicInfinitesimal A ∧ φ A = B
  fix : ∀ S : ReducedFourVertexData r ℚ, S.IsSymm → φ (toSubmodule2 0 0 0 S) = toSubmodule2 0 0 0 S
section
variable (M : LieBlockAlgebraStatement)
include M
theorem inj : toSubmodule2 c a v S = toSubmodule2 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem hyPolar (v v' : IsPowerProductForm g r ℚ) : (scaledBoxBudget v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem monoElt (p : IsInfinitesimallySymplectic a) (p' : IsInfinitesimallySymplectic a') : toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S =
    toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem b1 (p : IsInfinitesimallySymplectic a) : toSubmodule2 t a v S * toSubmodule2 0 0 u S' - toSubmodule2 0 0 u S' * toSubmodule2 t a v S = toSubmodule2 0 0 (a * u - t • u) (scaledBoxBudget v u - (2 * t) • S') := by
  rw [monoElt M p zero_mem_symplectic_lie3]; simp
theorem b2 (p : IsInfinitesimallySymplectic a) : toSubmodule2 t a v S * toSubmodule2 1 0 b S' - toSubmodule2 1 0 b S' * toSubmodule2 t a v S =
    toSubmodule2 0 0 (a * b + v - t • b) (scaledBoxBudget v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [monoElt M p zero_mem_symplectic_lie3]; simp
theorem add : toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
  have z : toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem mem_lie_iff_exists_blocks {A : MatrixFamily (g + r) ℚ} : IsParabolicInfinitesimal A ↔ ∃ c a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : IsPowerProductForm g r ℚ) (p : IsInfinitesimallySymplectic a) (q : S.IsSymm) : IsParabolicInfinitesimal (toSubmodule2 c a v S) := (mem_lie_iff_exists_blocks M).2 ⟨c, a, v, S, p, q, rfl⟩
def vectorEmbedding : IsPowerProductForm g r ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ :=
  ⟨⟨fun v => toSubmodule2 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} (h : harm φ)
include j h
theorem E (c : ℚ) (v : IsPowerProductForm g r ℚ) (p : IsInfinitesimallySymplectic a) (q : S.IsSymm) : ∃ a' v' S', IsInfinitesimallySymplectic a' ∧ S'.IsSymm ∧ φ (toSubmodule2 c a v S) = toSubmodule2 c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (mem_lie_iff_exists_blocks M).1 (h.par _ (P M c v p q))
  have := h.monoElt _ _ (P M c v p q) (P M 0 0 zero_mem_symplectic_lie3 isSymm_one)
  rw [e, h.fix _ isSymm_one, b1 M p, b1 M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, pairing_zero_right2, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem hPos13 (v : IsPowerProductForm g r ℚ) : ∃ v' S', φ (toSubmodule2 0 0 v 0) = toSubmodule2 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v zero_mem_symplectic_lie3 isSymm_zero
  have D : ∀ b (u : IsPowerProductForm g r ℚ), IsInfinitesimallySymplectic b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, hY, hYSpec⟩ := h.hSurj13 _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (mem_lie_iff_exists_blocks M).1 hY
    have k1_2 := h.monoElt _ _ hY (P M 0 v zero_mem_symplectic_lie3 isSymm_zero)
    rw [b1 M p₀, smul_zero, sub_zero] at k1_2
    have k2 := h.monoElt _ _ (P M 0 (a₀ * v - t • v) zero_mem_symplectic_lie3 (hyPolar M v₀ v)) (P M 0 v zero_mem_symplectic_lie3 isSymm_zero)
    rw [b1 M zero_mem_symplectic_lie3, k1_2, hYSpec, e, monoElt M pb p, monoElt M (commutator_mem4 pb p) p] at k2
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at k2
    rw [h.fix _ (hyPolar M _ _), inj M] at k2
    exact ⟨k2.2.1.symm, k2.2.2.1.symm⟩
  have a2 : a * a = 0 := eq_of_mul_eq_forall j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u zero_mem_symplectic_lie3).2
  obtain rfl : a = 0 := ext_of_mulVec fun u => by
    have k : a * (a * ResidueSubspaceFamily.exists_lattice_matrix_factorization u u - ResidueSubspaceFamily.exists_lattice_matrix_factorization u u * a) - (a * ResidueSubspaceFamily.exists_lattice_matrix_factorization u u - ResidueSubspaceFamily.exists_lattice_matrix_factorization u u * a) * a = 0 := by
      rw [← (D _ 0 (symProd_isInfinitesimallySymplectic u u)).1]; noncomm_ring
    have z : ResidueSubspaceFamily.exists_lattice_matrix_factorization 0 u = 0 := by simp [ResidueSubspaceFamily.exists_lattice_matrix_factorization]
    rw [bracket_symProd_eq_add p, mul_add, add_mul, add_sub_add_comm, bracket_symProd_eq_add p, bracket_symProd_eq_add p, mulVec_mulVec, a2, zero_mulVec, sym_comm u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (eq_zero_of_symProd_eq_zero n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem hNPos4 : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : IsPowerProductForm g r ℚ → ReducedFourVertexData r ℚ, ∀ v S, S.IsSymm →
    φ (toSubmodule2 0 0 v S) = toSubmodule2 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : IsPowerProductForm g r ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ, ∀ v, ∃ S', φ (toSubmodule2 0 0 v 0) = toSubmodule2 0 0 (α v) S' :=
    ⟨vectorBlockProjection ∘ₗ φ ∘ₗ vectorEmbedding M, fun v => by
      obtain ⟨v', S', e⟩ := hPos13 M j h v
      exact ⟨S', by rw [show (vectorBlockProjection ∘ₗ φ ∘ₗ vectorEmbedding M) v = v' from (congrArg vectorBlockProjection e).trans vector_block_of_blockMatrix]; exact e⟩⟩
  choose σ hα using hα
  have hTracePreserved : ∀ m : ReducedFourVertexData r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.monoElt _ _ (P M 0 p zero_mem_symplectic_lie3 isSymm_zero) (P M 0 q zero_mem_symplectic_lie3 isSymm_zero)
      rw [hα, hα, b1 M zero_mem_symplectic_lie3, b1 M zero_mem_symplectic_lie3] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (hyPolar M _ _), inj M] at k
      have := trace_mul_bracket_eq_neg_two_mul_trace hm (α p) (α q)
      rw [← k.2.2.2, trace_mul_bracket_eq_neg_two_mul_trace hm] at this
      linarith
  have hTracePreservedOne := hTracePreserved 1 isSymm_one
  simp only [Matrix.mul_one] at hTracePreservedOne
  have hAlphaSurjective : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => eq_of_symplectic_trace_pairings_eq fun q => by rw [← hTracePreservedOne, e, hTracePreservedOne]
  obtain ⟨γ, e⟩ : ∃ γ : MatrixFamily g ℚ, ∀ p, α p = γ * p :=
    ⟨_, ratio_scalar_descends j α fun m hm p => eq_of_symplectic_trace_pairings_eq fun q => by obtain ⟨q, rfl⟩ := hAlphaSurjective q; rw [hTracePreservedOne, hTracePreserved m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (eq_of_mul_eq_forall j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using hTracePreservedOne p q
  · rw [show toSubmodule2 0 0 v S = toSubmodule2 0 0 v 0 + toSubmodule2 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem hundred_le_lam (M2 : JacobiGroupLiftStatement) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (lowerRightBlock2 g r) = toSubmodule2 1 0 b S₀ ∧
    (∀ v, vectorBlockProjection (φ (toSubmodule2 0 0 v 0)) = γ * v) ∧ ∀ A, IsParabolicInfinitesimal A → φ A * jacobiBlockMatrix γ b ((2 : ℚ)⁻¹ • S₀) = jacobiBlockMatrix γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := hNPos4 M j h
  have A1 : ∀ {t a v S a' v' S'}, IsInfinitesimallySymplectic a → S.IsSymm → IsInfinitesimallySymplectic a' → φ (toSubmodule2 t a v S) = toSubmodule2 t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := eq_of_mul_eq_forall j fun u => by
        have := h.monoElt _ _ (P M t v p q) (P M 0 u zero_mem_symplectic_lie3 isSymm_zero)
        rw [e, N _ _ isSymm_zero, b1 M p, b1 M p', smul_zero, sub_zero, N _ _ (hyPolar M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 zero_mem_symplectic_lie3 isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 zero_mem_symplectic_lie3 isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, IsInfinitesimallySymplectic a → S.IsSymm → IsInfinitesimallySymplectic a' → φ (toSubmodule2 t a v S) = toSubmodule2 t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = scaledBoxBudget v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.monoElt _ _ (P M t v p q) (P M 1 0 zero_mem_symplectic_lie3 isSymm_zero)
      rw [e, e₀, b2 M p, b2 M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, pairing_zero_right2] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, vector_block_of_blockMatrix], fun A hA => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (mem_lie_iff_exists_blocks M).1 hA
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have hZeroSpec := (A2 zero_mem_symplectic_lie3 isSymm_zero zero_mem_symplectic_lie3 (N v 0 isSymm_zero)).2
  obtain ⟨k1_2, k2⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at hZeroSpec k1_2 k2 ⊢
  generalize a' * b = z at k1_2 ⊢
  obtain rfl : v' = x - z + t • b := by rw [k1_2]; abel
  congr 2
  simp only [scaledBoxBudget, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at hZeroSpec k2 ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • k2 + (-(2 : ℚ)⁻¹) • hZeroSpec
end
end MixedShimura3.FinalAssembly.RelationInput
