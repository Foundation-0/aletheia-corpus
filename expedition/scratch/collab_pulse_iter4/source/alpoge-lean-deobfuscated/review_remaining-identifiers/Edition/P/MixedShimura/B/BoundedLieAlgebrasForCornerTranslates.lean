/- Reading edition
Constructs Lie algebras of controlled size whose admissible points are exactly those
reached by symmetric corner translates, also in the block direct sum setting, and shows
block sums are affine in the second factor.
-/

import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem exists_bounded_lie_for_corner_translates (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) : ∃ N₀, ∀ (𝔥 : Lie (g + r)) T₀ N, IsAdmissibleExtension 𝔥 T₀ → SizeAtMost2 𝔥 N →
    ∃ hPrime7, SizeAtMost2 hPrime7 (N + N₀) ∧ ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension hPrime7 T ↔ ∃ T' ∈ lieLocus (modular_uniform_below_budget g 𝔲) T, IsAdmissibleExtension 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.hML2 g r
  obtain ⟨N₀, γ₀, hBaseLevel, g1⟩ := (l.closureProp g r).1 (modular_uniform_below_budget g 𝔲)
  have ce : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ A ∈ modular_uniform_below_budget g 𝔲, intToRat γ.1 * A * intToRat γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.hOptimalInput g r).2.2.1 γ h
    have := (((l.hOptimalInput g r).1 ℚ).2.2 _ ((G.f.hLTwo g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [IsInfinitesimallySymplectic])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← rat_matrix_mul, mul_inv_cancel]
    simp [scaledBoxBudget, intToRat]
  refine ⟨N₀, fun 𝔥 T₀ N h ⟨γ, s1, s2⟩ => ?_⟩
  have nm := le_normalizer_of_block_condition l 𝔲 h.2.1
  obtain ⟨hPrime7, e⟩ : ∃ hPrime7 : Lie (g + r), hPrime7.toSubmodule = (modular_uniform_below_budget g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((modular_uniform_below_budget g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : modular_uniform_below_budget g 𝔲 ≤ hPrime7 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have hLieLe : 𝔥 ≤ hPrime7 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.hMatrixInput g r).2.1
  refine ⟨hPrime7, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ hBaseLevel A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨hLieLe a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (complex_lie_span_mono hLieLe b.2.2) (complex_lie_span_mono l1 a.2)⟩⟩⟩
  obtain ⟨Y, hYMemLeft, Y', y2, hSumEq⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := degreeBlock (modular_uniform_below_budget g 𝔲) ⊔ degreeBlock 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : ReducedFourVertexData r ℂ), toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S + t • toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) S' = toSubmodule2 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : toSubmodule2 0 0 (0 : IsPowerProductForm g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, hSSymm, rfl⟩ : ∃ S : ReducedFourVertexData r ℂ, S.IsSymm ∧ Y = toSubmodule2 0 0 0 S := by
    clear hSumEq
    induction hYMemLeft using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
        simp [toC, toSubmodule2, matrixBlock]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, hSymmLeftEq, hSymmRightEq, -⟩ := (l.hSymmetricInput g r).2.1 _ hT.2 (lowerUnit T) _ (((l.hSymmetricInput g r).1 T hT).2.1.add (hSSymm.smul (I / 2)))
  have hMatrixEq := (l.hMFourth g r _ c1).2.2.1
  rw [c2, hSymmLeftEq, hSymmRightEq, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at hMatrixEq
  have hBlockEq := hMatrixEq.trans (Eq.trans (by simp [tau2]) ((congrArg (· + (-1 : ℂ) • toSubmodule2 0 0 0 S) (l.hMFourth g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [hBlockEq, add_sub_cancel_left]; exact Submodule.smul_mem _ _ hYMemLeft⟩, c1, h.2.1, by
    rw [hBlockEq, ← hSumEq]; simpa using y2⟩

theorem blockSum_add_smul {g₁ r₁ : ℕ} (s : CoordinateFamily (g₁ + r₁)) (T Δ : CoordinateFamily (g + r)) (t : ℂ) : reindexedBlockDiagonal s (T + t • Δ) = reindexedBlockDiagonal s T + t • reindexedBlockDiagonal 0 Δ := by
  ext i j
  obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective j <;>
    simp [reindexedBlockDiagonal]
theorem exists_bounded_lie_for_blockSum_translates (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) (g₁ r₁ : ℕ) : ∃ N₀,
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, IsAdmissibleExtension 𝔥 X → SizeAtMost2 𝔥 N → ∃ hPrime7, SizeAtMost2 hPrime7 (N + N₀) ∧ ∀ s ∈ siegelBlockMatrices g₁ r₁, ∀ T ∈ siegelBlockMatrices g r,
      IsAdmissibleExtension hPrime7 (reindexedBlockDiagonal s T) ↔ ∃ T' ∈ lieLocus (modular_uniform_below_budget g 𝔲) T, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T') := by
  have hu' : ∀ S ∈ 𝔲.map (lowerRightBlockLinearMap ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : baseChangeSubmodule ℂ (𝔲.map (lowerRightBlockLinearMap ℚ r₁ r)) = (baseChangeSubmodule ℂ 𝔲).map (lowerRightBlockLinearMap ℂ r₁ r) := by
    rw [baseChangeSubmodule, baseChangeSubmodule, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [lowerRightBlockLinearMap]
  have e2 : ∀ (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) S, reindexedBlockDiagonal s (T + idempotent_combination_mul g S) = reindexedBlockDiagonal s T + idempotent_combination_mul (g₁ + g) (lowerRightBlockLinearMap ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (idempotent_combination_mul g S), blockSum_add_smul, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective j <;>
        rw [reindexedBlockDiagonal, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [lowerRightBlockLinearMap, idempotent_combination_mul, blockIndexEquiv]
  refine (exists_bounded_lie_for_corner_translates G l hu').imp fun N₀ h 𝔥 X N h1 h2 => (h 𝔥 X N h1 h2).imp fun hPrime7 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.orbitEquiv g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.hMatrixInput _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.hMatrixInput _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

end N
end MixedShimura2
