/- Reading edition
Compares tangent spaces when special loci lie in fibers of equal dimension, shows discs
inside a discrete orbit are constant, and rewrites weighted entry sums as traces with norm
bounds.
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
theorem tangent_le_of_fiber_subset (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : CoordinateFamily (g + r)}
    (h : TorsionMatrixCompatibility 𝔨 p) (hp' : p' ∈ siegelBlockMatrices g r) (h1 : lieLocus 𝔨 p ⊆ D.toFamily2 p') (h2 : hFinMod (specialHull 𝔲 p') p' = hFinMod (specialHull 𝔲 p) p) :
    lieTangentSubspace 𝔨 p ≤ lieTangentSubspace (specialHull 𝔲 p) p := by
  have : Countable (MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : degree_closure_realization g r M => ((eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l γ.2) (conj_transport_special_hull G l (fixes_low_of_mem_level_group l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, hIterateLeAckFour⟩, hIterateLeAckFiveSucc, -, -, -, -⟩⟩ := l.dataExists g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, hRangeWitness⟩ := l.algebraic g r _ U Φ (Set.range fun γ : degree_closure_realization g r M => lieLocus (specialHull 𝔲 (act2 γ.1.1 p')) (act2 γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) hIterateLeAckFiveSucc (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).left_combined_of_linear_input l, rfl⟩)
    (hIterateLeAckFour.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (hIterateLeAckFour.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [hIterateLeAckFour] at hRangeWitness
  have hTagCapacity := (t γ).1 (m _ hp')
  have hFirstIndexCardBound := hTagCapacity.mem_lie_domain_iff_admissible.1 (hRangeWitness (mem_own_lie_domain _ h.1))
  have hFirstCostLeSize := ((l.hPartitionInput g r _ _ (hFirstIndexCardBound.left_combined_of_linear_input l)).2.2.2.1 _ ((m _ h.1).left_combined_of_linear_input l)).2.2.2.1.2 (((hTagCapacity.mixed_dim_eq_kernel_add_projected l hFirstIndexCardBound).trans
    ((t γ).2.2.trans h2)).trans_le (locus_dim_mono (le_inf (sup_le (hFirstIndexCardBound.partner_le l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (tangent_space_mono inf_le_left p) (dim_le_inf_of_subset l h ((m _ h.1).left_combined_of_linear_input l)
    (hRangeWitness.trans ((hTagCapacity.lie_domain_eq_of_admissible hFirstIndexCardBound).ge.trans hFirstCostLeSize)))).ge.trans (tangent_space_mono inf_le_right p)

theorem disc_constant_of_orbit {n : ℕ} {T : ℂ → CoordinateFamily n} (h : IsHolomorphicAtIdentity (partitionEntropy T)) {s : CoordinateFamily n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : SubFamily n, act2 γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (MatrixFamily n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : SubFamily n => act2 γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem sum_entries_eq_trace {n : ℕ} (L : MatrixFamily n ℤ) (Δ : CoordinateFamily n) :
    ∑ j : EuclideanPlane n, (L (.inr j.2) (.inl j.1) : ℂ) * pairEntry Δ j = (toC (intToRat L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, intToRat, pairEntry]
theorem norm_trace_mul_le_of_entry_bounds {n : ℕ} {L : MatrixFamily n ℤ} {Y : MatrixFamily n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (intToRat L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, intToRat] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end MixedShimura2
