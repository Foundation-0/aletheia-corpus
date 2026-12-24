/- Reading edition
Combines Siegel reduction assumptions to bound conjugated integral matrix entries and
constructs bounded coset representatives from finite integer coordinate data.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.C.CongruenceActionPairSubgroup
import P.SpecialPoints.A.AdjointCoordinateAndCommutatorBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.IndexBound
open Matrix PureShimura2 PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.R
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 extendModuli intMatrixToReal2 IsInfinitesimallySymplectic complex_structure_properties gram_bounds)
open GrowthBounds (E Le)
open W (IsTrivialOn realSquareMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul matrix_congr_iff_exists_smul)
variable {g R : ℕ}

theorem adjoin_eq_ev {σ : CoordinateFamily g} (h : σ ∈ siegelProof g) (hyPolar : (extendModuli σ)ᵀ = extendModuli σ) {W : MatrixFamily g ℝ} (s : IsInfinitesimallySymplectic W) :
    (extendModuli σ)⁻¹ * Wᵀ * extendModuli σ = hcLe2 σ * W * hcLe2 σ := ext_iff_trace_mul_right.2 fun Y => by
  rw [← Siegel2.ThetaAndLieBounds.T.adjoin_eq_ev complex_structure_properties h s, ← trace_transpose (Yᵀ * _)]
  simp only [transpose_mul, transpose_transpose, hyPolar, mul_assoc]
theorem pow_bound_le_counting_bound (exists_lower_bound_of_four_places : Siegel2.ExplicitReducedMetricBounds) (hFrame7 : Siegel2.ExplicitIntegerTraceBound) (b : GrowthBounds.ScaleAtLeast65536 R) (gatherAt : SiegelReductionBound g R) (hgLeR : g ≤ R) : ∀ σ ∈ siegelProof g, ∃ δ : Siegel2.SubFamily g,
    ∀ (ι : Type) (A : ι → MatrixFamily g ℤ) (ν : ℝ), 0 < ν → (∀ u, IsInfinitesimallySymplectic (intMatrixToReal2 (A u)) ∧ digitIndex (hcLe2 σ) (intMatrixToReal2 (A u)) ≤ ν ∧
      hcLe2 σ * intMatrixToReal2 (A u) * hcLe2 σ ∈ Submodule.span ℝ (Set.range fun u => intMatrixToReal2 (A u))) →
        ∀ u i j, |((δ.1 * A u * δ⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun σ hσ => by
  obtain ⟨c, c0, c1, gatherAt⟩ := gatherAt
  obtain ⟨a, a1, a0, exists_lower_bound_of_four_places⟩ := exists_lower_bound_of_four_places g c c0 R b hgLeR c1
  obtain ⟨C, C1, hFrame7⟩ := hFrame7 (SymplecticIndex g) a a0 (E 2 R) (b.E 2) (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact GrowthBounds.le_E_succ_of_Le b (Le.add (.pairSub (GrowthBounds.le_E_of_le 1 hgLeR)) (.pairSub (GrowthBounds.le_E_of_le 1 hgLeR)))) a1
  rw [GrowthBounds.E_comp] at C1
  obtain ⟨δ, r⟩ := gatherAt σ hσ
  refine ⟨δ, fun ι A ν hNuPos h u i j => le_trans ?_ (mul_le_mul_of_nonneg_right C1 hNuPos.le)⟩
  have w := (exists_lower_bound_of_four_places _ r).1
  have t : ∀ u, intMatrixToReal2 (δ.1 * A u * δ⁻¹.1) = intMatrixToReal2 δ.1 * intMatrixToReal2 (A u) * intMatrixToReal2 δ⁻¹.1 := fun u => by rw [intMatrixToReal_mul3, intMatrixToReal_mul3]
  have k : ∀ u, (extendModuli (Siegel2.act2 δ.1 σ))⁻¹ * (intMatrixToReal2 (δ.1 * A u * δ⁻¹.1))ᵀ * extendModuli (Siegel2.act2 δ.1 σ) =
      intMatrixToReal2 δ.1 * (hcLe2 σ * intMatrixToReal2 (A u) * hcLe2 σ) * intMatrixToReal2 δ⁻¹.1 := fun u => by
    rw [t, adjoin_eq_ev r.1 w.1 (Siegel2.ThetaAndLieBounds.T.isInfinitesimallySymplectic_conj δ (h u).1), Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds δ hσ]
    simp only [mul_assoc, ← mul_assoc (intMatrixToReal2 δ⁻¹.1) (intMatrixToReal2 δ.1), intMatrixToReal_inv_mul, one_mul]
  refine hFrame7 _ _ ν (Set.range fun u => δ.1 * A u * δ⁻¹.1) w hNuPos ?_ _ ⟨u, rfl⟩ ?_ i j
  · rintro _ ⟨u, rfl⟩
    refine le_trans (le_of_eq ?_) (h u).2.1
    show ((intMatrixToReal2 (δ.1 * A u * δ⁻¹.1))ᵀ * _ * intMatrixToReal2 (δ.1 * A u * δ⁻¹.1) * _).trace = _
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k, t, ← mul_assoc, trace_mul_comm _ (intMatrixToReal2 δ⁻¹.1), digitIndex]
    simp only [mul_assoc, ← mul_assoc (intMatrixToReal2 δ⁻¹.1) (intMatrixToReal2 δ.1), intMatrixToReal_inv_mul, one_mul]
  · show _ * (intMatrixToReal2 (δ.1 * A u * δ⁻¹.1))ᵀ * _ ∈ _
    rw [k]
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap
      (LinearMap.mulRight ℝ (intMatrixToReal2 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 δ.1)) _)).2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨v, rfl⟩, t v⟩) (h u).2.2)
theorem exists_bounded_coset_cover {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) :
    ∃ T : Finset G, T.card ≤ (2 * P + 1) ^ Fintype.card ι ∧ ∀ γ ∈ K, ∃ t ∈ T, t⁻¹ * γ ∈ H := by
  classical
  obtain ⟨hCardPos, hIndexBound⟩ := stepIndex H K P d b k
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero hCardPos.ne'
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  refine ⟨Finset.univ.image fun p : K ⧸ H.subgroupOf K => (p.out : K).1,
    Finset.card_image_le.trans (Nat.card_eq_fintype_card.symm.trans_le hIndexBound), fun γ m => ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_univ (QuotientGroup.mk ⟨γ, m⟩)), ?_⟩⟩
  exact (QuotientGroup.eq (s := H.subgroupOf K)).1 (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, m⟩ : K)))
theorem isActiveSlot {D : Datum2} {B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {y : Vec2 D.n ℝ}
    (h : ApproximableFamily D l r τ B q) (fx : ∀ v, realSquareMatrix l *ᵥ v = v) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (v : Vec2 D.n ℝ) :
    hcLe2 (τ y) * rhoLinear r v * hcLe2 (τ y) = rhoLinear r (-(v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v)) := by
  rw [map_neg, map_add, map_smul, ← commutator_rhoLinear h hy (fx (ad D.L ℝ y *ᵥ v))]
  exact sandwich_eq_neg_add_commutator ((complex_structure_properties g).1 _ (signMatrix h hy)).1 (commutator_rhoLinear h hy (fx v))

end PureShimuraBounds2.B.IndexBound
