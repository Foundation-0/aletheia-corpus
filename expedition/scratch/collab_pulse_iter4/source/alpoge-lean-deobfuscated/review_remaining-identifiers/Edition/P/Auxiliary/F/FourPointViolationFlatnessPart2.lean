/- Reading edition
Places four reference points in the Euclidean plane and proves that near-extremal sums of
opposite distances under a short-map configuration produce a flat positively homogeneous
asymptotic comparison.
-/

module

public import P.Auxiliary.G.GeodesicInterpolationInterfacePart2
public import P.Auxiliary.G.GeodesicEmbeddingOfTensorValuationsPart2
import P.Auxiliary.G.GeodesicSlopeFourPointBoundPart2
import P.Auxiliary.N.NearEquilateralPlaneApproximationPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem FourPointViolation.realizableByFlat {O : GrowthClass} (h : FourPointViolation O) : RealizableByFlat O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_geodesic_embedding_of hF
  by_cases hn : FourPointGeometry.FullGeodesicSlope G
  · simp only [TensorValuation.comap_d] at hlt
    exact absurd (hn.four_point_inequality (i 0) (i 1) (i 2) (i 3)) (not_le.2 hlt)
  · exact FourPointGeometry.realizable_by_flat_of_not_full_slope hn hG

noncomputable def referencePoint (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem referencePoint_injective : Function.Injective referencePoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [referencePoint]

private theorem referencePoint_norm_bounds (l : Fin 2 × Bool) : 1 < ‖referencePoint l‖ ∧ ‖referencePoint l‖ ≤ 11 := by
  revert l
  simp only [Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  norm_num [referencePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.lt_sqrt, Real.sqrt_le_left]

private theorem dist_sq_referencePoint_cross (b c : Bool) :
    dist (referencePoint (1, b)) (referencePoint (0, c)) ^ 2 = 128 := by
  cases b <;> cases c <;>
    norm_num [referencePoint, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sq_sqrt]

private theorem referencePoint_translate_triangle (i : Fin 3) :
    referencePoint (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
      (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [referencePoint]

private theorem exists_flat_of_opposite_dist_bound {Λ Q : Type} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ)
    (he : ∀ l, pos (e l) = referencePoint l) (G : GeodesicValuation Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hDeltaSqBound : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) →
      G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.AsympMonotone O → F'.AsympMonotone O) ∧ F'.PositivelyHomogeneous ∧ ∀ (x : LabeledTensor Λ) (N : ℝ), x.supportLogLe N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : e.Injective := fun l l' h =>
    referencePoint_injective (by simpa only [he] using congrArg pos h)
  have hsq : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_sq_referencePoint_cross b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.d_nonneg _ _) (hd _ _ fun i d h => ?_) 2
    cases hinj (Prod.mk.inj h).1
    cases hinj (Prod.mk.inj h).2
  rw [Fin.sum_univ_two, G.d_comm (ι (e (0, true)))] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hTriangleApprox, hTriangleError⟩ := FourPointGeometry.exists_approx_right_triangle G _ _ _ _ hδ hδ1
    (hsq true false) (hsq true true) (hsq false false) (hsq false true) hs
  obtain ⟨F', hFlatDist, hFPrimeSpec3, hF'⟩ :=
    G.exists_flat_of_geodesic_deriv _ _ _ r θ hr hθ hab hq hTriangleApprox _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hFPrimeSpec3, hFlatDist, fun x N hN hx => ?_⟩
  choose l hlPos3 hSumWeightsEqOne hLogHeight2 using fun v => FourPointGeometry.exists_triangle_weights_of_norm_le_one (pos (x.y v)) (hx v)
  have hYNeE : ∀ v i c, x.y v ≠ e (i, c) := fun v i c h => by
    have := hx v
    rw [h, he] at this
    linarith [(referencePoint_norm_bounds (i, c)).1]
  refine (F'.val_le_of_close (x := { x with y := _ }) (r := 17 * δ) hN (pos ∘ x.y) (by linarith)
    fun v => ?_).trans
    ((add_le_add (hF' { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hlPos3 v, hSumWeightsEqOne v⟩) fun v => ?_)
      le_rfl).trans_eq (by ring))
  · simp only [F'.distEq, Function.comp_apply, eq_sub_of_add_eq (hLogHeight2 v).symm, dist_sub_right]
    exact FourPointGeometry.dist_weighted_sums_le (hlPos3 v) (hSumWeightsEqOne v) hTriangleError
  · refine (FourPointGeometry.weighted_sq_dist_difference_le (hlPos3 v) (hSumWeightsEqOne v) hTriangleError (R := 1 + 11) (fun i => G.d_nonneg _ _)
      (fun i => ?_) (fun i => ?_)).trans (by linarith)
    all_goals rw [hLogHeight2 v, ← referencePoint_translate_triangle i, dist_add_right]
    · rw [← he]
      fin_cases i <;> exact hd _ _ fun j c h => hYNeE v j c (Prod.mk.inj h).1
    · exact (dist_le_norm_add_norm _ _).trans (add_le_add (hx v) (referencePoint_norm_bounds _).2)

theorem exists_gap_for_flat_approximation (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane)
    (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = referencePoint l) → ∀ (O : GrowthClass) (G : TensorValuation Λ), G.AsympMonotone O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.AsympMonotone O ∧ F'.PositivelyHomogeneous ∧ ∀ (x : LabeledTensor Λ) (N : ℝ), x.supportLogLe N →
        (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hDeltaPos, hδ1, hDeltaLeKappaDiv, hDeltaSqBound⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨_, by positivity, min_le_left _ (min (κ / 34) ((κ / 2) ^ 2 / 816)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_geodesic_embedding_of hG
  obtain ⟨F', hFPrimeSpec3, hFlatDist, hF'⟩ := exists_flat_of_opposite_dist_bound pos e he G' ι hDeltaPos hδ1 (by positivity : 0 ≤ κ / 2)
    (by linarith) (by simpa only [TensorValuation.comap_d] using hd) (by simpa only [TensorValuation.comap_d] using hs)
  refine ⟨F', hFPrimeSpec3 O hG', hFlatDist, fun x N hN hx => (hF' x N hN hx).trans ?_⟩
  obtain ⟨A, -, hA⟩ := hN
  have hNNonneg : 0 ≤ N := (sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA
  change _ ≤ G'.val { x with y := ι ∘ x.y } + κ * N
  nlinarith [mul_le_mul_of_nonneg_right hDeltaLeKappaDiv hNNonneg]

end AuxiliaryTheory
