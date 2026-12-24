/- Reading edition
Compares equivariant filtration pairs at the p+1 points of the projective line over ZMod
p, showing step norms and Gram values agree and deriving one-sided inequalities from
extremality witnesses.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremalityPart2
import P.PrimeCoordinates.S.SharpDisplacementWitnessBounds
import P.PrimeCoordinates.P.ProjectiveLineCompatibilityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X P L : EquivariantFiltrationPair a}
private abbrev primeFieldProjectivePoints2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (embed2 p)
private abbrev projectiveCoordinate (X : EquivariantFiltrationPair a) (v : OnePoint K) : M.F := X.coordinateSetoid (Function.invFun (embed2 p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem mem_primeFieldProjectiveImage (s : OnePoint (ZMod p)) : embed2 p s ∈ primeFieldProjectivePoints2 K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem card_prime_field_projective_points_real : ((primeFieldProjectivePoints2 K p).card : ℝ) = p + 1 := by
  simp only [primeFieldProjectivePoints2, card_projective_image, Nat.cast_add, Nat.cast_one]
private theorem norm_shiftedStep_eq_norm_infty (X : EquivariantFiltrationPair a) :
    ∀ v ∈ primeFieldProjectivePoints2 K p, norm2 (projectiveCoordinate X v) = norm2 (X.coordinateSetoid OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [projectiveCoordinate, invFun_projective_embedding]; exact EquivariantFiltrationPair.norm_coordinate_eq X s _
private theorem gram_shiftedStep_eq_half_pairing (h : Compatible3 L X) :
    ∀ v ∈ primeFieldProjectivePoints2 K p, pairing2 (projectiveCoordinate L v) (projectiveCoordinate X v) = pairing4 L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [projectiveCoordinate, invFun_projective_embedding]; exact h.gram_coordinate_same s
end
private theorem S_eq_norm_projectiveLimit (X : EquivariantFiltrationPair a) : X.S = norm2 (projectiveLimit p (primeFieldProjectivePoints2 K p) (projectiveCoordinate X)) := by
  rw [EquivariantFiltrationPair.S_eq_projectiveStarNorm, projectiveStarNorm_eq_norm]
private theorem exists_witness_at_infinity_norm (h : L.IsExtremal) :
    ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness (primeFieldProjectivePoints2 K p) (projectiveCoordinate L) (norm2 (L.coordinateSetoid OnePoint.infty)) w := by
  refine EqualNormOppositeFamily.exists_witness_of_norm_ge ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, norm_shiftedStep_eq_norm_infty L⟩
    (by simp only [primeFieldProjectivePoints2, card_projective_image]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [projectiveCoordinate, invFun_projective_embedding]
    exact L.opposite_projective_midpoints (ne_of_apply_ne _ hst)
  · rw [card_prime_field_projective_points_real, ← S_eq_norm_projectiveLimit, (extremal_iff_S_eq L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
private theorem exists_sharp_displacement (h : IsExtremalWitness X P) : ∃ (d : ℝ) (φ : FrobeniusProjectiveFiltration p M),
    SharpDisplacementWitness (primeFieldProjectivePoints2 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • projectiveCoordinate P v) (projectiveCoordinate X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.coordinateSetoid OnePoint.infty =
      (2 : ℝ≥0) • P.coordinateSetoid OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, exists_sharpDisplacementWitness (Finset.card_pos.2 ⟨_, mem_primeFieldProjectiveImage OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.coordinateSetoid OnePoint.infty) (X.coordinateSetoid OnePoint.infty)) ?_⟩
  · simp only [projectiveCoordinate, ← smul_projective_coordinate]
    exact (S_eq_norm_projectiveLimit _).symm.trans (h.hPreservesExtremal2.S_rescaled_eq_zero hM)
  · simp only [projectiveCoordinate, invFun_projective_embedding, ← smul_projective_coordinate]
    exact EquivariantFiltrationPair.dist_coordinate_eq _ _ _ _
  · rw [← S_eq_norm_projectiveLimit, h.eq, scaledInftyDist, ← e, MetricCone.dist_smul_smul, card_prime_field_projective_points_real, dist_comm]
    push_cast
    ring
theorem neg_gram_box_le_of_extremal (h : IsExtremalWitness X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -pairing2 (X.coordinateSetoid u) (P.coordinateSetoid s ⊞₂ X.coordinateSetoid t) ≤ (pairing4 P X - pairing4 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_sharp_displacement hM h
  obtain ⟨w, hw⟩ := exists_witness_at_infinity_norm h.hPreservesExtremal2
  have key := hφ.model_integral_le_pow hw (norm_shiftedStep_eq_norm_infty P)
    (fun v hWitness => by rw [norm_shiftedStep_eq_norm_infty X v hWitness]) (gram_shiftedStep_eq_half_pairing h.compat.symm)
    (by rw [card_prime_field_projective_points_real]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (mem_primeFieldProjectiveImage s) (mem_primeFieldProjectiveImage t) (mem_primeFieldProjectiveImage u) ((embed2 p).injective.ne hst)
  simp only [projectiveCoordinate, invFun_projective_embedding] at key
  linarith [EquivariantFiltrationPair.norm_coordinate_sq_eq_half X OnePoint.infty, inner_self (X.f 0)]
theorem neg_gram_box_le_of_scaled_extremal (h : IsExtremalWitness X ((p : ℝ≥0) • L)) (hc : Compatible3 L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -pairing2 (L.coordinateSetoid u) (X.coordinateSetoid s ⊞₂ L.coordinateSetoid t) ≤ (pairing4 X L - pairing4 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_sharp_displacement hM h
  obtain ⟨w, hw⟩ := exists_witness_at_infinity_norm ((extremal_smul_p_iff hM).1 h.hPreservesExtremal2)
  simp only [projectiveCoordinate, smul_projective_coordinate, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.model_integral_pos hw (norm_shiftedStep_eq_norm_infty L) (fun v hWitness => by rw [norm_shiftedStep_eq_norm_infty X v hWitness]) (gram_shiftedStep_eq_half_pairing hc)
    (by rw [card_prime_field_projective_points_real]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (mem_primeFieldProjectiveImage s) (mem_primeFieldProjectiveImage t) (mem_primeFieldProjectiveImage u) ((embed2 p).injective.ne hst)
  simp only [projectiveCoordinate, invFun_projective_embedding] at key
  linarith [EquivariantFiltrationPair.norm_coordinate_sq_eq_half L OnePoint.infty, inner_self (L.f 0), inner_comm (X.f 0) (L.f 0)]

end AuxiliaryTheory.PrimeCoordinates.ProjectivePoints
