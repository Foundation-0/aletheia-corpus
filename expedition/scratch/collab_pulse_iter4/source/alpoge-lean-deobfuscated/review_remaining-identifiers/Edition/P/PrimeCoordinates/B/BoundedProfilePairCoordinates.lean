/- Reading edition
Defines pair coordinates built from weighted bounded profiles and proves additivity,
scaling and symmetry. It also expresses their squared distances as halved L² integrals and
derives continuity and equality criteria.
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
public import P.PrimeCoordinates.P.ProjectiveLineCompatibilityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair ProjectivePoints
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem GaloisWeightFamily.profile_mem_lp_two (γ : GaloisWeightFamily (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ => by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
theorem EquivariantFiltrationPair.Compatible3.dist_coordinate_sq_eq_half {X Y : EquivariantFiltrationPair a} (h : Compatible3 X Y) (s) :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [dist_sq_eq_norm_sq_sub_inner, norm_coordinate_sq_eq_half, h.gram_coordinate_same]; ring

namespace ProfileRealization
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a}
  (B : ProfileRealization X)
def profilePair (γ γ' : GaloisWeightFamily (p := p)) (s t : OnePoint (ZMod p)) : M.F :=
  (B.weight3 γ).coordinateSetoid s ⊞₂ (B.weight3 γ').coordinateSetoid t
variable {s t u : OnePoint (ZMod p)}
theorem coordinate_weight_add (γ δ : GaloisWeightFamily) (s) :
    (B.weight3 (γ.add δ)).coordinateSetoid s = (B.weight3 γ).coordinateSetoid s ⊞₂ (B.weight3 δ).coordinateSetoid s :=
  (B.add γ δ (γ.add δ) fun _ => rfl).coordinateSetoid s
theorem smul_projective_coordinate (c : ℝ≥0) (γ : GaloisWeightFamily) (s) : (B.weight3 (γ.smul c)).coordinateSetoid s = c • (B.weight3 γ).coordinateSetoid s :=
  ((B.smul c γ (γ.smul c) fun _ => rfl).coordinateSetoid s).trans (EquivariantFiltrationPair.smul_projective_coordinate c _ s)
theorem profile_pair_zero_right (γ : GaloisWeightFamily) (s t) : B.profilePair γ (.const 0) s t = (B.weight3 γ).coordinateSetoid s := by
  simp only [profilePair, (B.realize_const_eqv_smul 0).coordinateSetoid t, EquivariantFiltrationPair.smul_projective_coordinate, MetricCone.zero_smul2, box_zero]
theorem profile_pair_swap (γ γ' : GaloisWeightFamily) (s t) : B.profilePair γ' γ s t = B.profilePair γ γ' t s := box_comm _ _
theorem profile_pair_smul (c : ℝ≥0) (γ γ' : GaloisWeightFamily) (s t) :
    B.profilePair (γ.smul c) (γ'.smul c) s t = c • B.profilePair γ γ' s t := by
  simp only [profilePair, smul_projective_coordinate, smul_box]
theorem profile_pair_add (h : s ≠ t) (γ γ' δ δ' : GaloisWeightFamily) :
    B.profilePair (γ.add δ) (γ'.add δ') s t = B.profilePair γ γ' s t ⊞₂ B.profilePair δ δ' s t := by
  have c := B.realizations_compatible
  simp only [profilePair, coordinate_weight_add]
  exact Orthogonal2.box_box_comm2 ((B.weight3 δ).opposite_projective_midpoints h) ((B.weight3 δ').opposite_projective_midpoints h.symm) (orthogonal_of_distinct_coordinates (c γ δ) h)
    (orthogonal_projective_pair_right (c γ' δ) h) (orthogonal_projective_pair_right (c γ δ') h.symm) (orthogonal_of_distinct_coordinates (c γ' δ') h.symm)
    (orthogonal_projective_pair_right (c δ δ') h.symm)
private theorem profile_pair_cancel_second (h : s ≠ t) (γ γ' δ' : GaloisWeightFamily) :
    B.profilePair γ γ' s t ⊞₂ ((B.weight3 δ').coordinateSetoid s ⊞₂ (B.weight3 γ').coordinateSetoid s) = (B.weight3 (γ.add δ')).coordinateSetoid s := by
  have c := B.realizations_compatible
  rw [coordinate_weight_add, profilePair]
  exact Orthogonal2.box_box_cancel_opposite ((B.weight3 γ').opposite_projective_midpoints h.symm) (orthogonal_projective_pair_right (c γ γ') h.symm)
    (orthogonal_projective_pair_right (c δ' γ') h.symm)
theorem dist_profile_pair_sq (h : s ≠ t) (γ γ' δ δ' : GaloisWeightFamily) : dist (B.profilePair γ γ' s t) (B.profilePair δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.weight3 (δ'.add γ')
  have hNProp := N.opposite_projective_midpoints h
  have par : ∀ η η', Orthogonal2 (N.coordinateSetoid s) (N.coordinateSetoid t) (B.profilePair η η' s t) := fun η η' =>
    Orthogonal2.box hNProp (orthogonal_of_distinct_coordinates (B.realizations_compatible _ _) h) (orthogonal_projective_pair_right (B.realizations_compatible _ _) h)
  have e := Orthogonal2.dist_box_eq_of_compatible hNProp (par γ γ') (par δ δ')
  rw [coordinate_weight_add, B.profile_pair_cancel_second h, box_comm ((B.weight3 δ').coordinateSetoid s), B.profile_pair_cancel_second h] at e
  rw [← e, (B.realizations_compatible _ _).dist_coordinate_sq_eq_half, (B.dist_sq_eq_integral_shiftOverlap _ _).1]
  congr 2 with μ
  simp only [GaloisWeightFamily.add, NNReal.coe_add]
  ring
theorem dist_profile_pair_lt_of_integral_lt (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ' : GaloisWeightFamily} {ε : ℝ} (hε : 0 < ε)
    (controlled_approx_of_same_point : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.profilePair γ γ' s t) (B.profilePair δ δ' s t) < ε := by
  have int := (((γ.profile_mem_lp_two hm).sub (γ'.profile_mem_lp_two hm)).sub ((δ.profile_mem_lp_two hm).sub (δ'.profile_mem_lp_two hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.dist_profile_pair_sq h]; linarith [sq_nonneg ε])
theorem profile_pair_eq_of_cross_add_eq (h : s ≠ t) {γ γ' δ δ' : GaloisWeightFamily} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.profilePair γ γ' s t = B.profilePair δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.dist_profile_pair_sq h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ => ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
theorem profile_pair_add_distinct_seconds (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (γ γ' : GaloisWeightFamily) :
    B.profilePair γ γ' s t ⊞₂ B.profilePair γ γ' s u = (2 : ℝ≥0) • (B.weight3 (γ.weightTruncatedSub γ')).coordinateSetoid s := by
  set P := B.weight3 (γ.weightTruncatedSub γ')
  set N := B.weight3 (γ'.weightTruncatedSub γ)
  have e : ∀ μ, γ.1 μ + (γ'.weightTruncatedSub γ).1 μ = (γ.weightTruncatedSub γ').1 μ + γ'.1 μ := fun μ =>
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have hPairingZero : pairing4 P N = 0 := by
    rw [B.inner_eq_integral_mul]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : Orthogonal2 (N.coordinateSetoid t) (N.coordinateSetoid u) (P.coordinateSetoid s) := by
    show pairing2 _ _ + pairing2 _ _ = 0
    rw [(B.realizations_compatible _ _).gram_coordinate_eq_zero hPairingZero, (B.realizations_compatible _ _).gram_coordinate_eq_zero hPairingZero, add_zero]
  rw [B.profile_pair_eq_of_cross_add_eq hst e, B.profile_pair_eq_of_cross_add_eq hsu e, profilePair, profilePair,
    Orthogonal2.box_box_cancel_opposite (N.opposite_projective_midpoints htu) par par, ← one_add_one_eq_two, ← smul_box_smul_same,
    _root_.one_smul]
end ProfileRealization

end AuxiliaryTheory.PrimeCoordinates
