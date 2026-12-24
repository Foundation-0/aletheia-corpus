/- Reading edition
Computes projective point and hyperplane Gram pairings for admissible γ. For γ =
I.indicator Real.toNNReal and y with nonnegative projective Gram pairings on N, midpoint
triple extension splits fibreInterp of ω • point ⊞₂ y via V and uniformLimitSlopeMap.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
public import P.Auxiliary.O.OrthogonalFamiliesAndFlatSubcones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

section Curves2
variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
@[simp] theorem invFun_projective_embedding (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v
theorem projective_op_congr (h : ∀ v ∈ N, z v = z' v) : fibreInterp p N z s = fibreInterp p N z' s :=
  supportFiberLimit_congr p _ _ _ _ (Finset.forall_mem_map.2 fun v hWitness => by simpa using h v hWitness)
theorem dist_projective_op_le_sum : dist (fibreInterp p N z s) (fibreInterp p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (dist_supportFiberLimit_le p _ _ _ _).trans_eq (by simp)
theorem fibreInterp_zero : fibreInterp p N (fun _ => (0 : M.F)) s = 0 := supportFiberLimit_zero p _ _
theorem norm_fibreInterp_independent (s') : norm2 (fibreInterp p N z s) = norm2 (fibreInterp p N z s') := norm_supportFiberLimit_indep p _ _ _ _
variable {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, PairingSumZero n n' (z v))
include hn hk
theorem orthogonal_projective_op : PairingSumZero n n' (fibreInterp p N z s) :=
  (hn.compatible_iff_inner_add_eq_zero _).1 (support_fiber_cancels_on_steps p _ _ _ hn (Finset.forall_mem_map.2 fun v hWitness => by
    simpa using (hn.compatible_iff_inner_add_eq_zero _).2 (hk v hWitness)))
theorem projective_op_box_smul (c : ℝ≥0) : fibreInterp p N (fun v => z v ⊞₂ c • n) s = fibreInterp p N z s ⊞₂ (N.card * c) • n := by
  have := support_fiber_add_smul p (N.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) hn
    (Finset.forall_mem_map.2 fun v hWitness => by simpa using (hn.compatible_iff_inner_add_eq_zero _).2 (hk v hWitness)) fun _ => c
  simpa [fibreInterp] using this
end Curves2

section lineFamilyEstimates
variable {s t : OnePoint (ZMod p)}
theorem projectiveForm_vector_eq_zero (s : OnePoint (ZMod p)) : projectiveForm2 s (projectiveVector s) = 0 := projectiveForm_vector_eq_zero_iff.2 rfl
theorem projectiveForm_vector_ne_zero (h : s ≠ t) : projectiveForm2 s (projectiveVector t) ≠ 0 := mt projectiveForm_vector_eq_zero_iff.1 h
theorem projectiveVectors_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveVector s, projectiveVector t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (projectiveForm2 s) e
    have h₂ := congrArg (projectiveForm2 t) e
    simp only [map_add, _root_.map_smul, projectiveForm_vector_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (projectiveForm_vector_ne_zero h.symm), (mul_eq_zero.1 h₁).resolve_right (projectiveForm_vector_ne_zero h)⟩
theorem projectiveForms_independent (h : s ≠ t) : LinearIndependent (ZMod p) ![projectiveForm2 s, projectiveForm2 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (projectiveVector s)
    have h₂ := LinearMap.congr_fun e (projectiveVector t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, projectiveForm_vector_eq_zero, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (projectiveForm_vector_ne_zero h), (mul_eq_zero.1 h₁).resolve_right (projectiveForm_vector_ne_zero h.symm)⟩
end lineFamilyEstimates

variable (B : TransportedFamily p M)
abbrev projectivePoint (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (projectiveVector s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (projectiveForm2 s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (coordForm2 p 0) ⊞₂ B.H γ (coordForm2 p 1)
def pointHyperplaneMidpoint (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (projectivePoint B γ s ⊞₂ hyp B γ s)
abbrev transferFiltration (x : B.M₀.F) : M.F := FiniteRankModel.mapFiltration B.φ (B.size2 Unit) x
include B in
theorem mass_eq_one : M.mass2 = 1 := by
  rw [← B.mass, FiniteRankModel.mass2, FiniteRankModel.mass2, ← B.size2 Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem F_eq_map_weight (d) : B.F γ d = transferFiltration B ((B.B.realize ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem H_eq_map_weight (φ) : B.H γ φ = transferFiltration B ((B.B.realize ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem V_eq_map_weight : V B γ = transferFiltration B (B.B.realize ⟨γ, hγ⟩).V := by rw [V, F_eq_map_weight B hγ, F_eq_map_weight B hγ, ← isoTransfer_add]; rfl
theorem V_prime_eq_map_weight : V' B γ = transferFiltration B (B.B.realize ⟨γ, hγ⟩).V' := by rw [V', H_eq_map_weight B hγ, H_eq_map_weight B hγ, ← isoTransfer_add]; rfl
theorem midpoint_eq_of_admissible (s) : pointHyperplaneMidpoint B γ s = transferFiltration B ((B.B.realize ⟨γ, hγ⟩).projectiveHalfBoxSum s) := by
  rw [pointHyperplaneMidpoint, projectivePoint, hyp, F_eq_map_weight B hγ, H_eq_map_weight B hγ, ← isoTransfer_add, ← isoTransfer_smul]; rfl
theorem opposite_V : Filtration2.IsOpposite (V B γ) (V' B γ) := by
  rw [V_eq_map_weight B hγ, V_prime_eq_map_weight B hγ]
  exact (mapFiltration_isOpposite_iff _ _).2 (EquivariantFiltrationPair.opposite_V _)
theorem opposite_projective_midpoints2 (h : s ≠ t) : Filtration2.IsOpposite (pointHyperplaneMidpoint B γ s) (pointHyperplaneMidpoint B γ t) := by
  rw [midpoint_eq_of_admissible B hγ, midpoint_eq_of_admissible B hγ]
  exact (mapFiltration_isOpposite_iff _ _).2 (EquivariantFiltrationPair.opposite_projective_midpoints _ h)
theorem midpoint_box_half_plane (s) : pointHyperplaneMidpoint B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = projectivePoint B γ s ∧
    pointHyperplaneMidpoint B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [midpoint_eq_of_admissible B hγ, V_eq_map_weight B hγ, V_prime_eq_map_weight B hγ, projectivePoint, hyp, F_eq_map_weight B hγ, H_eq_map_weight B hγ, ← isoTransfer_smul, ← isoTransfer_smul, ← isoTransfer_add,
    ← isoTransfer_add, (EquivariantFiltrationPair.midpoint_box_half_plane _ s).1, (EquivariantFiltrationPair.midpoint_box_half_plane _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem orthogonal_plane_pair (s) : PairingSumZero (V B γ) (V' B γ) (pointHyperplaneMidpoint B γ' s) ∧ PairingSumZero (V B γ) (V' B γ) (projectivePoint B γ' s) ∧
    PairingSumZero (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.realizations_compatible ⟨γ', hγ'⟩ ⟨γ, hγ⟩).cancels_plane_projective_values s
  simp only [PairingSumZero, ← (opposite_V B hγ).compatible_iff_inner_add_eq_zero]
  rw [V_eq_map_weight B hγ, V_prime_eq_map_weight B hγ, midpoint_eq_of_admissible B hγ', projectivePoint, hyp, F_eq_map_weight B hγ', H_eq_map_weight B hγ']
  exact ⟨(mapFiltration_cancelsOnSteps_iff _ _).2 h.1, (mapFiltration_cancelsOnSteps_iff _ _).2 h.2.1, (mapFiltration_cancelsOnSteps_iff _ _).2 h.2.2⟩
theorem plane_pair_eq_projective_sums (h : s ≠ t) : V B γ = projectivePoint B γ s ⊞₂ projectivePoint B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := opposite_V B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (box_comm _ _).trans o
  have hSumZero : pointHyperplaneMidpoint B γ s ⊞₂ pointHyperplaneMidpoint B γ t = 0 := opposite_projective_midpoints2 B hγ h
  have hPairS := (orthogonal_plane_pair B hγ hγ s).1
  have kt := (orthogonal_plane_pair B hγ hγ t).1
  rw [← (midpoint_box_half_plane B hγ s).1, ← (midpoint_box_half_plane B hγ t).1, ← (midpoint_box_half_plane B hγ s).2, ← (midpoint_box_half_plane B hγ t).2,
    box_translates_of_additivity _ _ _ (PairingSumZero.inner_box_of_compatible o hPairS kt), box_translates_of_additivity _ _ _ (PairingSumZero.inner_box_of_compatible o' hPairS.symm kt.symm), hSumZero]
  norm_num

section Products
open Classical
include hγ'
theorem gram_point_point (s t) :
    pairing2 (projectivePoint B γ s) (projectivePoint B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.gram_F_F_same hγ hγ' (projectiveVector_ne_zero s), B.gram_F_F_indep hγ hγ' (projectiveVectors_independent h)]
theorem gram_point_hyp (s t) :
    pairing2 (projectivePoint B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.gram_F_H_of_eq_zero hγ hγ' (admissible_projectiveForm t) (projectiveVector_ne_zero s) (projectiveForm_vector_eq_zero_iff.2 h.symm),
    B.gram_F_H_of_ne_zero hγ hγ' (admissible_projectiveForm t) (projectiveForm_vector_ne_zero (Ne.symm h))]
theorem gram_hyp_hyp (s t) :
    pairing2 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.gram_H_H_same hγ hγ' (admissible_projectiveForm s),
    B.gram_H_H_indep hγ hγ' (admissible_projectiveForm s) (admissible_projectiveForm t) (projectiveForms_independent h)]
theorem projective_grams_zero_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : pairing2 (projectivePoint B γ s) (projectivePoint B γ' t) = 0 ∧
    pairing2 (projectivePoint B γ s) (hyp B γ' t) = 0 ∧ pairing2 (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [gram_point_point B hγ hγ', gram_point_hyp B hγ hγ', gram_hyp_hyp B hγ hγ', this]
end Products

omit hγ in
def HasNonnegProjectiveGrams (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ pairing2 y (projectivePoint B γ s) ∧ 0 ≤ pairing2 y (hyp B γ s)
variable {B} {y y' : M.F}
theorem nonneg_grams_of_cancelled (h : B.isCancelledAll y) : HasNonnegProjectiveGrams B γ y := fun s =>
  ⟨((h.pairings_eq_zero_and_cancels hγ).1 _ (projectiveVector_ne_zero s)).ge, ((h.pairings_eq_zero_and_cancels hγ).2.1 _ (admissible_projectiveForm s)).ge⟩
include hγ' in
theorem nonneg_grams_point_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : HasNonnegProjectiveGrams B γ' (projectivePoint B γ s) := fun t =>
  ⟨(projective_grams_zero_of_disjoint B hγ hγ' h0 s t).1.ge, (projective_grams_zero_of_disjoint B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem HasNonnegProjectiveGrams.box (h : HasNonnegProjectiveGrams B γ y) (h' : HasNonnegProjectiveGrams B γ y') : HasNonnegProjectiveGrams B γ (y ⊞₂ y') := fun s => by
  simp only [inner_comm (y ⊞₂ y')]
  exact ⟨gram_box_nonneg (inner_comm y _ ▸ (h s).1) (inner_comm y' _ ▸ (h' s).1),
    gram_box_nonneg (inner_comm y _ ▸ (h s).2) (inner_comm y' _ ▸ (h' s).2)⟩
theorem HasNonnegProjectiveGrams.orthogonal_plane_pair (h : HasNonnegProjectiveGrams B γ y) : PairingSumZero (V B γ) (V' B γ) y := by
  have pair := plane_pair_eq_projective_sums B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine orthogonal_of_nonneg (opposite_V B hγ) ?_ ?_
  · rw [pair.1]; exact gram_box_nonneg (h _).1 (h _).1
  · rw [pair.2]; exact gram_box_nonneg (h _).2 (h _).2
theorem HasNonnegProjectiveGrams.orthogonal_point_hyp (h : HasNonnegProjectiveGrams B γ y) (hst : t ≠ s) : PairingSumZero (projectivePoint B γ s) (hyp B γ t) y :=
  orthogonal_of_nonneg (B.opposite_of_admissible_form hγ (admissible_projectiveForm t) (projectiveForm_vector_ne_zero hst)) (h s).1 (h t).2
theorem HasNonnegProjectiveGrams.cancels_projective_midpoints (h : HasNonnegProjectiveGrams B γ y) (hst : s ≠ t) : Filtration2.CancelsOnSteps (pointHyperplaneMidpoint B γ s) (pointHyperplaneMidpoint B γ t) y := by
  have pos : ∀ u, 0 ≤ pairing2 y (pointHyperplaneMidpoint B γ u) := fun u => by
    rw [pointHyperplaneMidpoint, inner_smul_right2]
    exact mul_nonneg (NNReal.coe_nonneg _) (gram_box_nonneg (h u).1 (h u).2)
  exact ((opposite_projective_midpoints2 B hγ hst).compatible_iff_inner_add_eq_zero y).2 (orthogonal_of_nonneg (opposite_projective_midpoints2 B hγ hst) (pos s) (pos t))

theorem indicator_midpoint_triple_extension {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    IsProjectiveTripleExtension p fun v => pointHyperplaneMidpoint B γ (Function.invFun (embed2 p) v) where
  pairwise_opposite s s' h := by simpa only [invFun_projective_embedding] using opposite_projective_midpoints2 B hγ h
  supportFiberLimit_eq s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.indicator_profile I ⟨γ, hγ⟩ (congrFun hI)).supportFiberLimit_eq_coordinate_of_card_three B.mass T card s
    simp only [invFun_projective_embedding, midpoint_eq_of_admissible B hγ]
    rw [supportFiberLimit_map, ← three]
    congr 2
    ext v
    simp [T, embed2]
theorem HasNonnegProjectiveGrams.cancelsOnTriple_midpoints (h : HasNonnegProjectiveGrams B γ y) : cancelsOnTriple (fun v => pointHyperplaneMidpoint B γ (Function.invFun (embed2 p) v)) y := by
  have h₀ : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = embed2 p (0 : ZMod p) := by simp [embed2]
  have h₁ : ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = embed2 p (1 : ZMod p) := by simp [embed2]
  have h₂ : (OnePoint.infty : OnePoint (PrimeFieldClosure p)) = embed2 p OnePoint.infty := by simp [embed2]
  simp only [cancelsOnTriple, h₀, h₁]
  rw [h₂]
  simp only [invFun_projective_embedding]
  exact ⟨h.cancels_projective_midpoints hγ (by simp), h.cancels_projective_midpoints hγ (by simp), h.cancels_projective_midpoints hγ (by simp)⟩

omit hγ in
theorem box_smul_swap_of_orthogonal {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hy : PairingSumZero n n' y) (hy' : PairingSumZero n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [box_comm _ y', box_comm y y', PairingSumZero.box_assoc2 (smul_box_eq_zero hn c) (hy'.smul_left2 c) (hy.smul_left2 c)]

theorem fibreInterp_scaled_indicator_add {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, HasNonnegProjectiveGrams B γ (y v)) (s) :
    fibreInterp p N (fun v => ω • projectivePoint B γ v ⊞₂ y v) s =
      ((N.card * ω - uniformLimitDensity N ω) / 2) • V B γ ⊞₂ uniformLimitDensity N ω • projectivePoint B γ (uniformLimitSlopeMap N ω s) ⊞₂ fibreInterp p N y s := by
  have o := opposite_V B hγ
  have hPairAll := fun v => (orthogonal_plane_pair B hγ hγ v).1
  have hPairMem := fun v hWitness => (hy v hWitness).orthogonal_plane_pair hγ
  have split : ∀ (c : ℝ≥0) v, c • projectivePoint B γ v = c • pointHyperplaneMidpoint B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (midpoint_box_half_plane B hγ v).1, smul_box, ← mul_smul, mul_one_div]
  have hSplitEq : ∀ v ∈ N, ω • projectivePoint B γ v ⊞₂ y v = ω • pointHyperplaneMidpoint B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v hWitness => by
    rw [split, box_smul_swap_of_orthogonal o ((hPairAll v).smul ω) (hPairMem v hWitness)]
  have S : fibreInterp p N (fun v => ω • pointHyperplaneMidpoint B γ v ⊞₂ y v) s = uniformLimitDensity N ω • pointHyperplaneMidpoint B γ (uniformLimitSlopeMap N ω s) ⊞₂ fibreInterp p N y s := by
    have := support_fiber_limit_weighted_add p (mass_eq_one B) (indicator_midpoint_triple_extension hγ hI) N (fun v => y (Function.invFun (embed2 p) v))
      (fun v hWitness => by simpa using (hy v hWitness).cancelsOnTriple_midpoints hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [invFun_projective_embedding, fibreInterp] using this
  have weights : uniformLimitDensity N ω / 2 + (N.card * ω - uniformLimitDensity N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using limitDensity_le_sum N fun _ => ω), mul_div_assoc]
  rw [projective_op_congr N s hSplitEq, projective_op_box_smul N s o fun v hWitness => PairingSumZero.box o ((hPairAll v).smul ω) (hPairMem v hWitness), S,
    ← box_smul_swap_of_orthogonal o ((hPairAll _).smul _) (orthogonal_projective_op N s o hPairMem), split, box_comm (_ • V B γ), box_smul_assoc, weights]

end AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
