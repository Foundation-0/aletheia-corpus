/- Reading edition
Relates real points, complexification and the complex adjoint. Computes projectors on
eigenvectors and proves positivity and idempotence. Shows that the Cayley transform chart
has residue coordinates and open domain.
-/

import P.PureShimura.C.CayleyParametrizationOfPeriodOrbit
import P.PureShimura.E.ExponentialAdjointAutomorphisms
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.P.PeriodDomainChartSpecifications
import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : Datum2} {y y' b v : Vec2 D.n ℝ} {w ξ : Vec2 D.n ℂ}

def complexifyLinear (n : ℕ) : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem complexify_eq_linear (x : Vec2 n ℝ) : permutationTags x = complexifyLinear n x := rfl
theorem complexAdjoint_complexify (x z : Vec2 D.n ℝ) : D.complexAdjoint x *ᵥ permutationTags z = permutationTags (ad D.L ℝ x *ᵥ z) := by rw [Datum2.complexAdjoint, ad_complexify, complexify_mulVec2]
theorem mem_periods_of_mem_domain (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem component_eq_domain (h : y ∈ D.X) : hermitianDomain2 D.L y = D.X := (connectedComponentIn_eq h).symm
theorem mem_pp_iff_anti_fixed (h : y ∈ periodPoints2 D.L) : b ∈ D.pp y ↔ weightAt D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ isOdd_ad_self h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, isOdd_iff_ad_sq.1 p, neg_neg]⟩⟩
theorem mem_lie_pp_iff : b ∈ Lie.pp D.L y ↔ weightAt D.L y b := by
  rw [isOdd_iff_ad_sq, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem lie_ball_eq_shifted (h : y ∈ periodPoints2 D.L) : Lie.boundedDomain D.L y = shiftedVertexProduct D.L y := Set.ext fun b => (and_congr_left' mem_lie_pp_iff).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le a m
        have := eigenvalue_pos_of_posDef_mul (a := 1 - a * a) (hodgeMetric_posDef2 h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        eigenvalue_pos_of_posDef_mul (hodgeMetric_posDef2 h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.norm_charpoly_root_le a m
        have := mul_pos (l a v k d) (l _ _ (p.norm_charpoly_root_le h k) fun q => d (by rw [← encoding_of_combined_input h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem projectors_on_eigenvector {s : ℂ} (e : D.complexAdjoint y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.bracket2 y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [Datum2.pm, Datum2.bracket2, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem projectors_on_I_eigen (e : D.complexAdjoint y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.bracket2 y *ᵥ w = w :=
  ⟨by rw [(projectors_on_eigenvector e).1, sub_self, mul_zero, zero_smul], by rw [(projectors_on_eigenvector e).2, I_mul_I]; module⟩
theorem lowerProj_on_negI_eigen (e : D.complexAdjoint y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(projectors_on_eigenvector e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem complexAdjoint_eigen_combo (p : weightAt D.L y v) : D.complexAdjoint y *ᵥ (permutationTags (ad D.L ℝ y *ᵥ v) + I • permutationTags v) = I • (permutationTags (ad D.L ℝ y *ᵥ v) + I • permutationTags v) := by
  rw [mulVec_add, mulVec_smul, complexAdjoint_complexify, complexAdjoint_complexify, isOdd_iff_ad_sq.1 p, smul_add, smul_smul, I_mul_I, complexify_eq_linear (-v), map_neg, complexify_eq_linear v]; module
theorem residue_eigen_negI (p : weightAt D.L y b) : D.complexAdjoint y *ᵥ Lie.residue_partition_sum_mem D.L y b = -I • Lie.residue_partition_sum_mem D.L y b := by
  rw [Lie.residue_partition_sum_mem, Lie.monoElt, mulVec_add, mulVec_smul, complexAdjoint_complexify, complexAdjoint_complexify, isOdd_iff_ad_sq.1 p, smul_add, smul_smul, neg_mul, I_mul_I, complexify_eq_linear (-b), map_neg,
    complexify_eq_linear b]
  module
theorem e2_mulVec_basepoint (e : D.complexAdjoint y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ permutationTags y = permutationTags y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ permutationTags y = I • ξ := by rw [ad_mul_vec_antisymm, show ad D.L ℂ (permutationTags y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [Datum2.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, ad_mulVec_self, one_mulVec]; simp
theorem anti_fixed_after_exp {Y : Vec2 D.n ℝ} (h : y ∈ periodPoints2 D.L) (p : weightAt D.L y Y) (q : weightAt D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    weightAt D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [isOdd_iff_ad_sq, ← k, ← (p.ex h).1.monoElt, ← (p.ex h).1.monoElt, isOdd_iff_ad_sq.1 q, mulVec_neg]
theorem cayley_shift_eigen (h : y ∈ periodPoints2 D.L) (m : b ∈ shiftedVertexProduct D.L y) : D.complexAdjoint (twistedBlock D.L y b) *ᵥ (permutationTags (twistedBlock D.L y b) - (permutationTags y + I • Lie.residue_partition_sum_mem D.L y b)) =
    I • (permutationTags (twistedBlock D.L y b) - (permutationTags y + I • Lie.residue_partition_sum_mem D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := cayley_eq_exp_ad h m
  have q := complexAdjoint_eigen_combo (anti_fixed_after_exp h p m.1 k)
  have r := congrArg (complexifyLinear _) ((cayley_eq_iff m).1 (rfl : twistedBlock D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(permutationTags (ad D.L ℝ (twistedBlock D.L y b) *ᵥ b) + I • permutationTags b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_mul_vec_antisymm b, map_sub, map_add, map_neg] at r
  simp only [Lie.residue_partition_sum_mem, Lie.monoElt, complexify_eq_linear]
  linear_combination (norm := module) r - I_mul_I • complexifyLinear _ (ad D.L ℝ y *ᵥ b)
theorem pos_coeff {M : SquareMatrix n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem proj_kill_of_posDef {Q G G' P : SquareMatrix n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : Vec2 n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem lowerProj_idempotent (h : y ∈ periodPoints2 D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.complexAdjoint y * D.complexAdjoint y ^ 2 = -D.complexAdjoint y := (pow_succ' _ 2).symm.trans (ad_complex_cube h)
  have a' : D.complexAdjoint y ^ 2 * D.complexAdjoint y = -D.complexAdjoint y := (pow_succ _ 2).symm.trans (ad_complex_cube h)
  have a2 : D.complexAdjoint y ^ 2 * D.complexAdjoint y ^ 2 = -D.complexAdjoint y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.complexAdjoint y
  simp only [Datum2.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.complexAdjoint y ^ 2
theorem projector_mix_det_ne_zero (h : y ∈ periodPoints2 D.L) (m : b ∈ shiftedVertexProduct D.L y) :
    (D.pm (twistedBlock D.L y b) * D.pm y + (1 - D.pm (twistedBlock D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := cayley_eq_exp_ad h m
  have e := congrArg ofRealHom.mapMatrix (exp_mul_exp_neg2 (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := pos_coeff (p.ex h).2.2.1
  have a : D.complexAdjoint (twistedBlock D.L y b) = _ := (ad_complexify _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.ad_mulVec_eq_conj (exp_mul_exp_neg2 _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * extendModuli D.L y = -(extendModuli D.L y * ad D.L ℝ y) by
    rw [extendModuli]
    linear_combination (norm := noncomm_ring) killingMatrix2 D.L ℝ * ad_mul_involution h.1 - killingMatrix2 D.L ℝ * involution_mul_ad h.1 - ad_transpose_killing (L := D.L) y * twistMatrix D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.complexAdjoint y := (ad_complexify y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.complexAdjoint y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (extendModuli D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := lowerProj_idempotent h
  have c : D.pm (twistedBlock D.L y b) = G * D.pm y * G' := by
    simp only [Datum2.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.complexAdjoint y * e' * D.complexAdjoint y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.complexAdjoint y)ᴴ ^ 2 * Q = Q * D.complexAdjoint y ^ 2 := by linear_combination (norm := noncomm_ring) (D.complexAdjoint y)ᴴ * s - s * D.complexAdjoint y
    simp [Datum2.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have hProj := proj_kill_of_posDef q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have hProjCompl := proj_kill_of_posDef q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, hProj, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, hProj, one_mulVec, sub_zero] at hProjCompl
  exact d hProjCompl
theorem coord_cayley_eq_residue (h : y ∈ periodPoints2 D.L) (m : b ∈ shiftedVertexProduct D.L y) : D.co y (twistedBlock D.L y b) = Lie.residue_partition_sum_mem D.L y b := by
  have a := (projectors_on_I_eigen (cayley_shift_eigen h m)).1
  have c := (projectors_on_eigenvector (D := D) (y := twistedBlock D.L y b) ((ad_mulVec_self _).trans (zero_smul ℂ _).symm)).1
  have x := lowerProj_on_negI_eigen (residue_eigen_negI m.1)
  rw [Datum2.co, ← mulVec_smul, show I • _ = (D.pm (twistedBlock D.L y b) * D.pm y + (1 - D.pm (twistedBlock D.L y b)) * (1 - D.pm y)) *ᵥ Lie.residue_partition_sum_mem D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (projector_mix_det_ne_zero h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (twistedBlock D.L y b) *ᵥ Lie.residue_partition_sum_mem D.L y b
theorem anti_fixed_ball_mem_nhds (h : y ∈ periodPoints2 D.L) (m : b ∈ shiftedVertexProduct D.L y) : {x | weightAt D.L y x → x ∈ shiftedVertexProduct D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : Vec2 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (extendModuli D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (extendModuli D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (extendModuli D.L y)ᵀ = extendModuli D.L y from (hodgeMetric_posDef2 h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem residue_re_eq (y b : Vec2 D.n ℝ) : (fun i => (Lie.residue_partition_sum_mem D.L y b i).re) = b := funext fun i => by simp [Lie.residue_partition_sum_mem, permutationTags]
theorem cayley_coordinate_relation (h : y ∈ D.X) (m : b ∈ shiftedVertexProduct D.L y) : D.IsAdjointDomainShift (Lie.residue_partition_sum_mem D.L y b) y (twistedBlock D.L y b) :=
  ⟨(component_eq_domain h).le ((hermitianDomain_complexModel_eq_image (mem_periods_of_mem_domain h)).1.ge ⟨b, m, rfl⟩), by rw [e2_mulVec_basepoint (residue_eigen_negI m.1)]; exact (projectors_on_I_eigen (cayley_shift_eigen (mem_periods_of_mem_domain h) m)).2⟩
theorem lie_domain_chart_structure : Lie.PeriodDomainCompatibility := fun _ _ h => ⟨component_eq_domain h, Submodule.ext fun _ => mem_lie_pp_iff.trans (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain h)).symm, fun _ m =>
  ⟨coord_cayley_eq_residue (mem_periods_of_mem_domain h) ((lie_ball_eq_shifted (mem_periods_of_mem_domain h)).le m), cayley_coordinate_relation h ((lie_ball_eq_shifted (mem_periods_of_mem_domain h)).le m)⟩⟩

end PureShimura2.L
