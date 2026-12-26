/- Reading edition
Develops sl2-type weight relations, real and imaginary parts of complex vectors, and
eigenprojectors of the complex structure, proving idempotence, eigenvalue identities and
nondegeneracy of combined projectors on the domain.
-/

import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.SpecialSubvarieties.C.ComplexStructureRigidity
import P.SpecialSubvarieties.S.SlTwoInfiniteAutomorphismExample

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial
open Matrix Complex HermitianTransfer.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma hWidthBound (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma periodVector3 (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := hWidthBound hs h3 hw (W x)
  have b := congrArg W (hWidthBound hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma cube_apply_eq_zero (x : V) : W (W (W x)) = 0 := by
  have a := periodVector3 hs h3 hw (W x)
  have b := congrArg W (periodVector3 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma hScaleLe4 {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := hWidthBound hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma w0 {x : V} (h : E x = s • x) : W x = 0 := by
  have a := hScaleLe4 hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma k1_2 {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, hWidthBound hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [hScaleLe4 hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma k2 {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [hScaleLe4 hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [w0 hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma lower_left_trace_eq_zero {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have hEAEZero : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, hEAEZero] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : LieLattice2 n}
def realPartLm (n : ℕ) : Vec2 n ℂ →ₗ[ℝ] Vec2 n ℝ := reLm.compLeft (Fin n)
def imLinearMap (n : ℕ) : Vec2 n ℂ →ₗ[ℝ] Vec2 n ℝ := imLm.compLeft (Fin n)
def complexifyLinear (n : ℕ) : Vec2 n ℝ →ₗ[ℝ] Vec2 n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma ofReal_eq_complexify (x : Vec2 n ℝ) : permutationTags x = complexifyLinear n x := rfl
lemma eq_re_add_I_im2 (ξ : Vec2 n ℂ) : ξ = permutationTags (realPartLm n ξ) + I • permutationTags (imLinearMap n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma re_ofReal_add_I (a b : Vec2 n ℝ) : realPartLm n (permutationTags a + I • permutationTags b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma im_ofReal_add_I (a b : Vec2 n ℝ) : imLinearMap n (permutationTags a + I • permutationTags b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma ad_ofReal_eq_map (y : Vec2 n ℝ) : ad L ℂ (permutationTags y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, permutationTags, Matrix.sum_apply]
lemma ad_ofReal_mulVec_ofReal (y x : Vec2 n ℝ) : ad L ℂ (permutationTags y) *ᵥ permutationTags x = permutationTags (ad L ℝ y *ᵥ x) := by
  rw [ad_ofReal_eq_map]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma ResidueVector {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) (x : Vec2 n ℂ) :
    ad L ℂ (permutationTags y) *ᵥ ad L ℂ (permutationTags y) *ᵥ ad L ℂ (permutationTags y) *ᵥ x = -(ad L ℂ (permutationTags y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_ofReal_eq_map, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : Vec2 n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : Vec2 n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (ad_bracket_eq_commutator (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [ad_eq_ad_linear, map_smul, smul_mulVec, ← ad_eq_ad_linear] at this
  rw [this, add_sub_cancel]
lemma mem_pp_iff2 {J b : Vec2 n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma ad_J_mulVec_lift_eq_neg_I {J b : Vec2 n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (permutationTags J) *ᵥ Lie.residue_partition_sum_mem L J b = -I • Lie.residue_partition_sum_mem L J b := by
  rw [Lie.residue_partition_sum_mem, Lie.monoElt, mulVec_add, mulVec_smul, ad_ofReal_mulVec_ofReal, ad_ofReal_mulVec_ofReal, mem_pp_iff2.1 h, ofReal_eq_complexify (-b), map_neg, ← ofReal_eq_complexify]
  linear_combination (norm := module) I_mul_I • permutationTags (ad L ℝ J *ᵥ b)
lemma re_mem_pp_of_eigen {J : Vec2 n ℝ} {ξ : Vec2 n ℂ} (h : ad L ℂ (permutationTags J) *ᵥ ξ = -I • ξ) :
    realPartLm n ξ ∈ Lie.pp L J ∧ Lie.residue_partition_sum_mem L J (realPartLm n ξ) = ξ := by
  have e : permutationTags (ad L ℝ J *ᵥ realPartLm n ξ) + I • permutationTags (ad L ℝ J *ᵥ imLinearMap n ξ) = permutationTags (imLinearMap n ξ) + I • permutationTags (-realPartLm n ξ) := by
    rw [← ad_ofReal_mulVec_ofReal, ← ad_ofReal_mulVec_ofReal, ← mulVec_smul, ← mulVec_add, ← eq_re_add_I_im2, h, ofReal_eq_complexify (-_), map_neg, ← ofReal_eq_complexify]
    conv_lhs => rw [eq_re_add_I_im2 ξ]
    linear_combination (norm := module) -(I_mul_I • permutationTags (imLinearMap n ξ))
  have a := congrArg (realPartLm n) e
  have b := congrArg (imLinearMap n) e
  rw [re_ofReal_add_I, re_ofReal_add_I] at a
  rw [im_ofReal_add_I, im_ofReal_add_I] at b
  exact ⟨mem_pp_iff2.2 (by rw [a, b]), by rw [Lie.residue_partition_sum_mem, Lie.monoElt, a, ← eq_re_add_I_im2]⟩
lemma involution_anticommutes_ad {J b : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  lower_left_trace_eq_zero hIndexJ.1 (by rw [← ad_bracket_eq_commutator, ← ad_bracket_eq_commutator, mem_pp_iff2.1 h, ad_eq_ad_linear, map_neg, ← ad_eq_ad_linear])
lemma sym {J b : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.extendModuli L J = Lie.extendModuli L J * ad L ℝ b := by
  rw [Lie.extendModuli, mul_neg, neg_mul, mul_assoc, involution_anticommutes_ad hIndexJ h, ← mul_assoc, eq_neg_of_add_eq_zero_left (ad_skew_killing b), neg_mul, mul_neg,
    mul_assoc]
lemma scaleParameter {J b : Vec2 n ℝ} (h : b ∈ Lie.boundedDomain L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : Datum2}
lemma mem_periodPoints_of_mem_domain {y : Vec2 D.n ℝ} (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
lemma basePoint_mem : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma isAut_of_mem_congruence {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ :=
  (Subgroup.closure_le (HermitianTransfer.ExponentVector.automorphismSubgroup D.L D.y₀)).2 (fun _ h => h.1) h
lemma arithmeticAction_mem_of_terms {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) : act2 γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma holoProj_mulVec_eq (y : Vec2 D.n ℝ) (x : Vec2 D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.complexAdjoint y *ᵥ x - D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ x) := by
  rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma antiholoProj_mulVec_eq (y : Vec2 D.n ℝ) (x : Vec2 D.n ℂ) : D.bracket2 y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.complexAdjoint y *ᵥ x + D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ x)) := by
  rw [Datum2.bracket2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : Vec2 D.n ℝ}
lemma adjoint_holoProj_eigen (h : y ∈ periodPoints2 D.L) (x : Vec2 D.n ℂ) : D.complexAdjoint y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [holoProj_mulVec_eq, mulVec_smul, mulVec_sub, mulVec_smul, show D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ x = -(D.complexAdjoint y *ᵥ x) from ResidueVector h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.complexAdjoint y *ᵥ x
lemma adjoint_antiholoProj_eigen (h : y ∈ periodPoints2 D.L) (x : Vec2 D.n ℂ) : D.complexAdjoint y *ᵥ D.bracket2 y *ᵥ x = I • D.bracket2 y *ᵥ x := by
  rw [antiholoProj_mulVec_eq, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ x = -(D.complexAdjoint y *ᵥ x) from ResidueVector h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.complexAdjoint y *ᵥ x
lemma holoProj_eq_self_of_eigen {x : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [holoProj_mulVec_eq, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma positive_proj_eq_self_of_eigen_I {x : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ x = I • x) : D.bracket2 y *ᵥ x = x := by
  rw [antiholoProj_mulVec_eq, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma antiholoProj_idempotent (h : y ∈ periodPoints2 D.L) : D.bracket2 y * D.bracket2 y = D.bracket2 y := matrix_ext_of_dot_mul_vec fun u v => by rw [← mulVec_mulVec, positive_proj_eq_self_of_eigen_I (adjoint_antiholoProj_eigen h v)]
lemma negI_mul_negI : -I * -I = -1 := by simp
lemma e2_neg_mul_self (h : y ∈ periodPoints2 D.L) {ξ : Vec2 D.n ℂ} (e : D.complexAdjoint y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (cube_apply_eq_zero (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) negI_mul_negI (ResidueVector h) (shift e) v)
  rw [Datum2.e2, Datum2.e2, ad_eq_ad_linear (-ξ), map_neg, ← ad_eq_ad_linear]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
include hc ce
lemma admissible_of_choice (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.boundedDomain D.L y₁, y = Lie.constrainedValue D.L y₁ b ∧ D.co y₁ y = Lie.residue_partition_sum_mem D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (mem_periodPoints_of_mem_domain h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.complexAdjoint y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.complexAdjoint y *ᵥ (permutationTags y - (permutationTags y₁ + I • D.co y₁ y)) = I • (permutationTags y - (permutationTags y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := admissible_of_choice hc ce h₁ h
  have a : D.complexAdjoint y₁ *ᵥ Lie.residue_partition_sum_mem D.L y₁ b = -I • Lie.residue_partition_sum_mem D.L y₁ b := ad_J_mulVec_lift_eq_neg_I hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.residue_partition_sum_mem D.L y₁ b) *ᵥ permutationTags y₁ = I • Lie.residue_partition_sum_mem D.L y₁ b := by
    rw [ad_mul_vec_antisymm, ad_J_mulVec_lift_eq_neg_I hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.residue_partition_sum_mem D.L y₁ b) *ᵥ Lie.residue_partition_sum_mem D.L y₁ b = 0 :=
    w0 (E := (D.complexAdjoint y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI (ResidueVector (mem_periodPoints_of_mem_domain h₁)) (shift a) a
  rw [Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : Vec2 D.n ℂ} (a : D.complexAdjoint y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    w0 (E := (D.complexAdjoint y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI (ResidueVector (mem_periodPoints_of_mem_domain h₁)) (shift r1) a
  rw [holoProj_mulVec_eq] at b
  refine k2 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ResidueVector (mem_periodPoints_of_mem_domain h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_ad_linear, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← ad_eq_ad_linear,
    ← ad_eq_ad_linear, ← ad_eq_ad_linear, z, show ad D.L ℂ (permutationTags y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem det_ne_zero5 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, holoProj_eq_self_of_eigen (adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact adjoint_holoProj_eigen (mem_periodPoints_of_mem_domain h) x) a)
end

end PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial
