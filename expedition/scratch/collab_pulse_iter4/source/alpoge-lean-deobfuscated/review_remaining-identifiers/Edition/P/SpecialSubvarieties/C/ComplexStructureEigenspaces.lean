/- Reading edition
Characterises matrices in the ±i eigenspaces of a complex structure, shows such pieces
multiply to zero, and relates the representation of ζ through a nilpotent exponential-type
conjugation 1 + ad ζ + ½ ad ζ².
-/

import P.SpecialSubvarieties.F.FrameTransportUnderAutomorphisms
import P.SpecialSubvarieties.S.SiegelPoincareSeriesModularForms
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.S.SliceCharacterizationOfWeakLoci
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.R.RealSpanAndSliceStructureOfLieDomains

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.AnalyticFrames
open Matrix Complex Siegel4 Finset HermitianTransfer.B HermitianTransfer.FrameTransport
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod project2 anticommutingSubmodule IsInfinitesimallySymplectic coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization extendModuli TorsionMatrixCompatibility lieLocus)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}

open Siegel2 (toC residue_partition_sum_mem realSliceMatrix co sliceToPoint conjugateTauMatrix slice periodGraphInclusion periodGraphQuotient)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {Y Y₀ A A' ξ eta5 y : Matrix κ κ ℂ}
def Place2 (Y A : Matrix κ κ ℂ) : Prop := Y * A = I • A ∧ A * Y = -(I • A)

theorem eq_zero_of_i_smul_eq_neg {V : Type} [AddCommGroup V] [Module ℂ V] {v : V} (h : I • v = -(I • v)) : v = 0 :=
  (smul_eq_zero.1 ((add_smul I I v).trans (add_eq_zero_iff_eq_neg.2 h))).resolve_left
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem rankDistance_iff_commutator (s : Y * Y = -1) : Place2 Y A ↔ Y * A - A * Y = (2 : ℂ) • I • A := by
  refine ⟨fun h => by rw [h.1, h.2, sub_neg_eq_add, two_smul], fun h => ?_⟩
  have e : (2 * I) • (Y * A + A * Y) = 0 := by
    rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, mul_smul, ← h, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s,
      mul_assoc A, s, neg_one_mul, mul_neg_one]
    abel
  have e' := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 e).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rw [e', sub_neg_eq_add, ← two_smul ℂ] at h
  have e'' := smul_right_injective _ two_ne_zero h
  exact ⟨e'', e'.trans (congrArg Neg.neg e'')⟩

omit [DecidableEq κ] in
theorem Place2.mul (h : Place2 Y A) (h' : Place2 Y A') : A * A' = 0 := eq_zero_of_i_smul_eq_neg ((show A * (Y * A') = _ by
  rw [h'.1, Matrix.mul_smul]).symm.trans (by rw [← Matrix.mul_assoc, h.2, Matrix.neg_mul, Matrix.smul_mul]))

theorem move (e : ξ + eta5 = y) (p : Place2 Y₀ eta5) (q : Place2 (-Y₀) ξ) (h : Y * (1 + y) = (1 + y) * Y₀) (u : IsUnit (1 - y * y)) :
    Place2 Y₀ A ↔ Place2 Y ((1 + ξ) * A * (1 - ξ)) := by
  have cartanForm_map_one : Y₀ * ξ = -(I • ξ) := by rw [← q.1, neg_mul, neg_neg]
  have complement_mul_add : ξ * Y₀ = I • ξ := neg_injective (by rw [← q.2, mul_neg])
  have hAnalytic2 : y * Y₀ = -(Y₀ * y) := by rw [← e, add_mul, mul_add, cartanForm_map_one, complement_mul_add, p.1, p.2, neg_add, neg_neg]
  rw [show 1 - y * y = (1 + y) * (1 - y) by noncomm_ring] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have hRightIsUnit := isUnit_of_mul_isUnit_right u
  have h' : (1 - y) * Y = Y₀ * (1 - y) := u1.mul_right_cancel (by
    have : y * (y * Y₀) = Y₀ * y * y := by rw [hAnalytic2, mul_neg, ← mul_assoc, hAnalytic2, neg_mul, neg_neg]
    rw [mul_assoc, h]
    linear_combination (norm := noncomm_ring) -this)
  have a : ∀ A, Place2 Y₀ A ↔ Place2 Y ((1 + y) * A * (1 - y)) := fun A => and_congr
    (by rw [← mul_assoc, ← mul_assoc, h, ← smul_mul_assoc, hRightIsUnit.mul_left_inj, ← mul_smul_comm, mul_assoc, u1.mul_right_inj])
    (by rw [mul_assoc _ _ Y, h', ← mul_assoc, ← smul_mul_assoc, ← neg_mul, hRightIsUnit.mul_left_inj, ← mul_smul_comm, ← mul_neg,
      mul_assoc, u1.mul_right_inj])
  have b : ∀ A, Place2 Y₀ A → (1 + y) * A * (1 - y) = (1 + ξ) * A * (1 - ξ) := fun A v => by
    rw [← e, ← add_assoc, add_mul _ eta5, p.mul v, add_zero, mul_assoc, mul_assoc, ← sub_sub, mul_sub _ _ eta5, v.mul p, sub_zero]
  refine ⟨fun v => b A v ▸ (a A).1 v, fun v => ?_⟩
  obtain ⟨w, hw⟩ := u1.exists_right_inv
  obtain ⟨w', hw'⟩ := hRightIsUnit.exists_left_inv
  obtain ⟨A₁, e1⟩ : ∃ A₁, (1 + y) * A₁ * (1 - y) = (1 + ξ) * A * (1 - ξ) :=
    ⟨w * ((1 + ξ) * A * (1 - ξ) * w'), by rw [← mul_assoc _ w, hw, one_mul, mul_assoc _ w', hw', mul_one]⟩
  have v1 := (a A₁).2 (e1 ▸ v)
  have one_le_I_two : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -q.mul q
  rw [b A₁ v1, (IsUnit.of_mul_eq_one_right _ one_le_I_two).mul_left_inj, (IsUnit.of_mul_eq_one _ one_le_I_two).mul_right_inj] at e1
  exact e1 ▸ v1
end

theorem to_complex_mul (A B : MatrixFamily g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := ofRealHom)
abbrev automorphicSpace (L : LieLattice2 n) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := ad L ℂ fun i => x i
variable (c : PeriodRepresentation L J₀ g m)
theorem to_complex_rho_linear (x : Fin n → ℝ) : toC (rhoLinear ℝ c x) = rhoLinear ℂ c fun i => x i := by
  ext p q; simp [toC, rho_linear_apply, Matrix.sum_apply]
theorem commutator_splice_rho (x : Fin n → ℝ) (v : Fin n → ℂ) :
    toC (c.coordinateEmbedding2 x) * rhoLinear ℂ c v - rhoLinear ℂ c v * toC (c.coordinateEmbedding2 x) = (2 : ℂ) • rhoLinear ℂ c (automorphicSpace L x *ᵥ v) := by
  have e : toC (c.coordinateEmbedding2 x) = rhoLinear ℂ c ((2 : ℂ) • fun i => (x i : ℂ)) + zCombination ℂ c fun i => c.t i := by
    ext p q; simp [toC, double_eq_add, rho_linear_apply, central_linear_apply, Matrix.sum_apply, mul_sum, mul_assoc]
  have := commutator_rho_add_central c ((2 : ℂ) • fun i => (x i : ℂ)) v (fun i => c.t i) 0
  rw [map_zero, add_zero, ad_eq_ad_linear, map_smul (adLinear L ℂ), smul_mulVec, map_smul _ _ (_ *ᵥ _)] at this
  rw [e]
  exact this
variable {c}
theorem complex_structure_sq_neg_one {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : toC (hcLe2 τ) * toC (hcLe2 τ) = -1 := by
  rw [← to_complex_mul, ((Siegel2.complex_structure_properties g).1 τ h).1]
  exact (map_neg ofRealHom.mapMatrix 1).trans (by rw [map_one])
theorem rank_distance_iff_eigenvector {τ : CoordinateFamily g} {x : Fin n → ℝ} (o : c.Corresponds τ x) (v : Fin n → ℂ) :
    Place2 (toC (hcLe2 τ)) (rhoLinear ℂ c v) ↔ automorphicSpace L x *ᵥ v = I • v := by
  rw [rankDistance_iff_commutator (complex_structure_sq_neg_one o.1.1), o.2, commutator_splice_rho, (smul_right_injective _ two_ne_zero).eq_iff, ← map_smul, (rho_linear_injective c).eq_iff]

def expAd (L : LieLattice2 n) (ζ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ ζ + (2 : ℂ)⁻¹ • (ad L ℂ ζ * ad L ℂ ζ)
theorem rho_conj_exp_nilpotent {ζ : Fin n → ℂ} (h : rhoLinear ℂ c ζ * rhoLinear ℂ c ζ = 0) (v : Fin n → ℂ) :
    rhoLinear ℂ c (expAd L ζ *ᵥ v) = (1 + rhoLinear ℂ c ζ) * rhoLinear ℂ c v * (1 - rhoLinear ℂ c ζ) := by
  rw [expAd, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, map_add, map_add, map_smul, rho_linear_bracket c ζ (_ *ᵥ _),
    rho_linear_bracket]
  generalize rhoLinear ℂ c ζ = ξ at h
  generalize rhoLinear ℂ c v = A
  rw [show ξ * (ξ * A - A * ξ) - (ξ * A - A * ξ) * ξ = (2 : ℂ) • -(ξ * A * ξ) by
    rw [two_smul]; linear_combination (norm := noncomm_ring) h * A + A * h, inv_smul_smul₀ two_ne_zero]
  noncomm_ring

variable (c) in
theorem split {s : CoordinateFamily g} (hs : s ∈ slice c.logHeight2 c.τ₀) : s.IsSymm ∧ ∃ ζ eta5, rhoLinear ℂ c ζ = residue_partition_sum_mem c.τ₀ s ∧
    residue_partition_sum_mem c.τ₀ s + eta5 = toC (realSliceMatrix c.τ₀ s) ∧ Place2 (toC (hcLe2 c.τ₀)) eta5 ∧ Place2 (-toC (hcLe2 c.τ₀)) (residue_partition_sum_mem c.τ₀ s) ∧
      automorphicSpace L J₀ *ᵥ ζ = -(I • ζ) := by
  have o := base_point_corresponds c Siegel2.complex_structure_properties
  obtain ⟨a1, -, -, a2⟩ := Siegel2.subalgebra_gradient_models g _ c.mem
  obtain ⟨s1, s2⟩ := ((a2 _ ((Siegel2.block_lie_products_holds g _).2.1 _ (scaleFilter Siegel2.local_uniformization o)).1).1 s).1 hs
  obtain ⟨η, -, e⟩ := (lie_intersection_eq_rho_ad_range Siegel2.complex_structure_properties o).le ⟨s2, (a1 s s1).2⟩
  have hAnalytic2 : toC (hcLe2 c.τ₀) * toC (realSliceMatrix c.τ₀ s) + toC (realSliceMatrix c.τ₀ s) * toC (hcLe2 c.τ₀) = 0 := by
    rw [← to_complex_mul, ← to_complex_mul]
    exact ((map_add ofRealHom.mapMatrix _ _).symm.trans (congrArg _ (a1 s s1).2)).trans (map_zero _)
  have cartanForm_map_one : toC (hcLe2 c.τ₀) * residue_partition_sum_mem c.τ₀ s = -(I • residue_partition_sum_mem c.τ₀ s) := by
    rw [residue_partition_sum_mem, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (HasPermutationExpansion.hodge_eigen_relations c.mem).2.1, Matrix.smul_mul, Matrix.smul_mul, neg_smul]
  have p1 : toC (hcLe2 c.τ₀) * (residue_partition_sum_mem c.τ₀ s).map (starRingEnd ℂ) = I • (residue_partition_sum_mem c.τ₀ s).map (starRingEnd ℂ) := by
    have := congrArg (fun M : MatrixFamily g ℂ => M.map (starRingEnd ℂ)) cartanForm_map_one
    simp only [Matrix.map_mul] at this
    exact (congrArg (· * _) (Matrix.ext fun _ _ => (conj_ofReal _).symm)).trans (this.trans (Matrix.ext fun _ _ => by simp))
  have e1 : residue_partition_sum_mem c.τ₀ s + (residue_partition_sum_mem c.τ₀ s).map (starRingEnd ℂ) = toC (realSliceMatrix c.τ₀ s) := Matrix.ext fun _ _ => add_conj _
  have b := commutator_splice_rho c J₀ fun i => η i
  rw [← to_complex_rho_linear, e, ← o.2, ← e1] at b
  have e2 := (to_complex_rho_linear c η).symm.trans ((congrArg toC e).trans e1.symm)
  have io := commutator_splice_rho c J₀
  rw [← e1] at hAnalytic2 ⊢
  rw [← o.2] at io
  generalize (residue_partition_sum_mem c.τ₀ s).map (starRingEnd ℂ) = eta5 at *
  generalize residue_partition_sum_mem c.τ₀ s = ξ at *
  generalize toC (hcLe2 c.τ₀) = Y at *
  have z : ξ * Y - I • ξ = -(eta5 * Y + I • eta5) := by
    rw [mul_add, add_mul, cartanForm_map_one, p1] at hAnalytic2
    exact eq_neg_of_add_eq_zero_left ((by abel : _ = _).trans hAnalytic2)
  have z0 : ξ * Y - I • ξ = 0 := eq_zero_of_i_smul_eq_neg ((show Y * (ξ * Y - I • ξ) = _ by
    rw [z, mul_neg, smul_neg, mul_add, ← mul_assoc, mul_smul_comm, p1, smul_mul_assoc, smul_add]).symm.trans (by
      rw [mul_sub, ← mul_assoc, mul_smul_comm, cartanForm_map_one, neg_mul, smul_mul_assoc, smul_neg, smul_sub, neg_sub']))
  have complement_mul_add := sub_eq_zero.1 z0
  have p2 := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 (z.symm.trans z0))
  have r : rhoLinear ℂ c ((2 : ℂ)⁻¹ • (fun i => (η i : ℂ)) + (I / 4) • (2 : ℂ) • automorphicSpace L J₀ *ᵥ fun i => (η i : ℂ)) = ξ := by
    rw [map_add, map_smul, map_smul, map_smul, ← b, e2, mul_add, add_mul, cartanForm_map_one, complement_mul_add, p1, p2]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (eta5 p q - ξ p q)) * I_mul_I
  refine ⟨s1, _, eta5, r, rfl, ⟨p1, p2⟩, ⟨by rw [neg_mul, cartanForm_map_one, neg_neg], by rw [mul_neg, complement_mul_add]⟩, rho_linear_injective c
    (smul_right_injective _ (two_ne_zero (α := ℂ)) ?_)⟩
  beta_reduce
  rw [← io, map_neg, map_smul, r, cartanForm_map_one, complement_mul_add, two_smul, sub_eq_add_neg]

theorem chart2 {τ : CoordinateFamily g} {x : Fin n → ℝ} (o : c.Corresponds τ x) : co c.τ₀ τ ∈ slice c.logHeight2 c.τ₀ ∧ ∀ ζ, rhoLinear ℂ c ζ = residue_partition_sum_mem c.τ₀ (co c.τ₀ τ) →
    expAd L ζ * expAd L (-ζ) = 1 ∧ ∀ v, automorphicSpace L J₀ *ᵥ v = I • v ↔ automorphicSpace L x *ᵥ expAd L ζ *ᵥ v = I • expAd L ζ *ᵥ v := by
  have hInputCondition := base_point_corresponds c Siegel2.complex_structure_properties
  obtain ⟨witness, e, -⟩ := (Siegel2.block_lie_products_holds g _).2.1 _ (scaleFilter Siegel2.local_uniformization hInputCondition)
  have hs := (Siegel2.mem_locus_iff_coordinate_mem_slice g _ _ witness τ o.1.1).1 (e ▸ o.1)
  obtain ⟨-, -, eta5, -, e1, p, q, -⟩ := split c hs
  obtain ⟨d1, d2⟩ := (Siegel2.cayley_chart_properties g _ c.mem).1 τ o.1.1
  obtain ⟨a1, a2⟩ := (Siegel2.subalgebra_gradient_models g _ c.mem).2.2.1 _ d1
  rw [d2] at a1
  replace a1 := congrArg ofRealHom.mapMatrix a1
  replace a2 := (isUnit_of_mul_isUnit_right a2.isUnit).map ofRealHom.mapMatrix
  rw [map_mul, map_mul, map_add, map_one] at a1
  rw [map_sub, map_one, map_mul] at a2
  refine ⟨hs, fun ζ r => ?_⟩
  have z := q.mul q
  rw [← r] at z
  refine ⟨matrix_ext_of_dot_mul_vec fun u v => congrArg _ (rho_linear_injective c ?_), fun v => ?_⟩
  · rw [← mulVec_mulVec, rho_conj_exp_nilpotent z, rho_conj_exp_nilpotent (by rw [map_neg, neg_mul_neg, z]), map_neg, one_mulVec]
    generalize rhoLinear ℂ c ζ = ξ at z
    have one_le_I_two : (1 + ξ) * (1 - ξ) = 1 := by linear_combination (norm := noncomm_ring) -z
    rw [← sub_eq_add_neg, sub_neg_eq_add, ← mul_assoc, ← mul_assoc, one_le_I_two, one_mul, mul_assoc, one_le_I_two, mul_one]
  · rw [← rank_distance_iff_eigenvector hInputCondition, ← rank_distance_iff_eigenvector o, rho_conj_exp_nilpotent z, r]
    exact move e1 p q a1 a2

end HermitianTransfer.AnalyticFrames
