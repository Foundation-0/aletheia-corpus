/- Reading edition
Shows that rational Lie subalgebras containing the low directions and compatible with a
period point are realized as admissible slices, by passing to a kernel subspace and
computing the induced Lie pair.
-/

import P.Shimura.E.EmbeddingDomainsAndTangentDimensions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.L MixedShimura3.EmbeddingDomains MixedDatum
open MixedShimura2 (toSubmodule2 castBlock toC IsParabolicInfinitesimal low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def subalgebraSliceRealization : Prop := forAllCoordinateEmbeddings fun _ D μ₀ g _ _ 𝔲 e => ∀ U : RationalSubspace _, ∀ μ₁ ∈ hermitianDomain2 D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → D.u ≤ U →
  (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ splitting_map ℂ x ∈ MixedShimura2.spanOver2 ℂ (U : Set (Vec2 _ ℚ))) → ∃ l, TorsionMatrixCompatibility l (e.σ μ₁) ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 ∧
    pairedLocus l (e.σ μ₁) = e.σ '' {μ ∈ hermitianDomain2 D μ₀ | μ - μ₁ ∈ MixedShimura2.spanOver2 ℂ (U : Set (Vec2 _ ℚ))}

namespace Descent5
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ ν : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
  {P : Matrix (Fin B.IsDirectSumDecomposition.n) (Fin n) ℚ} {U : RationalSubspace n}

def Z : RationalSubspace n where
  carrier := {x | ∀ j, e.ρ x *ᵥ low ℚ g j = 0}
  add_mem' p q j := by rw [map_add, add_mulVec, p j, q j, add_zero]
  zero_mem' j := by rw [map_zero, zero_mulVec]
  smul_mem' c x p j := by rw [map_smul, smul_mulVec, p j, smul_zero]

theorem ad_mem_kernel (x y : Vec2 n ℚ) : ad D.L ℚ x *ᵥ y ∈ Z e := fun j => by
  obtain ⟨-, c, p⟩ := (e.monoElt x).1
  obtain ⟨-, c', q⟩ := (e.monoElt y).1
  rw [(e.monoElt x).2.2, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, p, q, mulVec_smul, mulVec_smul, p, q, smul_comm, sub_self]

theorem directions_le_kernel : D.u ≤ Z e := fun s h => by
  have := ad_mem_kernel e D.w s
  rw [show ad D.L ℚ D.w *ᵥ s = ((2 : ℕ) : ℚ) • s from D.low h] at this
  exact ((Z e).smul_mem_iff (by norm_num)).1 this

theorem rat_linear_comp_ad (φ : ℂ →ₗ[ℚ] ℚ) (μ : Vec2 n ℂ) (x : Vec2 n ℚ) : φ ∘ (ad D.L ℂ μ *ᵥ splitting_map ℂ x) = ad D.L ℚ (φ ∘ μ) *ᵥ x := by
  rw [← S.functional_comp_ad_mulVec]
  exact funext fun i => dual_dotProduct_ratCastVec φ _ x

variable (a : OptimalSubvarietyInputs)
include a
theorem sub_mem_kernel_span (m : μ ∈ hermitianDomain2 D μ₀) (m' : ν ∈ hermitianDomain2 D μ₀) : μ - ν ∈ degreeBlock (Z e) := mem_rationalSpan_iff_forall_functional.2 fun φ j => by
  have k : ∀ μ ∈ hermitianDomain2 D μ₀, (2 * I) • hcLe2 e.ρ μ *ᵥ low ℂ g j = -I • low ℂ g j := fun μ m => by
    obtain ⟨k, -, k2⟩ := (e.pt μ _).1 ⟨m, rfl⟩
    rw [← smul_mulVec, show (2 * I) • hcLe2 e.ρ μ = _ from k2.symm]
    exact (((a.l.hMFourth g r _ k.1).2.1 _).2 rfl).2.2 j
  have h : hcLe2 e.ρ (μ - ν) *ᵥ low ℂ g j = 0 := by
    rw [map_sub, sub_mulVec, smul_right_injective _ (show 2 * I ≠ 0 by simp) ((k μ m).trans (k ν m').symm), sub_self]
  rw [← map_complexified_representation]
  funext i
  have := congrArg φ (congrFun h i)
  simpa [low] using this

theorem split (m : μ ∈ hermitianDomain2 D μ₀) (s : ∀ x ∈ U, ad D.L ℂ μ *ᵥ splitting_map ℂ x ∈ degreeBlock U) {d} (h : d ∈ U) (z : d ∈ Z e)
    (k : castBlock (e.ρ d) = 0) : ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  let N : RationalSubspace n :=
    { carrier := {w | ∀ x ∈ U, ad D.L ℚ w *ᵥ x ∈ U}
      add_mem' := fun p q x u => by rw [ad_add, add_mulVec]; exact add_mem (p x u) (q x u)
      zero_mem' := fun x u => by rw [ad_zero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c w p x u => by rw [ad_smul, smul_mulVec]; exact U.smul_mem c (p x u) }
  obtain ⟨w, hWSpec, hWBound, v₀, S₀, hInitialSpec⟩ := exists_weight_lift_mem e a (U := N) ⟨m, (mem_rationalSpan_iff_forall_functional (U := N)).2 fun φ x u => rat_linear_comp_ad φ μ x ▸ mem_rationalSpan_iff_forall_functional.1 (s x u) φ⟩
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.hML2 g r).2.1 ℚ (e.ρ d) 0).1 ⟨(e.monoElt d).1.1, fun j => by rw [z j, neg_zero, zero_smul]⟩
  obtain rfl : b = 0 := (project_block_matrix a 0 b v S).symm.trans (q ▸ k)
  have M := (a.l.hML2 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = toSubmodule2 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = toSubmodule2 0 0 (v + t • v) (S + t • (MixedShimura2.scaledBoxBudget v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (hWSpec x u)), by simp only [mulVec_add, mulVec_smul, alpha_map_bracket, hWBound, ad_zero]; simp, by
      rw [map_add, map_smul, (e.monoElt w).2.2, q, hInitialSpec, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [Siegel2.IsInfinitesimallySymplectic]) (by simp [Siegel2.IsInfinitesimallySymplectic]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, hXSpec, hXStep⟩ := st (-1) _ h v S q
  obtain ⟨y, theta_mem_projective_cone, y2, hYStep⟩ := st (-2⁻¹) x x1 _ _ hXStep
  refine ⟨y, theta_mem_projective_cone, hYStep.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), y2.trans hXSpec⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show MixedShimura2.scaledBoxBudget v₀ 0 = 0 by simp [MixedShimura2.scaledBoxBudget], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]

omit a in
theorem tag_sub {m : ℕ} (x y : Vec2 m ℝ) : permutationTags (x - y) = permutationTags x - permutationTags y := funext fun i => ofReal_sub _ _

theorem hEtaFactorNonneg (p : ∀ x, B.ρ (P *ᵥ x) = castBlock (e.ρ x)) (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ hermitianDomain2 D μ₀)
    (t : ∀ x ∈ U, ad D.L ℂ μ *ᵥ splitting_map ℂ x ∈ degreeBlock U) (z : U ≤ Z e) :
    TorsionMatrixCompatibility (e.hLabelCoord U) (e.σ μ) ∧ pairedLocus (e.hLabelCoord U) (e.σ μ) = e.σ '' {ν ∈ hermitianDomain2 D μ₀ | ν - μ ∈ degreeBlock U} := by
  obtain ⟨k, hKSpec, k2⟩ := sigma_mem_and_period_identities e a p m
  have h1 : ∀ ν ∈ degreeBlock U, hcLe2 e.ρ ν ∈ MixedShimura2.degreeBlock (e.hLabelCoord U).1 := fun ν u =>
    (MixedShimura2.LocalUniformization.mem_scalar_extension_iff_map_mem (U := (e.hLabelCoord U).1.toSubmodule)).2 fun φ => by
      rw [map_complexified_representation]; exact (mem_induced_lie_iff e s).2 ⟨_, mem_rationalSpan_iff_forall_functional.1 u φ, rfl⟩
  have h2 : ∀ ν ∈ degreeBlock U, hqMem3 ℂ (H e P) *ᵥ ν ∈ degreeBlock (e.hLabelCoord U).2 := fun ν u => mem_rationalSpan_iff_forall_functional.2 fun φ => by
    rw [dual_comp_ratCast_mulVec]; exact (induced_second_eq_map e p).ge ⟨_, mem_rationalSpan_iff_forall_functional.1 u φ, rfl⟩
  have h3 : ∀ {x : B.P r}, x ∈ B.X r → B.flipFirstBlock x ∈ B.E.X := fun k => (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  refine ⟨⟨⟨k.1, fun A h => let ⟨x, _, k⟩ := (mem_induced_lie_iff e s).1 h; k ▸ (e.monoElt x).1, fun A h => ?_⟩, h3 k, ?_, fun x h => ?_⟩,
    Set.ext fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, u, rfl⟩ := (mem_induced_lie_iff e s).1 h
    rw [hKSpec, smul_mul_assoc, mul_smul_comm, ← smul_sub, show toC (e.ρ x) = _ from (complexification_apply_rat_cast _ x).symm, ← rho_ad_eq_commutator]
    exact Submodule.smul_mem _ _ (h1 _ (t x u))
  · rw [induced_second_eq_map e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, combined_map_intertwines_ad e a p]⟩
  · obtain ⟨x, u, rfl⟩ := (induced_second_eq_map e p).le h
    rw [← LT.A.ofReal_mem_rationalSpan_iff, complexify_mulVec2, ← ad_complexify, k2, ad_smul, smul_mulVec, show permutationTags (countable_algebraicClosure_rat ((H e P).mulVecLin x)) = hqMem3 ℂ (H e P) *ᵥ splitting_map ℂ x from
      (funext fun i => ofReal_ratCast _).trans (ratCastMatrix_mulVec_ratCastVec _ x).symm, ← complex_combined_map_bracket e a p]
    exact Submodule.smul_mem _ _ (h2 _ (t x u))
  · obtain ⟨u, u1, hImageEq⟩ := (Submodule.span_le (p := (degreeBlock U).map (hcLe2 e.ρ))).2 (by
      rintro _ ⟨A, k, rfl⟩
      obtain ⟨x, u, rfl⟩ := (mem_induced_lie_iff e s).1 k
      exact ⟨_, cast_mem_complex_span u, complexification_apply_rat_cast _ x⟩) ((MixedShimura2.degreeBlock _).smul_mem (2 * I)⁻¹ h.1.2)
    obtain ⟨y, theta_mem_projective_cone, y2⟩ := complex_span_map_le _ (induced_second_eq_map e p ▸ (degreeBlock _).smul_mem I⁻¹ (LT.A.ofReal_mem_rationalSpan_iff.2 h.2.2))
    rw [eq_inv_smul_iff₀ (by simp), eq_comm] at hImageEq y2
    rw [sub_eq_iff_eq_add, hKSpec, ← smul_add, ← map_add] at hImageEq
    rw [tag_sub, sub_eq_iff_eq_add, k2, ← smul_add, mulVecLin_apply, ← mulVec_add] at y2
    replace y2 := (paired_period_eq_iff e).1 y2
    obtain ⟨c, ⟨c1, c2⟩, hCSpec⟩ := complex_span_le (U := U ⊓ LinearMap.ker P.mulVecLin)
      (V := ((degreeBlock U ⊓ LinearMap.ker (hcLe2 e.ρ)).map (hqMem3 ℂ e.α).mulVecLin).comap (hqMem3 ℂ e.α).mulVecLin)
      (fun d u => let ⟨d', b, c, q⟩ := split e a m t u.1 (z u.1) (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
        ⟨_, ⟨cast_mem_complex_span b, (complexification_apply_rat_cast _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (ratCastMatrix_mulVec_ratCastVec _ d').trans (q ▸ (ratCastMatrix_mulVec_ratCastVec _ d).symm)⟩)
      (mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨mem_rationalSpan_iff_forall_functional.1 (sub_mem u1 theta_mem_projective_cone) φ, (dual_comp_ratCast_mulVec φ P _).symm.trans (by
        rw [← add_sub_add_right_eq_sub u y μ, mulVec_sub,
          smul_right_injective _ I_ne_zero ((period_eq_of_complex_structure_eq e a p h.1.1 hImageEq).symm.trans y2.1), sub_self]
        exact funext fun _ => φ.map_zero)⟩)
    have := (e.pt (u + μ - c) x).2 ⟨⟨h.1.1, ((B.levelPowerOperator_prod.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = hqMem3 ℂ e.α *ᵥ _ by
      rw [mulVec_sub, show hqMem3 ℂ e.α *ᵥ c = hqMem3 ℂ e.α *ᵥ _ from hCSpec, ← mulVec_sub]; congr 1; abel)),
      hImageEq.trans (congrArg _ (show _ = hcLe2 e.ρ _ by rw [map_sub, show hcLe2 e.ρ c = 0 from c2, sub_zero]))⟩
    exact ⟨_, ⟨this.1, by rw [show u + μ - c - μ = u - c by abel]; exact sub_mem u1 c1⟩, this.2.symm⟩
  · rintro ⟨ν, ⟨m', u⟩, rfl⟩
    obtain ⟨j, hJSpec, hJBound⟩ := sigma_mem_and_period_identities e a p m'
    refine ⟨⟨j.1, ?_⟩, h3 j, ?_⟩
    · rw [hJSpec, hKSpec, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (h1 _ u)
    · rw [← LT.A.ofReal_mem_rationalSpan_iff, tag_sub, hJBound, k2, ← smul_sub, ← mulVec_sub]
      exact Submodule.smul_mem _ _ (h2 _ u)

theorem subalgebra_slice_realization_holds : subalgebraSliceRealization := fun n D μ₀ _ g r B 𝔲 e U μ m s u t => by
  obtain ⟨P, p⟩ := exists_projected_rho_lift e a
  have s' : ∀ x ∈ U ⊓ Z e, ∀ y ∈ U ⊓ Z e, ad D.L ℚ x *ᵥ y ∈ U ⊓ Z e := fun x b y c => ⟨s x b.1 y c.1, ad_mem_kernel e x y⟩
  obtain ⟨h1, h2⟩ := hEtaFactorNonneg e a p s' m (fun x b => mem_rationalSpan_iff_forall_functional.2 fun φ =>
    ⟨(mem_rationalSpan_iff_forall_functional (U := U)).1 (t x b.1) φ, by rw [rat_linear_comp_ad]; exact ad_mem_kernel e _ x⟩) inf_le_right
  refine ⟨_, h1, fun A h => ?_, h2.trans (congrArg _ (Set.ext fun ν => and_congr_right fun m' =>
    ⟨fun h => (mem_rationalSpan_iff_forall_functional (U := U)).2 fun φ => (mem_rationalSpan_iff_forall_functional.1 h φ).1,
      fun h => mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨(mem_rationalSpan_iff_forall_functional (U := U)).1 h φ, mem_rationalSpan_iff_forall_functional.1 (sub_mem_kernel_span e a m' m) φ⟩⟩))⟩
  obtain ⟨x, b, rfl⟩ := (e.hyPolar.2 A).1 h
  exact (mem_induced_lie_iff e s').2 ⟨x, ⟨u b, directions_le_kernel e b⟩, rfl⟩
end Descent5
end MixedShimura3
