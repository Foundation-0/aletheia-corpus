/- Reading edition
Relates rational matrix casts to adjoint maps and rational linear functionals, then builds
minimal spanning subspaces from commutator generation and bounds their dimension by
invariant subalgebra ranks.
-/

import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization PureShimura2.L

namespace RationalSubspaceAndMatrixCast
variable {n : ℕ} {L : LieLattice2 n}

theorem mem_real_span_iff_rho_add_central {U : RationalSubspace n} {x : Vec2 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ project2 U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • countable_algebraicClosure_rat fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def ratCastMatrixHom (K : Type) [Field K] [CharZero K] : SquareMatrix n ℚ →+* SquareMatrix n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem castMatrix_intCast (A : SquareMatrix n ℤ) : ratCastMatrixHom K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castMatrix_smul (t : ℚ) (A : SquareMatrix n ℚ) : ratCastMatrixHom K (t • A) = (t : K) • ratCastMatrixHom K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem castMatrix_ad (x : Vec2 n ℚ) : ratCastMatrixHom K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, castMatrix_smul, castMatrix_intCast]
end
theorem map_rat_mul (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem rat_functional_castMatrix_mulVec (f : ℝ →ₗ[ℚ] ℚ) (A : SquareMatrix n ℚ) (y : Vec2 n ℝ) : (fun i => f ((ratCastMatrixHom ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => map_rat_mul f (y j) (A i j))
theorem mapMatrix_smul_castMatrix (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : SquareMatrix n ℚ) : f.mapMatrix (t • ratCastMatrixHom ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((map_rat_mul f t _).trans (mul_comm _ _))

theorem exists_minimal_span_of_commutators (minLie : F.MinimalLieDomainProperties) (D : Datum2) {B : Set (Vec2 D.n ℝ)} {Γ : Set (IntGL D.n)} {ι : Type} (π : ι → IntGL D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, IsAut2 D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, act2 γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (frameZeroSet (π i).1 * b * frameZeroSet (π i)⁻¹.1 - b)) :
    ∃ U, WittMultiIndex D B Γ U := by
  let conjAction : IntGL D.n → Module.End ℚ (SquareMatrix D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (hgZero2 ℚ γ, hgZero2 ℚ γ⁻¹)
  let T : Vec2 D.n ℚ →ₗ[ℚ] Module.End ℚ (SquareMatrix D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ adLinear D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (conjAction γ - 1) b = hgZero2 ℚ γ * b * hgZero2 ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, conjAction (γ * δ) = conjAction γ * conjAction δ := fun γ δ => LinearMap.ext fun b => by
    show hgZero2 ℚ (γ * δ) * b * hgZero2 ℚ (γ * δ)⁻¹ = hgZero2 ℚ γ * (hgZero2 ℚ δ * b * hgZero2 ℚ δ⁻¹) * hgZero2 ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, cast_integral_matrix_mul, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => conjAction γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, conjAction γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show conjAction γ * conjAction δ - 1 - (conjAction γ - 1) - (conjAction δ - 1) = (conjAction γ - 1) * (conjAction δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, b1, b2⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (conjAction (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (b2 (ratCastMatrixHom ℝ b))
      simp only [ad, frameZeroSet, ← castMatrix_intCast (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, mapMatrix_smul_castMatrix] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (b1 i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, hLeMul3, hFixed59⟩ := (minLie D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, ad_bracket_eq_commutator]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [ad_mul_vec_antisymm]
    refine neg_mem (mem_real_span_iff_rho_add_central fun f => ?_)
    rw [show ad D.L ℝ (countable_algebraicClosure_rat x) = _ from (castMatrix_ad x).symm, rat_functional_castMatrix_mulVec]
    obtain ⟨w, b1, b2⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := rat_functional_castMatrix_mulVec f (hgZero2 ℚ γ) y
      rw [show ratCastMatrixHom ℝ (hgZero2 ℚ γ) *ᵥ y = act2 γ y from congrArg (· *ᵥ y) (castMatrix_intCast _)] at e
      show ad D.L ℚ _ = hgZero2 ℚ γ * _ * hgZero2 ℚ γ⁻¹ - ad D.L ℚ _
      rw [← ad_mul_vec_eq_conjugate (h2 γ hγ).1, ← ad_sub, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (adLinear D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact ad_injective D.mem (b2.trans ((hT x _).trans (ad_bracket_eq_commutator x _).symm)) ▸ b1⟩
  have hWidthBound : B ⊆ D.subspaceSlice U y := fun x hx => hFixed59.ge ⟨h1 hx, mem_real_span_iff_rho_add_central (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((minLie D U y).2 hLeMul3).1 x (hWidthBound hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (hWidthBound hx').2 (hWidthBound hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem shiftDerivation {R : Type} [CommRing R] (y u w : Vec2 n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [ad_bracket_eq_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem projector_fixed_iff_eigen_I (D : Datum2) {y : Vec2 D.n ℝ} (h : y ∈ periodPoints2 D.L) (u : Vec2 D.n ℂ) : D.bracket2 y *ᵥ u = u ↔ D.complexAdjoint y *ᵥ u = I • u := by
  have h3 : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := ad_complex_cube h
  rw [Datum2.bracket2]
  generalize D.complexAdjoint y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem eq_zero_of_ad_compression_eq_zero (D : Datum2) {y z : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ} {T' : SquareMatrix D.n ℂ} (h1 : harm D.L (D.e2 ξ)) (h2 : D.IsAdjointDomainShift ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.bracket2 D.y₀) * T' * ad D.L ℂ (permutationTags z) * D.e2 ξ * D.bracket2 D.y₀ = 0) : z = 0 := by
  have hy : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h2.1
  have hWidthBound := (projector_fixed_iff_eigen_I D hy _).1 h2.2
  have hCube : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := ad_complex_cube hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = permutationTags y - T *ᵥ permutationTags D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.complexAdjoint D.y₀ * T' = D.complexAdjoint y - ad D.L ℂ w := by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ← ad_sub, hw, sub_sub_cancel, h1.ad_mulVec_eq_conj h4]
  rw [← hw] at hWidthBound
  have hAdSq : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have hAdComplex : ∀ a b, ad D.L ℂ (permutationTags a) *ᵥ permutationTags b = permutationTags (ad D.L ℝ a *ᵥ b) := fun a b => by rw [ad_complexify, complexify_mulVec2]
  obtain ⟨u, hu⟩ : ∃ u, u = permutationTags z - I • permutationTags (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.complexAdjoint y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, Datum2.complexAdjoint, hAdComplex, hAdComplex, hAdSq, show permutationTags (-z) = -permutationTags z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have hLeMul3 : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.complexAdjoint y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (shiftDerivation _ _ _).trans ?_
      rw [show ad D.L ℂ (permutationTags y) = D.complexAdjoint y from rfl, hWidthBound, u1, ad_smul, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) hCube
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have hFixed59 : D.bracket2 D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (projector_fixed_iff_eigen_I D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.complexAdjoint y *ᵥ u), ← hLeMul3, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, hFixed59, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have hTApply := congrArg (T *ᵥ ·) ((projector_fixed_iff_eigen_I D D.mem _).1 u4.symm)
  have hAdZ : ad D.L ℂ (permutationTags z) *ᵥ u = -I • permutationTags (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, ad_mulVec_self, mulVec_smul, hAdComplex, zero_sub, neg_smul]
  have hAdjZero : D.complexAdjoint y *ᵥ ad D.L ℂ (permutationTags z) *ᵥ u = 0 := by
    rw [hAdZ, mulVec_smul, Datum2.complexAdjoint, hAdComplex, shiftDerivation, ad_mulVec_self, hAdSq, mulVec_neg, ad_mulVec_self, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (permutationTags z) *ᵥ u = k at hTApply hAdZ hAdjZero
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, hAdjZero, zero_sub] at hTApply
  have hW := shiftDerivation (L := D.L) (permutationTags y) w k
  rw [show ad D.L ℂ (permutationTags y) = D.complexAdjoint y from rfl, hWidthBound, hAdjZero, ad_smul, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 hTApply, mulVec_neg, mulVec_smul, hAdjZero, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, hAdZ] at hW
  have hAdZero : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 hW.symm).resolve_left (by simp)) i)
  have hAdYZ : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hAdSq,
      mulVec_neg, show ∀ a : Vec2 D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [ad_mul_vec_antisymm] at this
    rw [neg_dotProduct, killing_ad_mulVec_left, hAdZero] at this
    simp at this
  rw [hAdYZ, mulVec_zero] at hAdSq
  exact neg_eq_zero.1 hAdSq.symm

theorem ad_mem_of_invariant_subalgebra (minLie : F.MinimalLieDomainProperties) (D : Datum2) {B : Set (Vec2 D.n ℝ)} {Γ : Set (IntGL D.n)} {U : RationalSubspace D.n} (h : WittMultiIndex D B Γ U) {y : Vec2 D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (SquareMatrix D.n ℂ)} (h1 : isLieSubalgebra 𝔥)
    (h2 : ∀ γ ∈ Γ, isInertConjugate 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : Vec2 D.n ℝ} (hz : z ∈ project2 U) :
    ad D.L ℂ (permutationTags z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → ratCastMatrixHom ℂ (ad D.L ℚ x) * b - b * ratCastMatrixHom ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : ratCastMatrixHom ℂ (ad D.L ℚ x) * b - b * ratCastMatrixHom ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • ratCastMatrixHom ℂ M) (g2 (single i j 1))
        have e1 : t • ratCastMatrixHom ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [ratCastMatrixHom, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, castMatrix_smul, castMatrix_intCast] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.shiftDerivation U, ratCastMatrixHom ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [ad_bracket_eq_commutator, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (ratCastMatrixHom ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [ad_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [ad_add, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [ad_smul, castMatrix_smul]; exact 𝔥.smul_mem _ ha
  rw [((minLie D U y).2 (h.hConv2 y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show permutationTags (countable_algebraicClosure_rat x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← castMatrix_ad]
    exact a2 x hx
  | zero => rw [show permutationTags (0 : Vec2 D.n ℝ) = 0 from funext fun _ => ofReal_zero, ad_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show permutationTags (a + b) = permutationTags a + permutationTags b from funext fun _ => ofReal_add _ _, ad_add]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show permutationTags (t • a) = (t : ℂ) • permutationTags a from funext fun _ => ofReal_mul _ _, ad_smul]; exact 𝔥.smul_mem _ ha

theorem le_finrank_of_ad_injective (D : Datum2) (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) (P Q : SquareMatrix D.n ℂ) (E : Submodule ℂ (SquareMatrix D.n ℂ))
    (h1 : ∀ z ∈ project2 U, P * ad D.L ℂ (permutationTags z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (permutationTags z) * Q = 0 → z = 0) :
    D.hFinMod U y ≤ Module.finrank ℂ E := by
  let φ : ↥(project2 U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (permutationTags (a.1 + b.1)) * Q = _ + _
    rw [show permutationTags (a.1 + b.1) = permutationTags a.1 + permutationTags b.1 from funext fun _ => ofReal_add _ _, ad_add, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (permutationTags (t • a.1)) * Q = t • (P * ad D.L ℂ (permutationTags a.1) * Q)
      rw [show permutationTags (t • a.1) = (t : ℂ) • permutationTags a.1 from funext fun _ => ofReal_mul _ _, ad_smul, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end RationalSubspaceAndMatrixCast

open RationalSubspaceAndMatrixCast in
theorem degree_le_of_bounded_shear (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (commutator_span_proof : CommutatorSpanStatement) (reduction_main2 : ChartVariationExists) : CanonicalHeightBoundForInducedHom := by
  intro D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := reduction_main2 D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine exists_minimal_span_of_commutators minLie D (fun γ : D.level2 M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.exists_stabilize_of_monotone γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, b1, b2⟩ := commutator_span_proof _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, b1 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (b2 b)
    simp only [r1, r2, ← smul_sub, ← ad_sub, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open RationalSubspaceAndMatrixCast in
theorem top (minLie : F.MinimalLieDomainProperties) (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) : uniformFromCore := by
  intro D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hg B Γ U 𝔥 E v hV hB hm h1 h2 h3 _
  obtain ⟨hBij, y2⟩ := c.bij.1 v hV
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, b1, b2⟩ := a1.surjOn hBij
  obtain ⟨hFirst, hSecond⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b b1
  have hBijAux := (c.bij.2 _ hBij).2.2
  rw [b2] at hFirst hSecond
  rw [y2, hFirst] at hBijAux
  have e1 := (hg.2 v).1
  have e2 : AdmissibleSubspaceSequence.map (MvPolynomial.eval v) * WeightControlled.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [hBijAux] at e1
  refine le_finrank_of_ad_injective D U _ ((1 - D.bracket2 D.y₀) * AdmissibleSubspaceSequence.map (MvPolynomial.eval v)) (WeightControlled.map (MvPolynomial.eval v) * D.bracket2 D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (ad_mem_of_invariant_subalgebra minLie D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have hRhoEq : ρ γ = γ.1.1 := (hg.1 γ v).2
    have hRhoInv : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show isInertConjugate 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← hRhoEq, ← hRhoInv]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact eq_zero_of_ad_compression_eq_zero D (a2 b b1).1.2 hSecond (e1 ▸ e2) hz h0

end PureShimura2.FunctionalTranscendence
