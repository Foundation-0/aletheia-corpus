/- Reading edition
Defines the rational submodule cut out by symplectic and commutator diagram conditions for
a Lie algebra and shows it is saturated under positive scaling and its commutators lie in
the algebra.
-/

import P.Siegel.I.IntegralSymplecticMatrixLifting
import P.Siegel.L.LieRankAndCongruenceDescent

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace CongruenceAndGaloisLifting

theorem toR_mul4 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_form_nondegenerate (h5 : SpecialLieStructure) {𝔩 : Lie g} {x : CoordinateFamily g} (n : TorsionMatrixCompatibility 𝔩 x) {C : MatrixFamily g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z hDataZ => by
    induction hDataZ using Submodule.span_induction with
    | mem Z hDataZ =>
      obtain ⟨Y, hY, rfl⟩ := hDataZ
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← toR_mul4, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def constraintSet (𝔩 : Lie g) : Set ((MatrixFamily g ℚ →ₗ[ℚ] MatrixFamily g ℚ) × Submodule ℚ (MatrixFamily g ℚ)) :=
  {p | p = (symplecticMap g, ⊥) ∨ ∃ Y : MatrixFamily g ℤ, IsInfinitesimallySymplectic Y ∧ (intToRat Y ∈ 𝔩 ∧ p = (monoElt (intToRat Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, intToRat Y * A = A * intToRat Y) ∧ p = (monoElt (intToRat Y), ⊥))}
def lieConstraintSubmodule (𝔩 : Lie g) : Submodule ℚ (MatrixFamily g ℚ) := ⨅ p ∈ constraintSet 𝔩, p.2.comap p.1
theorem mem_iff_forall_constraint {𝔩 : Lie g} {A : MatrixFamily g ℚ} : A ∈ lieConstraintSubmodule 𝔩 ↔ ∀ p ∈ constraintSet 𝔩, p.1 A ∈ p.2 := by
  simp [lieConstraintSubmodule, Submodule.mem_iInf]
theorem hScale12 {U : Submodule ℚ (MatrixFamily g ℚ)} {D : ℕ} (hD : 0 < D) {A : MatrixFamily g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem commutator_mem_of_mem_diagram (h5 : SpecialLieStructure) {𝔩 : Lie g} {x : CoordinateFamily g} (n : TorsionMatrixCompatibility 𝔩 x) {A B : MatrixFamily g ℚ} (hA : A ∈ lieConstraintSubmodule 𝔩) (hB : B ∈ lieConstraintSubmodule 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ lieConstraintSubmodule 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := exists_clear_denominators11 Y
    have m : intToRat Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := mem_iff_forall_constraint.1 hC _ (Or.inr ⟨Y', isInfSymplectic_cast_iff.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine hScale12 (U := 𝔩.toSubmodule) hD ?_
    rwa [commutatorMap_apply, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := exists_clear_denominators11 B
  obtain ⟨C, hC, hDenominatorSpec⟩ := den B'
  have hScaledBMem : (N : ℚ) • intToRat B' ∈ lieConstraintSubmodule 𝔩 := (lieConstraintSubmodule 𝔩).smul_mem _ (e ▸ (lieConstraintSubmodule 𝔩).smul_mem _ hB)
  have hMapScaledSub : intToRat ((N : ℤ) • B' - C) = (N : ℚ) • intToRat B' - intToRat C := by rw [intToRat_sub, intToRat_smul, Int.cast_natCast]
  have hScaledSubCondition : IsInfinitesimallySymplectic ((N : ℤ) • B' - C) := by
    rw [← isInfSymplectic_cast_iff, hMapScaledSub]
    have a : symplecticMap g ((N : ℚ) • intToRat B') = 0 := mem_iff_forall_constraint.1 hScaledBMem _ (Or.inl rfl)
    have b : symplecticMap g (intToRat C) = 0 := n.2.1 _ hC
    have : symplecticMap g ((N : ℚ) • intToRat B' - intToRat C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have hScaledSubCommutes : ∀ Y ∈ 𝔩, intToRat ((N : ℤ) • B' - C) * Y = Y * intToRat ((N : ℤ) • B' - C) := fun Y hY => by
    rw [hMapScaledSub, ← sub_eq_zero]
    refine trace_form_nondegenerate h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ hScaledBMem Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := hDenominatorSpec _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • intToRat B' - intToRat C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : monoElt (intToRat ((N : ℤ) • B' - C)) A = 0 := mem_iff_forall_constraint.1 hA _ (Or.inr ⟨_, hScaledSubCondition, Or.inr ⟨hScaledSubCommutes, rfl⟩⟩)
  rw [commutatorMap_apply, hMapScaledSub, e] at z
  refine hScale12 (U := 𝔩.toSubmodule) hD (hScale12 hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * intToRat C - intToRat C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem conj_commutator_identity {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (hUV4 : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (hVU4 : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have hInvMul4 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, hUV4, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, hUV4, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, hVU4, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, hUV4]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, hUV4, hInvMul4,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem widthFactor (h5 : SpecialLieStructure) (hMinimalLie2 : MinimalLieDomainProperties) (c0 : ArithmeticComputability) (c2 : hTwoLeC) (integral_kernel_lifting2 : IntegralKernelLifting) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) : ValuativeCertificate := by
  intro g M 𝒯 ρ x' x u 𝔩 liePrime B l mk ht gen hx' hPolysMappingInto ht' mono
  obtain ⟨⟨u', mk', hu'⟩, hInverseSpec⟩ := c0 g ρ x' x u mk
  have hExistsBeta : ∀ δ ∈ diagonal_equalizer_stable g M, act2 δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : SubFamily g, CongruentMod N (u N * δ.1) (β.1 * u N) ∧
      HasBoundedDuplicationModel (intToRat β.1) 𝔩 𝔩 ∧ ∀ z : MatrixFamily g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → intToRat β.1 * z = z * intToRat β.1 := by
    intro δ hδ hB N hN
    have hFourNPos : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := hPolysMappingInto _ hFourNPos _ hB
    obtain ⟨β, rfl, cβ⟩ := hInverseSpec δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → CongruentMod K (u K * δ.1) (β.1 * u K) := fun K a b =>
      matrix_congr_trans (congrMod_mul (matrix_congr_symm (congr_of_dvd_level mk m₁ hFourNPos b c₁)) (matrix_congr_refl _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := matrix_congr_iff_exists_smul.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := matrix_congr_iff_exists_smul.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have hGatherBetaEq : gatherAt 4 β.1 = gatherAt 4 (u 4) * gatherAt 4 δ.1 * gatherAt 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (theta_group_congr_sign_four l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [matrix_congr_iff_exists_smul] at h ⊢ <;> rw [hGatherBetaEq, h] <;> simp [e2]
  have hSubmoduleRelation : IsModularlyIntertwined u liePrime.toSubmodule (lieConstraintSubmodule 𝔩) := by
    intro N hN A hA
    have hACondition : IsInfinitesimallySymplectic A := isInfSymplectic_cast_iff.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := exists_denom_bound c
    have hCommRepr : ∀ Y : MatrixFamily g ℤ, IsInfinitesimallySymplectic Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply intToRat_injective
      simp only [intCast_matrix_sum, intToRat_smul, intToRat_sub, rat_matrix_mul, ad _ (isInfSymplectic_cast_iff.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : MatrixFamily g ℤ, IsInfinitesimallySymplectic Y → ∀ K, 0 < K → ∃ β : Fin n → SubFamily g, (∀ i, HasBoundedDuplicationModel (intToRat (β i).1) 𝔩 𝔩 ∧
        ∀ z : MatrixFamily g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → intToRat (β i).1 * z = z * intToRat (β i).1) ∧ ∃ Z : MatrixFamily g ℤ,
        ((F * 2 : ℕ) : ℚ) • monoElt (intToRat Y) (intToRat (u K * A * u' K)) - (K : ℚ) • intToRat Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (intToRat (β i).1 * intToRat Y * (intToRat (β i).1)⁻¹ - intToRat Y) := by
      intro Y hY K hK
      choose β hβ using fun i => hExistsBeta (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (gatherAt K) (hCommRepr _ (isInfSymplectic_add_J_transpose (u' K * Y * u K)))
      have w : gatherAt K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (gatherAt K (u' K) * gatherAt K Y * gatherAt K (u K)) := by
        have j : gatherAt K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := mapMatrix_symplecticForm _
        have t : gatherAt K (u' K * Y * u K)ᵀ = (gatherAt K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (gatherAt K) _ (J (Fin g) ℤ), map_mul (gatherAt K) (J (Fin g) ℤ), j, t,
          J_transpose_J_of_isInfSymplectic (isInfSymplectic_reduce_conj mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := conj_commutator_identity (gatherAt K (u K)) (gatherAt K (u' K)) (gatherAt K A) (gatherAt K Y) (fun i => gatherAt K (δ i).1)
        (fun i => gatherAt K (δ i)⁻¹.1) (fun i => gatherAt K (β i).1) (fun i => gatherAt K (β i)⁻¹.1) _ _
        (by simpa using matrix_congr_iff_exists_smul.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, symplectic_inv_mul_val, map_one])
        (by simpa using matrix_congr_iff_exists_smul.1 (hu' K hK).1) (fun i => by rw [← map_mul, symplectic_val_mul_inv, map_one])
        (fun i => by simpa using matrix_congr_iff_exists_smul.1 (hβ i).1) e
      have cg : CongruentMod K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [matrix_congr_iff_exists_smul]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, hDataZ⟩ := exists_diff_of_congr cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at hDataZ ⊢
      simp only [intCast_matrix_sum, intToRat_smul, intToRat_sub, rat_matrix_mul] at hDataZ
      simp only [rat_matrix_inv, commutatorMap_apply]
      rw [← hDataZ]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := controlled_approx_of_same_point integral_kernel_lifting2 (constraintSet 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => exists_lift_of_reduced_symplectic (isInfSymplectic_reduce_conj mk hK (hu' K hK).2.1 hACondition)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, rat_matrix_inv, mul_assoc, ← rat_matrix_mul, symplectic_val_mul_inv, rat_matrix_one, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, combinedFactorialBound⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, mem_iff_forall_constraint.2 hC, ?_⟩
    have a := congrMod_mul (congrMod_mul (matrix_congr_symm (mk.action_entry_compatible N _ p d)) (matrix_congr_refl N A)) (matrix_congr_of_dvd d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact matrix_congr_trans (matrix_congr_symm a) (congrMod_mul combinedFactorialBound (matrix_congr_symm (mk.action_entry_compatible N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, combinedFactorialBound⟩ := (finiteness_branch_of_auxiliary_results g u mk.action_entry_compatible (exists_right_inverse_mod c0 mk) _ _ hSubmoduleRelation).2.2 N hN A (((hMinimalLie2 g liePrime x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, combinedFactorialBound⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact commutator_mem_of_mem_diagram h5 ht.1 ha hb

end CongruenceAndGaloisLifting
end Siegel2
