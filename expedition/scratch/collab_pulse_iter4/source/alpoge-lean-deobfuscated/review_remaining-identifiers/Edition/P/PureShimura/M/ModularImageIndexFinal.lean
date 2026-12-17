/- Reading edition
Derives the finite index statement for modular images from deep congruence, p-adic coset
counting, lifting, arithmetic group and divisor count inputs.
-/

import P.PureShimura.M.ModularImageFiniteIndexAssembly
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ModularImageIndex
open Matrix Finset LevelBoundAlgebraic LiftedCellExistence
open E (ComplexSubfield)
open W (reindexRat)
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
end
section
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
end
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s}
theorem modularImageFiniteIndex_holds [PureShimuraBounds2.T.Sc] (lim : TaggedLimitProperty) (step_of_residuePowerLifting : PureShimura2.PadicLevelBounds.T.DeepCongruenceInPGroup) (left_independent_input_proof : PadicCosetCountBound) (ex : ResiduePowerLifting) (arithmetic_group_properties_hold : arithmeticGroupFacts) (divisor_bound_holds : PureShimura2.PadicLevelBounds.T.divisorCountBounds) : PureShimura2.PadicLevelBounds.T.ModularImageFiniteIndex := by
  intro C₃ c c₁
  obtain ⟨C₀, step_of_residuePowerLifting⟩ := step_of_residuePowerLifting c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, step_of_residuePowerLifting⟩ := step_of_residuePowerLifting C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace step_of_residuePowerLifting := step_of_residuePowerLifting D D' i q s τ q₁ κ
  have hFamilyCondition := s.proj2.1.fa.2.2.1
  choose Φ hΦ using fun l : pairConsistencyIndicator => (ex _ _ _ _ _ κ.b hFamilyCondition).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : SquareMatrix D.n ℤ, A.map Int.cast = X ∧ ∀ l : pairConsistencyIndicator, ∃ k, Control (padicVal l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    RationalPeriodMap (padicVal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - height_mul2 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨entryBound_one, entryBound_one⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [height_mul2]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, k1_2, k2, hLower8⟩ := a l
    obtain ⟨k', k1', hMappedFactorMem, hFactorBound⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ mul26 k1_2 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem k2 hMappedFactorMem, ?_⟩
    rw [show (k * k').1.1 - height_mul2 _ (A * B) = k.1.1 * (k'.1.1 - height_mul2 _ B) + (k.1.1 - height_mul2 _ A) * height_mul2 _ B by
      rw [show height_mul2 ℚ_[l] (A * B) = height_mul2 _ A * height_mul2 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact RationalPeriodMap.add (by simpa only [one_mul] using k1_2.1.mul hFactorBound one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using hLower8.mul (intMatrix_bounded_one B) (norm_nonneg _) one_pos.le)
  · rintro R r2 hRCondition γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨hGammaImageCondition, hLocalGammaBounds⟩ := (((arithmetic_group_properties_hold D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, hGammaRelation⟩ := exists_lift_arith_element κ.b arithmetic_group_properties_hold ex hFamilyCondition hGammaImageCondition
    obtain ⟨y, hy, γ, hγ, e⟩ := hRCondition (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, k1_2, k2, hLower8⟩ := a l
      obtain ⟨hLocalEntryBound, hLocalMatrixBound, -⟩ := (mem_width_iff (norm_nonneg _)).1 (hLocalGammaBounds l)
      have hMatrixDiffBound : RationalPeriodMap (padicVal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (height_mul2 _ A - (shiftedCoordEval l (std_properties γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := conj_mem_level_subgroup κ.g l (mul_mem (inv_mem k2) p₀) (hom_maps_width κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, hLocalEntryBound⟩⁻¹ * k)
        ((mem_width_iff (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ mul26 ⟨hLocalMatrixBound.2, hLocalMatrixBound.1⟩ k1_2 one_pos.le one_pos.le, by
          have := hLocalMatrixBound.2.mul (hLower8.add hMatrixDiffBound) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, hLocalEntryBound⟩).1 = shiftedCoordEval l γ₁ from Units.ext ((hΦ l _).1.trans (hGammaRelation l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem k2) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (std_properties γ₀).1 = (std_properties γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ hRho h
  choose ϱ li _ using fun l : pairConsistencyIndicator => lim D Γ ρ l (τ.v l) hRho
  have hLocalComapBound : ∀ (l : pairConsistencyIndicator) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (congruenceSubgroup3 D.L (padicVal l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := left_independent_input_proof _ D.L l 0 j
    have := stepIndex (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((mem_width_iff (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (dim_le_bound κ) 2)
  classical
  have key : ∀ l : pairConsistencyIndicator, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := hLocalComapBound l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        step_of_residuePowerLifting l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := hLocalComapBound l (3 * κ.M.factorization l) (by nlinarith only [level_factorization_le_outside κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        hom_maps_width κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have hNPos : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, hIndexAtZero⟩ := divisor_bound_holds 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((pow_le_pow_mul3 (abs_le_bound le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.quarterMin.2.1 _) (prod_pow_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (hIndexAtZero _ hNPos).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (hIndexAtZero _ hNPos).2).trans (Nat.le_mul_of_pos_left _ κ.b.quarterMin.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, hNPos.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((mem_width_iff (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨entryBound_one, entryBound_one⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, norm2 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact entryBound_one.add (neg4 (intMatrix_bounded_one _))
end PureShimura2.PadicLevelBounds.ModularImageIndex
