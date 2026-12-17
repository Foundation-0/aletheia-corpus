/- Reading edition
Generalizes the integral congruence lift to arbitrary modulus and chains the inverse,
height and tower inputs into the torsion rigidity consequence.
-/

import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.SpecialPoints.C.CongruenceRigidityForTorsion

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.B.TorsionRigidity
open Matrix Finset HermitianTransfer HermitianTransfer.B HermitianTransfer.ConjugationAction
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie SymplecticIndex TensorMatrix domain2 siegelProof toR intToRat IsAdmissibleExtension coefficientNorm2 GramDeterminantBounds hCoordBounds LocalUniformization SpecialLieStructure BlockLieProducts LieDomainTransportByIsomorphism TorsionMatrixCompatibility CongruentMod PrimePowerOrbitLocalSpec map_mem2 IsReduced3)
open Siegel4 (IsPlaneNorm graphPoint)
open Siegel4.LevelCongruenceNormalizes (castMatrix_mul5 castMatrix_inv_mul4 isNearInteger_conj isNearInteger_inv)
open GrowthBounds (ScaleAtLeast65536 E Le le_E_succ_of_Le up le_E_of_le)
open PureShimura2 (LieLattice2 periodPoints2 sameValueAt)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem exists_integral_lift_mod (exists_singleton_norm_lower_bound : hCoordBounds) (lin : BoundedGeneralizedInverse) {L : LieLattice2 n} {J₀ : Fin n → ℝ} {c : PeriodRepresentation L J₀ g m} (h₀ : J₀ ∈ periodPoints2 L) {R : ℕ} (b : ScaleAtLeast65536 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, HeightAtMost2 R (c.ρ i a b)) (h2 : ∀ i a b, HeightAtMost2 R (c.z i a b)) {a : SubFamily g}
    (z : a ∈ arithmeticSubgroup c.logHeight2) (h : CongruentMod (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, sameValueAt M X 1 ∧ UniformPowerComparison c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (SymplecticIndex g × SymplecticIndex g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have hAMulVec : ∀ u p, (A *ᵥ u) p = (rhoLinear ℚ c (u ∘ .inl) + zCombination ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, rho_linear_apply, central_linear_apply, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (rhoLinear ℚ c x + zCombination ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := rho_argument_eq_mod_centralizer c h₀ (central_commutes_rho c _) (central_commutes_rho c _) (Matrix.ext fun i j => (hAMulVec (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (hAMulVec _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (hAMulVec (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := exists_bounded_factorial_clear_denominators (f := fun p : Fin n × SymplecticIndex g × SymplecticIndex g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := exists_bounded_factorial_clear_denominators (f := fun p : Fin n × SymplecticIndex g × SymplecticIndex g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := Siegel2.ValuationGaloisDescent.matrix_congr_iff_exists_smul.1 h
  have r : ∀ j, c.ρ j = rhoLinear ℚ c (Pi.single j 1) + zCombination ℚ c 0 := fun j => by
    rw [map_zero, add_zero, rhoLinear, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), powAct ℝ a (toR (c.ρ j)) =
      rhoLinear ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + zCombination ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (mem_lie_span_iff_rho_add_central c _).1 ((((exists_singleton_norm_lower_bound g).2.2 c.logHeight2).2.1 (powAct ℚ a (c.ρ j))).1 (by
      rw [conj_act_cast_real]
      exact nz z _ (Submodule.subset_span ⟨_, (mem_lie_span_iff_rho_add_central c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : MatrixFamily g ℤ →+* MatrixFamily g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, powAct ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : height_mul2 ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have hConjExpand : powAct ℚ a (c.ρ j) = c.ρ j + (height_mul2 ℚ a * c.ρ j - c.ρ j * height_mul2 ℚ a) * height_mul2 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), cast_mul_inv, mul_one, add_sub_cancel, powAct_eq_conj]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [hConjExpand, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = height_mul2 ℚ a⁻¹ from rfl]
      generalize height_mul2 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← conj_act_cast_real, e, toR_add2, to_real_rho_linear, to_real_central_linear]
    refine congrArg (rhoLinear ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := conj_act_preserves_low_lift h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show rhoLinear ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem torsion_rigidity_chain (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (exists_singleton_norm_lower_bound : hCoordBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (map_arithmeticAction2 : LieDomainTransportByIsomorphism) (p : DomainPointsHaveHermitianLifts) (o : HermitianPointsHaveDomainLifts) :
    BoundedGeneralizedInverse → ThetaHeightBoundOfGeneratingSet → GrowthBounds.ExplicitProjectionEntryBound → PureShimuraBounds2.Ackermann2.uniformCongruenceLiftBound := by
  rintro lin hLinAux hCond D g m c R hRAux sz ⟨t, t0, t1, red⟩ τ hTauAux
  obtain ⟨N, n1, hNSpec⟩ := hLinAux D g m c R hRAux sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := hRAux
  obtain ⟨hSzLeft, hHeightR, h1, h2⟩ := sz
  have hHeightLift : ∀ {q}, HeightAtMost2 R q → HeightAtMost2 (E 1 R) q := fun h => ⟨le_E_of_le 1 h.1, le_E_of_le 1 h.2⟩
  have hAux := fun M a => exists_integral_lift_mod (M := M) exists_singleton_norm_lower_bound lin D.mem (b.E 1) (GrowthBounds.le_E_one_of_Le b ((((Le.pairSub hSzLeft).add (.pairSub hSzLeft)).mul ((Le.pairSub hSzLeft).add (.pairSub hSzLeft)) :
    Le 2 R _).mono)) (GrowthBounds.le_E_one_of_Le b (((Le.pairSub nR).add (.pairSub hHeightR) : Le 1 R _).mono)) (fun _ _ _ => hHeightLift (h1 _ _ _))
    (fun _ _ _ => hHeightLift (h2 _ _ _)) (a := a)
  have dl := fun δ τ => stabilizes_of_near_identity routing_lower_bound overflow_le_bucket_capacity hBlock5 map_arithmeticAction2 (hCond g t R b hSzLeft t0 t1) red (scaleFilter locUnif (base_point_corresponds c l1)) hNSpec (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have hE1E1Le : E 1 (E 1 R) ≤ E 16 R := up (GrowthBounds.E_comp 1 1 R).le
  have hE12Le : E 12 R ≤ E 16 R := up le_rfl
  have u4 := le_E_of_le 16 hSzLeft
  generalize E 1 (E 1 R) = x at hAux hE1E1Le
  generalize E 1 R = y, E 12 R = w at hAux dl u1 hE12Le
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (le_E_succ_of_Le (k := 16) b (rowSchedule u1 hE1E1Le hE12Le u4 n1)), fun M _ hMProp δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ arithmeticSubgroup c.logHeight2 := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (hTauAux x₀ hx).1 (e ▸ (hTauAux x' hx').1))
  replace h : CongruentMod (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := hAux M δ z h
  obtain ⟨X', -, hX'⟩ := hAux M δ⁻¹ (inv_mem z) (isNearInteger_inv h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((power_comparison_unique D.mem (mul37 hX hX') (by rw [mul_inv_cancel]; exact one3)).trans cast_integral_matrix_one.symm))
  have hReduction := is_aut_of_power_comparison D.mem l1 routing_lower_bound p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨hReduction, cg⟩, Subgroup.subset_closure ⟨hReduction, fun i j => (Int.natCast_dvd_natCast.2 hMProp).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := hTauAux _ (hReduction.2.subset ⟨y, hy, rfl⟩)
  have v2 := corresponds_of_power_comparison D.mem l1 routing_lower_bound p hX (hTauAux y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end PureShimuraBounds2.B.TorsionRigidity
