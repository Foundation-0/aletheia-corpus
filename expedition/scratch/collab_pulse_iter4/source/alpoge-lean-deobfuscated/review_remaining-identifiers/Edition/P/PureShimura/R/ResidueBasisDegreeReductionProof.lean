/- Reading edition
Derives the explicit bounded residue basis degree statement from the core local network
bound together with block and boundary hypotheses.
-/

import P.PureShimura.I.IntegerLiftFromReduction
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitWeightBasisStatements
import P.PureShimura.L.LocalNetworkCoreBound
import P.PureShimura.C.CentralizerLiftHeightBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SubmoduleModel
open Matrix Finset NormedSpace Filter Topology
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator IsReduced2 AdmissibleExtension ExponentVector)
open SubdataAndModularForms (hPolar queryKey neatCompatibleMonoid GaussianFiltrationData nearTwistedFixedPoint)
open SubdataAndModularForms.A
variable {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z A B : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {g h : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ}
open ModularFunctionBounds.GaloisTransferData
theorem bounded_residue_basis_reduction_holds : boundedResidueBasisDegreeReduction := by
  intro _ _ hFirstHyp _ hSecondHyp hThirdHyp n m
  obtain ⟨c, hc⟩ := network_bound_core hFirstHyp hSecondHyp n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, hPairSpec⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, hIndexSpec, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have hIntegralPower := fun b => mem_subring_of_mem_span_pow (x := b) (R := graphPoint.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.level2 3, ∃ G, Lift ρ ψ a (graphPoint γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, hLeMul3⟩ := ((L.canonical_heights_holds3 D 3).1 γ).1 u
    choose C hC using hLeMul3
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := exists_lift11 p _ (hThirdHyp D (queryKey γ) 1 R.cut.1 ((L.canonical_heights_holds3 D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [queryKey, e1, k]))
    rw [show realSquareMatrix (queryKey γ) = graphPoint γ.1 from cast_intMatrix _] at v
    have := pow_span_conj_congruence (k := 1) (r := 3) (d := d) (j := m * m + 1) v (inv_mul_and_det p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, intMatrix_mulVec_cast, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨exists_lift11 p, fun x => posDef_condition_transfer p R.cut.2.1 hPairSpec, fun B α j ⟨u1, hLeMul3, hAlphaCond⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := exists_lift11 p _ hLeMul3
    obtain ⟨hVectorCond, hVectorSum, -⟩ := inv_mul_and_det p v
    obtain ⟨k, hK6, k1_2, k2⟩ := denomBound_exists_scaled_lift hAlphaCond
    obtain ⟨r, hRPos, r1, r2⟩ := denom_bound_iff_smul_mem_int_range.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, hInvSpec⟩ := p.inv j
    have hRealCommute : Commute (realSquareMatrix (e j)) (realSquareMatrix a) := Commute.map e2.symm ratMatrixToRealHom
    have hm : Δ.natAbs • r • realSquareMatrix (e j) ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (hRealCommute.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (hIntegralPower _ (W.mem i).2.1)
      rw [← h, trace_intCast2, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, hBCond, hBSpec⟩ := pow_span_conj_congruence (k := k) (r := 1) (d := d) v hVectorCond (.inr rfl) (fun v => let ⟨y, h⟩ := k2 v; ⟨y - v, by
      rw [ratMatrix_mulVec_cast, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← ratCast_smul, ← h]
      exact funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer]⟩) (Δ.natAbs • r • realSquareMatrix (e j)) (j := m * m + 1) hm
    have hScaledConjugateMemSpanPow : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * realSquareMatrix (e j) * A⁻¹) ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ hBSpec) (add_mem hm (nsmul_mem hBCond 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have hScalePos : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have hScaleBound : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at hScaledConjugateMemSpanPow hScalePos hScaleBound
    obtain ⟨Y, hY⟩ := hIntegralPower _ hScaledConjugateMemSpanPow
    have hScaledYEqConjugate : realSquareMatrix ((N : ℚ)⁻¹ • Transfer4.queryKey Y) = A * realSquareMatrix (e j) * A⁻¹ := by
      rw [realSquareMatrix_eq_cast, map_smul, ← realSquareMatrix_eq_cast, cast_intMatrix, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hScalePos.ne')]
    have hRightMulA := (congrArg (· * A) hScaledYEqConjugate).trans ((mul_assoc _ _ _).trans ((congrArg _ hVectorCond).trans (mul_one _)))
    refine ⟨_, ⟨A, v, hRightMulA⟩, denom_bound_iff_smul_mem_int_range.2 ⟨N, hScalePos, hScaleBound, hScaledYEqConjugate ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨hFirstCond, hSum8, -⟩ := inv_mul_and_det p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul ratMatrixToRealHom (queryKey γ) α).trans (congrArg (· * realSquareMatrix α) (cast_intMatrix γ.1)))).mpr
      (mul24 g1 v), ?_⟩
    let C := fun b => Commute b (realSquareMatrix a) ∧ ∀ x, t j *ᵥ x = x → Commute b (rhoCombination ρ (countable_algebraicClosure_rat (α *ᵥ x)))
    have hActEqOfIntertwine : ∀ {G G' u v : SquareMatrix m ℝ} (i : G' * G = 1), G * u = v * G → powAct i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, powAct hVectorCond (rhoCombination ρ (countable_algebraicClosure_rat x)) = rhoCombination ρ (countable_algebraicClosure_rat (α *ᵥ x)) := fun x => hActEqOfIntertwine hVectorCond (ratMatrix_mulVec_cast α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (powAct hVectorCond (realSquareMatrix (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', powAct hVectorCond b' = b := ⟨A⁻¹ * (b * A), hActEqOfIntertwine hVectorCond (by rw [← mul_assoc, hVectorSum, one_mul])⟩
      have hActInjective : Function.Injective (powAct hVectorCond) := fun x y h => (IsUnit.of_mul_eq_one _ hVectorSum).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ hVectorCond).mul_right_cancel h)
      refine Commute.map (mem_of_rational_intertwiners (W := LinearMap.eqLocus (.mulRight ℝ (realSquareMatrix (e j))) (.mulLeft ℝ (realSquareMatrix (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.lieCenter j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) ratMatrixToRealHom) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map hActInjective ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map hActInjective ?_⟩))) _
      exacts [(congrArg _ (hActEqOfIntertwine hVectorCond v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (realSquareMatrix_sum_smul x)).trans (c0 x))).mpr (k.2 x u)]
    have hCastGammaMulInv : queryKey γ * queryKey γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := mul_inv_cancel2 u1
    have := idempotent_fixed hIntegralPower (powAct hFirstCond) g2 hScalePos hScaledConjugateMemSpanPow ((map_mul (powAct hVectorCond) _ _).symm.trans (congrArg _ ((map_mul ratMatrixToRealHom _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (hActEqOfIntertwine hVectorCond v.2.1)).mp (hRealCommute.map (powAct hVectorCond)), fun x u => (congrArg _ ((congrArg _ (realSquareMatrix_sum_smul x)).trans (c0 x))).mp
            ((Commute.map ((hInvSpec x).1 u).symm ratMatrixToRealHom).map (powAct hVectorCond))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (hActEqOfIntertwine hFirstCond g1.2.1)).mp (ih.1.map (powAct hFirstCond)), fun x u => (congrArg _ (hActEqOfIntertwine hFirstCond ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * queryKey γ⁻¹ * α) *ᵥ x) ?_).map (powAct hFirstCond))⟩
          · rw [← cast_intMatrix, ratMatrix_mulVec_cast, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => rhoCombination ρ (countable_algebraicClosure_rat (b *ᵥ x)) * G) ((congrArg (· * α) hCastGammaMulInv).trans (one_mul α))
          · have := congrArg (α⁻¹ * queryKey γ⁻¹ * · * queryKey γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (queryKey γ⁻¹) (queryKey γ), ← mul_assoc (queryKey γ) (queryKey γ⁻¹), ← mul_assoc α⁻¹ α, hCastGammaMulInv, mul_eq_one_comm.1 hCastGammaMulInv,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← hRightMulA, hScaledYEqConjugate, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ hFirstCond).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨hFirstCond, hSum8, hGroupAux⟩ := inv_mul_and_det p g1
  have hTwoLeXAddTwo : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : SquareMatrix m ℚ}, Commute (realSquareMatrix b) (realSquareMatrix c) → b * c = c * b := Commute.of_map ratMatrixToRealHom_injective
  obtain ⟨κ, ⟨A, hA⟩, hK6, k1_2, k2⟩ := mem_span_words hTwoLeXAddTwo (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i hSum8 g1.2.1 hGroupAux
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (mem_subring_of_mem_span_pow (R := Subring.centralizer {realSquareMatrix a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (commute_productMultiplicity_a p _).symm.smul_right _]) u) _ rfl).symm, hIntegralPower b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (hIntegralPower b u) (nsmul_mem (hIntegralPower b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← cast_intMatrix] at h n ⊢
      exact (kerFixedField p.cm.2.2.2.1 (R.hCommutant2 _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (productMultiplicity_single (ρ := ρ) k ▸ commute_productMultiplicity_a p _)).symm)
        fun z => n (z ▸ map_zero ratMatrixToRealHom)).map ratMatrixToRealHom) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (matrixCentralizer v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (matrixCentralizer v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (matrixCentralizer v) s b).symm⟩
      refine (invariant_subspace_trivial p hPairSpec R.hCommutant2 _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := matrixCentralizer u))
        have := h (realSquareMatrix b) (Commute.map (m a rfl).symm ratMatrixToRealHom)
        rw [show (fun i => (v i : ℝ)) = countable_algebraicClosure_rat (matrixCentralizer v) from funext fun _ => (Rat.cast_intCast _).symm, ratMatrix_mulVec_cast, show b *ᵥ matrixCentralizer v = matrixCentralizer u from e,
          show countable_algebraicClosure_rat (matrixCentralizer u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : matrixCentralizer v = 0) i)
  have a1 : Transfer4.queryKey A * a = a * Transfer4.queryKey A := cm (by rw [cast_intMatrix, hA]; exact Commute.mul_left g1.2.1 (k1_2 _ (.refl _)).symm)
  have a2 : ∀ x, realSquareMatrix (Transfer4.queryKey A) * rhoCombination ρ x = rhoCombination ρ (graphPoint γ.1 *ᵥ x) * realSquareMatrix (Transfer4.queryKey A) := fun x => by
    rw [cast_intMatrix, hA, mul_assoc, ← (k1_2 _ (commute_productMultiplicity_a p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := Transfer4.queryKey A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', Transfer4.queryKey A * s = s' * Transfer4.queryKey A → ∀ x ∈ LinearMap.ker (Transfer4.queryKey A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (Transfer4.queryKey A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (invariant_subspace_trivial p hPairSpec R.hCommutant2 _ (st a a a1) fun k => st _ (∑ l, (queryKey γ *ᵥ Pi.single k 1) l • ρ l) (ratMatrixToRealHom_injective ?_)).elim (fun z => v0 (z.le v1))
      fun z => hK6 ((IsUnit.of_mul_eq_one _ hSum8).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← realSquareMatrix_eq_cast, ← realSquareMatrix_eq_cast, ← realSquareMatrix_eq_cast, realSquareMatrix_sum_smul, ← productMultiplicity_single, a2, ← ratMatrix_mulVec_cast, show realSquareMatrix (queryKey γ) = graphPoint γ.1 from cast_intMatrix _,
        show countable_algebraicClosure_rat (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [countable_algebraicClosure_rat, h]]
    · rw [← hA, ← cast_intMatrix, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), realSquareMatrix_eq_cast, map_zero]
  have hRealPsiMulInv : realSquareMatrix ψ * realSquareMatrix ψ⁻¹ = 1 := (map_mul ratMatrixToRealHom _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have hScaledLieSpec := L.exp_mul_exp_neg ((Real.pi / 2) • doubledPeriodMatrix ρ z x)
  have := (trace_bound_of_linear_approach (y := exp (-((Real.pi / 2) • doubledPeriodMatrix ρ z x)) * (realSquareMatrix ψ⁻¹ * (κᵀ * realSquareMatrix ψ)) * expPeriod ρ z x) i (by
    simp only [← hIndexSpec, ← mul_assoc, mul_assoc (realSquareMatrix ψ) _ (exp _), hScaledLieSpec, hRealPsiMulInv, mul_one, one_mul]) hTwoLeXAddTwo k2).trans
      (pow_le_pow_of_le6 hTwoLeXAddTwo (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (k1_2 _ (commute_copyTailWeight p (.refl _) (commute_productMultiplicity_a p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hScaledLieSpec, one_mul,
    ← g1.1] at this
  rw [show ∀ b : SquareMatrix m ℚ, (b.trace : ℝ) = (ratMatrixToRealHom b).trace from fun b => by simp [ratMatrixToRealHom, trace], map_mul, map_mul, map_mul, ratMatrixToRealHom_transpose, ← realSquareMatrix_eq_cast (Transfer4.queryKey A),
    cast_intMatrix, hA]
  simpa only [transpose_mul, mul_assoc, realSquareMatrix_eq_cast, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end PureShimura2.ModularFunctionBounds.SubmoduleModel
