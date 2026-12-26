/- Reading edition
Provides an exponential block instance and states effective versions of the bounded
integral kernel construction and the three-term height bound for integer matrices.
-/

import P.PureShimura.T.TensorBoundsAndIntegralKernels
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.EffectiveLatticeSumAndKernelBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instWeighted {Sₜ SourceSpace} {IndexType2 : Type} {weightFn4 : IndexType2 → ℝ} {n : IndexType2 → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) SourceSpace := instApprox
local instance PureShimuraBounds2.WeightedTensor.expTwoPiIBlockInstance {Sₜ SourceSpace} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) SourceSpace := instApprox
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G.I
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Filter Topology
open W (FrameworkConditions norm2 isIrreducibleDatum)
open NormedSpace (exp)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear)
open scoped N.NilpotentOrbitDegeneration
open Complex hiding exp
open P (base_point_mem_domain integral_automorph_props)
open B (DegreeBoundCondition LayeredIndex intCast_map_mul unitBound3)
variable {D : Datum2} {T : ℝ} {x : Vec2 D.n ℝ} {P : IntGL D.n} {F F' : SquareMatrix D.n ℝ}
theorem effective_integral_kernel_bound (z : IntegralKernelBasisBounds) (n ν j : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition ν).conj2 (PureShimuraBounds2.WeightedTensor.Condition j))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 10) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D : Datum2) (T N m : ℕ) x P (u : Fin m → Vec2 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → BoundedSubdatumReduction D x P T → (∀ i, hPolar D x (frameZeroSet (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ EntriesBounded2 (W.map (Int.castRingHom ℝ) * rho2 (Fin N) (hgZero2 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × Vec2 D.n ℤ, W * killingTensorPairing D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × Vec2 D.n ℤ, w ᵥ* (killingTensorPairing D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := bounded_kernel_basis_effective z ν
  refine ⟨(n + (j + 1 + 1 + hIdem4 n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := height_bound_of_offdiag s.1
  obtain ⟨d, W, hWidthBound, hTwoMulDistLe, ternaryWeights, hScaleLe, hAddBound⟩ := z _ _ (fun e : Fin m × Fin D.n => rho2 (Fin N) P⁻¹.1 *
      (killingTensorPairing D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * rho2 (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + hIdem4 n) + 1 + 1)) l'' fun e I J => by
    have k := mul_le_pow_add5 t (domainPairMatrix_eq_quadForm x _ ▸ q e.1) (s.one2 e.2) (C.nonneg8 _)
    have k1_2 := tensor_sum_entry_bound (κ := Fin N) (X := hgZero2 ℝ P⁻¹ * (ad D.L ℝ ⁅frameZeroSet (u e.1), coordinateVector2 P e.2⁆ * hgZero2 ℝ P)) (fun a b => exists_fourth_roots t (by
      rw [partitionEntropy, ← mulVec_mulVec, ← basis_eq_mulVec_single]
      exact s.projective_chart_result_of_embedding l ((C.weightedProductSum _ _).trans (mul_le_pow_add5 t ((C.weightedProductSum _ _).trans k) (s.one2 b) (C.nonneg8 _))) a) le_rfl) I J
    replace k1_2 := k1_2.trans (mul_le_pow_add5 t (natCast_le_pow2 ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have k2 := (mul_le_of_le_one_right (abs_nonneg _) (one_entry_bound I J)).trans (exists_fourth_roots t (j := n + (j + 1 + 1 + hIdem4 n) + 1) ((C.sq_le_mul_self _ _).trans k)
      (by omega))
    have r : ∀ v : Vec2 D.n ℤ, Int.castRingHom ℝ ∘ v = frameZeroSet v := fun v => funext fun i => (castIntVec_apply v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, map_rho2, map_rho2, map_killingTensorPairing, r, r, ← basis_eq_cast_transpose_row, killingTensorPairing, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← tensorPow_mul_derivation_comm (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (cast_integral_matrix_inv_products P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (rho_mul_rho_inv3 ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (add_bound t ((abs_add_le _ _).trans (add_bound t k1_2 k1_2)) ((abs_mul _ _).trans_le k2))
  have hMulInv : rho2 (Fin N) P.1 * rho2 (Fin N) P⁻¹.1 = 1 := by rw [← tensorPow_mul2, P.mul_inv, rho_one]
  refine ⟨d, W * rho2 (Fin N) P⁻¹.1, hWidthBound, fun a b => ?_, fun e => ?_, vecMul_injective_mul_rho hScaleLe _, fun w k => ?_⟩
  · rw [Matrix.map_mul, map_rho2, Matrix.mul_assoc, show _ * rho2 (Fin N) (hgZero2 ℝ P) = 1 from rho_mul_rho_inv3 ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_bound t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast hTwoMulDistLe a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * rho2 (Fin N) P⁻¹.1) (ternaryWeights (e.1, i))
    simp only [Matrix.mul_assoc, hMulInv, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, hvSpec⟩ := hAddBound (w ᵥ* rho2 (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, map_rho2, vecMul_vecMul, ← mul_assoc, rho_mul_rho_inv3, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, map_rho2, ← vecMul_vecMul, ← hvSpec, vecMul_vecMul, rho_mul_rho_inv3, vecMul_one]⟩
theorem effective_three_term_bound (nu : NumericalDomainBounds) (n ν c : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition ν).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (a : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 ((PureShimuraBounds2.WeightedTensor.Condition ν).conj2 (PureShimuraBounds2.WeightedTensor.Condition c))) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (e : ℕ) => ∀ (D : Datum2) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → BoundedSubdatumReduction D x P T → EntriesBounded2 (W * rho2 (Fin N) (hgZero2 ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : SquareMatrix D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : SquareMatrix d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → EntriesBounded2 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → hasFamilySizeWithAdvice D p → hasFamilySizeWithAdvice D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * rho2 (Fin N) p * rho2 (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * rho2 (Fin N) k * rho2 (Fin N) F * L) ofRealHom) →
      j ^ 2 * SubdataAndModularForms.rho2 D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ EntriesBounded2 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have hHeightEq5 : ∀ i, PureShimuraBounds2.WeightedTensor.FieldInequalityAt (PureShimuraBounds2.WeightedTensor.Condition (ν + (ν + c + i * n))) (PureShimuraBounds2.WeightedTensor.Condition (b i)) 0 := fun i => PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq (congrFun hb i)
  refine ⟨ν + b (hIdem4 n) + b (hIdem4 n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + hIdem4 n),
    fun D T x P N d W l l1 hRoutingLower hRoutingCountLe d0 s w Z F p k L R ℓ σ j G y m hF hL hRelMass hPlaceParams hSigmaNonneg hShiftedRoot rk hDerivAlgMap hR hComplexSum e1 e2 hDualPairing => ?_⟩
  have t := s.2.1
  have hNormBound : ∀ g (u : ℝ) i, hasFamilySizeWithAdvice D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (hDist7 P j) (hDist7 P j) ≤ u ^ i) →
      EntriesBounded2 (W * rho2 (Fin N) g * rho2 (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have hLeMul3 := t.trans v
    have := entriesBounded_mul hLeMul3 hRoutingLower (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (tensor_power_entry_bound hLeMul3 l1 (A := hgZero2 ℝ P⁻¹ * (g * F))
      fun a b => exists_fourth_roots hLeMul3 (by
        rw [partitionEntropy, ← mulVec_mulVec]
        exact (projective_chart_result_of_embedding (r.2 y m) _ a).trans (by rw [hodge_form_aut_invariant r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← tensorPow_mul2, ← mul_assoc, (cast_integral_matrix_inv_products P).1, one_mul, tensorPow_mul2, ← Matrix.mul_assoc] at this
    exact hb ▸ entriesBounded_mul hLeMul3 hRoutingLower this hL hRelMass
  have k1_2 := one_le_scaled_entry_bound d0 Z hComplexSum hR (hNormBound k T _ rk le_rfl (hDerivAlgMap ▸ (s.dualValuation l).2)) e2
  have k2 := mul_le_mul_of_nonneg_left (mul_le_pow_add5 t (mul_le_pow_add5 t (mul_le_pow_add5 t (natCast_le_pow2 hRoutingLower t) (le_refl (T ^ b (hIdem4 n))) (by positivity))
    (le_refl (T ^ b (hIdem4 n))) (by positivity)) (natCast_le_pow2 (Nat.factorial_le hRoutingCountLe) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace k2 := (k1_2.trans_eq (by ring)).trans k2
  obtain ⟨hNu, r1, -, r2, -⟩ := nu D l _ (hShiftedRoot.2 y m) x s.1
  have q0 : 0 ≤ domainSeparation D x (p *ᵥ y) := (domainPairMatrix_eq_quadForm _ _).ge.trans' ((height_bound_of_offdiag s.1).nonneg8 _)
  have a1 : 1 ≤ T ^ (ν + b (hIdem4 n) + b (hIdem4 n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (hIdem4 n) + b (hIdem4 n) + ν.factorial) = A, SubdataAndModularForms.rho2 D (p *ᵥ y) x = ρ, domainSeparation D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have hHeightEq5 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hu
  have hURhoEq : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, hDualPairing]; field_simp
  have hURhoLe : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right hNu.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have hTLeURho : T ≤ u * ρ := hURhoEq ▸ le_mul_of_one_le_right (by linarith) k2
  have v := hTLeURho.trans hURhoLe
  have hLeMul3 := t.trans v
  have hSqLeU : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have hDeltaLeU : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) hNu
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at hDeltaLeU
  have hMainBound := add_bound hLeMul3 (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (exists_fourth_roots hLeMul3 ((Real.sq_sqrt q0).trans_le (hDeltaLeU.trans
    (mul_le_pow_add5 hLeMul3 (natCast_le_pow2 le_rfl hLeMul3) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hSigmaNonneg]
  refine (mul_le_mul_of_nonneg_left (hNormBound p u _ hShiftedRoot v (fun j => (domainPairMatrix_eq_quadForm _ _).ge.trans ((r2 _).trans (mul_le_pow_add5 hLeMul3 ((pow_le_pow_left₀
    (by positivity) hMainBound _).trans_eq (pow_mul _ _ _).symm) ((domainPairMatrix_eq_quadForm _ _).trans_le (((s.dualValuation l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((domainPairMatrix_eq_quadForm _ _).ge.trans' ((height_bound_of_offdiag s.1).nonneg8 _))))) a i) hSigmaNonneg.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact mul_le_pow_add5 hLeMul3 le_rfl ((le_abs_self _).trans (exists_fourth_roots hLeMul3 hSqLeU le_rfl)) (by positivity)
end PureShimura2.EntrywiseAnalyticAt.G.I
