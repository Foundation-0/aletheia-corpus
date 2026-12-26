/- Reading edition
Combines entrywise bounds for tensor powers and Killing-form frames with integral kernel
estimates to produce bounded integer annihilators of tensor pairings and controlled
lattice sums.
-/

import P.PureShimura.T.TensorSumsAndPairingAnnihilators
import P.PureShimura.C.CuspNeighbourhoodLowerBounds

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
theorem entriesBounded_mul (t : 2 ≤ T) {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {ν i : ℕ} {β : ℝ} (l : Fintype.card q ≤ ν)
    (a : EntriesBounded2 A (T ^ i)) (b : EntriesBounded2 B β) (z : 0 ≤ β) : EntriesBounded2 (A * B) (T ^ (ν + i) * β) := fun j k =>
  (a.mul b j k).trans (mul_le_mul_of_nonneg_right (mul_le_pow_add5 t (natCast_le_pow2 l t) le_rfl (by positivity)) z)
theorem tensor_power_entry_bound (t : 2 ≤ T) {p q : Type} {A : Matrix p q ℝ} {N n i : ℕ} (l : N ≤ n) (a : EntriesBounded2 A (T ^ i)) :
    EntriesBounded2 (rho2 (Fin N) A) (T ^ (i * n)) := fun j k => (a.rho2 j k).trans (by
  rw [← pow_mul, Fintype.card_fin]
  exact pow_le_pow_of_le6 t (Nat.mul_le_mul_left _ l))
theorem partitionEntropy (A : SquareMatrix D.n ℝ) (i j : Fin D.n) : (hgZero2 ℝ P⁻¹ * A) i j = (coordinateVector2 P).repr (A *ᵥ Pi.single j 1) i := by
  rw [basis_repr_eq_inv_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl
theorem extendModuli (e : D.twistedKillingForm x = F'ᵀ * F') (v : Vec2 D.n ℝ) : 𝐐[D, x] v v = (F' *ᵥ v) ⬝ᵥ F' *ᵥ v := by
  rw [N.NilpotentOrbitDegeneration.mk_eq_of_eventuallyEq, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem form_basis_eq_one (u : F * F' = 1) (e : D.twistedKillingForm x = F'ᵀ * F') (j : Fin D.n) : 𝐐[D, x] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1 := by
  rw [extendModuli e, mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec, single_dotProduct, one_mul, Pi.single_eq_same]
theorem entriesBounded_frame_mul (s : BoundedSubdatumReduction D x P T) (e : D.twistedKillingForm x = F'ᵀ * F') : EntriesBounded2 (F' * hgZero2 ℝ P) (T ^ 1) := fun i j => exists_fourth_roots s.2.1 (le_trans (by
  rw [extendModuli e, basis_eq_mulVec_single, mulVec_mulVec, mulVec_single_one, sq]
  exact Finset.single_le_sum (f := fun i => (F' * hgZero2 ℝ P) i j * (F' * hgZero2 ℝ P) i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    (s.one2 j)) le_rfl
theorem rho_mul_rho_inv3 (R : Type) [CommRing R] (N : ℕ) (γ : IntGL D.n) : rho2 (Fin N) (γ.1.map (Int.castRingHom R)) *
    rho2 (Fin N) (γ⁻¹.1.map (Int.castRingHom R)) = 1 := (tensorPow_mul2 _ _).symm.trans ((congrArg _ (cast_integral_matrix_inv_products γ).1).trans rho_one)
theorem vecMul_injective_mul_rho {d N : ℕ} {W : Matrix (Fin d) (Fin N → Fin D.n) ℤ} (h : Function.Injective (W.map (Int.castRingHom ℂ)).vecMul)
    (γ : IntGL D.n) : Function.Injective ((W * rho2 (Fin N) γ.1).map (Int.castRingHom ℂ)).vecMul := fun u v e => h (by
  simpa only [Matrix.map_mul, map_rho2, vecMul_vecMul, Matrix.mul_assoc, rho_mul_rho_inv3, Matrix.mul_one] using
    congrArg (· ᵥ* rho2 (Fin N) (γ⁻¹.1.map (Int.castRingHom ℂ))) e)
theorem exists_quadratic_bound (D : Datum2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ D.X, BoundedSubdatumReduction D u 1 (C * (1 + ‖u‖) ^ 2) ∧ 1 + domainSeparation D D.y₀ u ≤ C * (1 + ‖u‖) ^ 2 := by
  have C := height_bound_of_offdiag (base_point_mem_domain (D := D))
  obtain ⟨A, hANonneg, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ i, 𝐐[D, D.y₀] (coordinateVector2 1 i) (coordinateVector2 1 i) ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => C.nonneg8 _, fun i =>
    Finset.single_le_sum (f := fun i => 𝐐[D, D.y₀] (coordinateVector2 1 i) (coordinateVector2 1 i)) (fun _ _ => C.nonneg8 _) (Finset.mem_univ i)⟩
  obtain ⟨α, a1, a2, a3, hAlphaGe⟩ : ∃ α : ℝ, 1 ≤ α ∧ A ≤ α ∧ D.n ≤ α ∧ D.n ^ 2 * A ≤ α :=
    ⟨max (max 1 A) (max D.n (D.n ^ 2 * A)), by simp, by simp, by simp, by simp⟩
  refine ⟨5 * α ^ 2, by nlinarith, fun u m => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + ‖u‖) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := hs ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have k := quadratic_bound (P := 1) (v := u) (A := s * A) base_point_mem_domain fun i => mul_le_mul (by
    rw [basis_repr_eq_inv_mulVec, inv_one, show hgZero2 ℝ (1 : IntGL D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm u i).trans (le_add_of_nonneg_left zero_le_one)) 2) (hA i) (C.nonneg8 _)
      (by linarith)
  replace k := k.trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hAlphaGe (by linarith)))
  have k1_2 : α ≤ s * α := le_mul_of_one_le_left (by linarith) s1
  have k2 : s * α ≤ s * α * α := le_mul_of_one_le_right (by linarith) a1
  rw [← hs, domainSeparation, domainPairMatrix_eq_quadForm]
  exact ⟨⟨m, by linarith, fun i => (composeLeft C u _).trans ((mul_le_mul (show _ ≤ 1 + 2 * (s * α) by linarith) ((hA i).trans a2)
    (C.nonneg8 _) (by linarith)).trans (by linarith))⟩, by linarith [C.norm_sub_le3 u D.y₀, hodge_self_le_dim D.mem]⟩

theorem exists_bounded_kernel_basis (z : boundedIntegralKernelStatement) (n ν j : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) (T N m : ℕ) x P (u : Fin m → Vec2 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → BoundedSubdatumReduction D x P T → (∀ i, hPolar D x (frameZeroSet (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ EntriesBounded2 (W.map (Int.castRingHom ℝ) * rho2 (Fin N) (hgZero2 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × Vec2 D.n ℤ, W * killingTensorPairing D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × Vec2 D.n ℤ, w ᵥ* (killingTensorPairing D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := hKerIff2 z ν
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

theorem exists_exponents_int_matrix_entriesBounded (nu : NumericalBounds) (n ν c : ℕ) : ∃ a e : ℕ, ∀ (D : Datum2) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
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

theorem tensorEval (cn : ProjectiveThetaImageInvariance) (scaleChain : poincareSeriesConvergence) (M : ℕ) {g : SquareMatrix D.n ℂ} {C : ℝ} {c k : ℕ} (h : DegreeBoundCondition g C c) (hk : 2 * c + 2 ≤ k) :
    ∃ (ι : Type) (γ : ι → IntGL D.n) (i₁ : ι), (∀ i, γ i ∈ D.level2 M) ∧ (∀ i j, D.idx5 (g * domainActionMatrix D (γ i)) = D.idx5 (g * domainActionMatrix D (γ j)) → i = j) ∧
      D.IsAutomorphicForm M k (fun y => ∑' i, 1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k) ∧ ∀ y ∈ D.X, D.idx5 (g * domainActionMatrix D (γ i₁)) y = D.idx5 g y ∧
        Summable fun i => ‖1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k‖ := by
  choose γ hγ eγ using fun φ : LayeredIndex M g => φ.2
  have ia := fun δ (h : δ ∈ D.level2 M) => (((canonical_heights_holds3 D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.idx5 (g * domainActionMatrix D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (integral_automorph_props (ia δ h)).1 y hy _ ((integral_automorph_props (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((integral_automorph_props (ia δ h)).2.2 y hy).1
  obtain ⟨s1, s2⟩ := scaleChain D _ (fun i => g * domainActionMatrix D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨_, γ, ⟨_, 1, one_mem _, rfl⟩, hγ, fun i j e => Subtype.ext (funext fun x => by rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, e]),
    ⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => ⟨(ev _ y hy).trans (congrArg (D.idx5 · y) (by rw [unitBound3, mul_one])),
      (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1 one_pos).elim fun _ h => (h y rfl).1⟩⟩
  obtain ⟨r, hrSpec⟩ : ∃ r : ∀ δ ∈ D.level2 M, LayeredIndex M g → LayeredIndex M g, ∀ δ h i, ∀ x ∈ D.X,
      D.idx5 (g * domainActionMatrix D (γ (r δ h i))) x = D.idx5 (g * domainActionMatrix D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, hrSpec _ _ _ _ x.2, intCast_map_mul, ← mul_assoc, (co δ' h' _ x.2).2.1, hrSpec _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← intCast_map_mul, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.idx5 (g * domainActionMatrix D (γ i)) (act2 δ y) ^ k = D.idx5 (domainActionMatrix D δ) y ^ k * ∑' i, 1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, hrSpec _ _ _ _ hy, intCast_map_mul, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

end PureShimura2.EntrywiseAnalyticAt.G.I
