/- Reading edition
Proves idempotent intertwining for matrices compatible with a period representation,
constructs bounded-degree isogenies between period-map images, and derives
congruence-level descent bounds on involution-fixed subsets.
-/

import P.PureShimura.B.BlockEmbeddingOfSiegelPeriods
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.WeightProof
open Matrix Siegel2 SubmoduleModel
open W (reindexRat realSquareMatrix FrameworkConditions IsTrivialOn Pair hasBoundedDenominator)
open SubdataAndModularForms (symplecticTrace Db hPolar neatCompatibleMonoid ApproximableFamily taggedConsistencyRows IsBoundedIsogeny2 SeparatedByPoints queryKey)
variable {m g g' X Y B : ℕ} {D : Datum2} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a e' e₂ : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {x x' y : Vec2 D.n ℝ} {q : ℚ} {i : Fin 2} {l l' : SquareMatrix D.n ℚ} {S T : Matrix (SymplecticIndex g) (Fin m ⊕ SymplecticIndex g') ℚ}
  {S' T' : Matrix (Fin m ⊕ SymplecticIndex g') (SymplecticIndex g) ℚ} {σ : CoordinateFamily g'} {h k : SquareMatrix D.n ℝ}
variable (R : HasLocalFactorNetwork ρ ψ a z y t e X q) (V : logT ρ ψ a e' z e y q i l) (F : IsLiftCompatible ψ e' S S') (hσ : σ ∈ siegelProof g')
include R
theorem commute_averaged_sum {A : SquareMatrix m ℝ} (u : A * realSquareMatrix a = realSquareMatrix a * A) (v : ∀ x, A * rhoCombination ρ x = rhoCombination ρ (k *ᵥ x) * A) (w : HasIntertwiningLift ρ ψ a h (e i) e')
    (w' : HasIntertwiningLift ρ ψ a (k * h) (e i) e₂) : realSquareMatrix e₂ * A = A * realSquareMatrix e' := by
  have p := R.pair.1
  obtain ⟨A₁, a1, hA1Prop⟩ := w
  obtain ⟨A₂, a2, hA2Prop⟩ := w'
  have hA2Inv := (inv_mul_and_det p a2).2.1
  obtain ⟨c, hc⟩ : ∃ c, A₂ * c = A * A₁ := ⟨A₂⁻¹ * (A * A₁), by rw [← mul_assoc, hA2Inv, one_mul]⟩
  have U := IsUnit.of_mul_eq_one _ hA2Inv
  have := commute_of_mem_adjoin ((realCast_mul2 _ _).symm.trans ((congrArg realSquareMatrix (p.inv i).2.2.2.2.2.1.symm).trans (realCast_mul2 _ _))) (mem_adjoin_a_of_commute_all (A := c) R.hCommutant2
    (U.mul_left_cancel (by rw [← mul_assoc, hc, mul_assoc, a1.2.1, ← mul_assoc, u, ← mul_assoc, a2.2.1, mul_assoc, mul_assoc, hc]))
    fun x => U.mul_left_cancel (by
      rw [← mul_assoc, hc, mul_assoc, a1.2.2, ← mul_assoc, v, ← mul_assoc, a2.2.2, mul_assoc, mul_assoc, hc, mulVec_mulVec]))
  exact (IsUnit.of_mul_eq_one _ (inv_mul_and_det p a1).2.1).mul_right_cancel (by
    rw [mul_assoc, ← hc, ← mul_assoc, hA2Prop, mul_assoc, this, ← mul_assoc, hc, mul_assoc, mul_assoc, hA1Prop])
include V F hσ
theorem indicatorWeight (V' : logT ρ ψ a e₂ z e y q i l') (F' : IsLiftCompatible ψ e₂ T T') (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hx' : k *ᵥ x ∈ IsTrivialOn D (realSquareMatrix l')) (d : Db Y T)
    (d' : Db Y S') (b : Db Y e') {A : SquareMatrix m ℤ} (o : A.det ≠ 0) (s : (ψ⁻¹ * (matrixCentralizer A)ᵀ * ψ * matrixCentralizer A).trace + (g' + g' : ℕ) ≤ Y)
    (u : matrixCentralizer A * a = a * matrixCentralizer A) (v : ∀ x, realSquareMatrix (matrixCentralizer A) * rhoCombination ρ x = rhoCombination ρ (k *ᵥ x) * realSquareMatrix (matrixCentralizer A)) (w : HasIntertwiningLift ρ ψ a h (e i) e')
    (w' : HasIntertwiningLift ρ ψ a (k * h) (e i) e₂) (hB : (Y + 2) ^ 3 ≤ B) : ∃ φ, IsBoundedIsogeny2 B (periodPoint2 ρ z S S' σ x) (periodPoint2 ρ z T T' σ (k *ᵥ x)) φ := by
  have p := R.pair.1
  have hOneMem : Db 1 (matrixCentralizer A) := heightDominated_iff2.2 ⟨1, one_pos, le_rfl, by rw [Nat.cast_one, one_smul]; exact traceOrthogonalCenter A⟩
  replace o : IsUnit (matrixCentralizer A).det := ((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 o)).isUnit
  generalize matrixCentralizer A = A at *
  replace u := (realCast_mul2 _ _).symm.trans ((congrArg realSquareMatrix u).trans (realCast_mul2 _ _))
  have c : e₂ * A = A * e' := ratMatrixToRealHom_injective ((realCast_mul2 _ _).trans ((commute_averaged_sum R u v w w').trans (realCast_mul2 _ _).symm))
  have j : realSquareMatrix A * doubledPeriodMatrix ρ z x = doubledPeriodMatrix ρ z (k *ᵥ x) * realSquareMatrix A := by
    simp only [doubledPeriodMatrix, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, v, commute_of_mem_adjoin u p.cm.2.2.2.2.2.1]
  have hIntertwine7 : coordIndex5 ψ A (ψ⁻¹ * Aᵀ * ψ) := by rw [coordIndex5, mul_assoc, mul_nonsing_inv_cancel_left _ _ p.cm.2.1.isUnit]
  have hMv := (V.mv x hx).2.2.1
  have tr := trace_mul_projection_le (hOrderAux R hx.1) (hOrderAux R hx'.1) (copyTail_conj_of_period_conj j) hIntertwine7.r ((realCast_mul2 _ _).symm.trans (congrArg realSquareMatrix V.id.1)) V.id.2.1.r
    (hMv.smul_right _).exp_right
  rw [← realCast_mul2, ← realCast_mul2, trace_ratCast3, trace_ratCast3, Rat.cast_le] at tr
  refine ⟨_, period_points_close R V F hσ V' F' hσ hx hx' d d' (φ := fromBlocks (A * e') 0 0 1) (φ' := fromBlocks A⁻¹ 0 0 1)
    (heightDominated_fromBlocks (one_mul Y ▸ heightDominated_mul hOneMem b) hOneLeZ2) (by simp [fromBlocks_multiply, nonsing_inv_mul_cancel_left _ _ o])
    (by simp [fromBlocks_multiply, ← c, ← mul_assoc, V'.id.1]) (by simp [fromBlocks_multiply, mul_assoc, V.id.1]) ?_
    ((hIntertwine7.mul V.id.2.1).shiftedVertexProduct coordIndex5.one2) (le_trans ?_ ((add_le_add_left tr _).trans s)) hB⟩
  · rw [show realPeriodCoords (fromBlocks (A * e') 0 0 (1 : MatrixFamily g' ℚ)) = fromBlocks (realSquareMatrix (A * e')) 0 0 1 by simp [fromBlocks_map, realSquareMatrix], realCast_mul2]
    simp [fromBlocks_multiply, mul_assoc, hMv.eq, ← mul_assoc (realSquareMatrix A), j]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one, trace_fromBlocks_diag, trace_one, Fintype.card_sum, Fintype.card_fin]
    rw [mul_assoc e', trace_mul_comm e', mul_assoc, mul_assoc A, V.id.1, ← mul_assoc]
theorem sector_and_auxiliary_inputs (d : Db Y S) (d' : Db Y S') {A : Set (Vec2 D.n ℝ)} (hA : A ⊆ IsTrivialOn D (realSquareMatrix l)) {d₀ : ℕ} (d0 : 0 < d₀)
    (hStab2 : ∀ (N : ℕ) (G : SquareMatrix m ℤ), 0 < N → ∀ x ∈ A, ∀ x' ∈ A, sameValueAt (d₀ * N) G 1 → (matrixCentralizer G)ᵀ * ψ * matrixCentralizer G = ψ → matrixCentralizer G * (1 - e') = 1 - e' →
      realSquareMatrix (matrixCentralizer G) * (doubledPeriodMatrix ρ z x * realSquareMatrix e') = doubledPeriodMatrix ρ z x' * realSquareMatrix e' * realSquareMatrix (matrixCentralizer G) → ∃ γ ∈ D.level2 N, queryKey γ * l = l * queryKey γ ∧ PureShimura2.act2 γ '' A = A ∧
        PureShimura2.act2 γ x = x' ∧ ∀ y, reindexRat l y = y → realSquareMatrix (matrixCentralizer G) * (doubledPeriodMatrix ρ z y * realSquareMatrix e') = doubledPeriodMatrix ρ z (PureShimura2.act2 γ y) * realSquareMatrix e' * realSquareMatrix (matrixCentralizer G)) :
    ∃ d ≤ d₀ * (Y * Y) * (8 * g' + 1), SeparatedByPoints D l (periodPoint2 ρ z S S' σ) D.level2 A d := by
  obtain ⟨n, n0, n1, hZSmul, hBoundAux⟩ := exists_common_denominator41 d d'
  refine ⟨d₀ * n * (8 * g' + 1), by gcongr, by positivity, fun N hThetaBounds _ x hx x' hx' δ cg w => ?_⟩
  have G : IsLiftCompatible (realSquareMatrix ψ) (realSquareMatrix e') (realPeriodCoords S) (realPeriodCoords S') := F.map (Rat.castHom ℝ)
  have ok := fun {y} => periodPoint_spec (x := y) R V F hσ
  have ac : ∀ τ ∈ siegelProof g, Siegel2.act2 δ.1 τ ∈ siegelProof g ∧ realPeriodCoords (matrixCentralizer δ.1) * hcLe2 τ = hcLe2 (Siegel2.act2 δ.1 τ) * realPeriodCoords (matrixCentralizer δ.1) := fun τ h =>
    (show GaloisActionOnDomainPoints.realSquareMatrix δ.1 = realPeriodCoords (matrixCentralizer δ.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm) ▸ GaloisActionOnDomainPoints.integral_action_preserves_siegel gram_bounds δ h
  have c1 := (ac _ (ok (hA hx)).1).2
  rw [← w] at c1
  choose K hK using cg
  have eK : matrixCentralizer δ.1 - 1 = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • (n : ℚ) • matrixCentralizer (of K) := Matrix.ext fun a b => by
    have := congrArg (Int.cast : ℤ → ℚ) (hK a b)
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, of_apply, smul_eq_mul, eq_intCast] at this ⊢
    push_cast at this ⊢
    rw [this]; ring
  have sp : (matrixCentralizer δ.1)ᵀ * J (Fin g) ℚ * matrixCentralizer δ.1 = J (Fin g) ℚ := by
    rw [← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 δ.2]
  have hMulInv : matrixCentralizer δ.1 * matrixCentralizer δ⁻¹.1 = 1 := Matrix.map_mul.symm.trans (by
    rw [show δ.1 * δ⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel δ), Matrix.map_one _ (map_zero _) (map_one _)])
  generalize matrixCentralizer δ⁻¹.1 = Δ' at hMulInv
  generalize matrixCentralizer δ.1 = Δ at *
  have hIntertwine7 : coordIndex5 (J (Fin g) ℚ) Δ Δ' := by rw [coordIndex5, ← congrArg (· * Δ') sp, mul_assoc, hMulInv, mul_one]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = exceptionRateNNReal S S' (0, 1) := ⟨_, rfl⟩
  have ae : coordIndex5 (J (Fin g) ℚ) ε ε := hε ▸ F.adjoin_eq_ev F (coordIndex5.shiftedVertexProduct (M := 0) (M' := 0) (by simp [coordIndex5]) coordIndex5.one2)
  have hTraceSq : (ε * ε).trace = 2 * g' := by rw [hε, blockProd_mul F, trace_blockEmbed F]; simp [two_mul]
  have hZSmul2 : Z ((n : ℚ) • ε) := hε ▸ hZSmul _ (Z.shiftedVertexProduct (fun _ _ => zero_mem _) hOneLeZ2)
  have ce : ∀ y ∈ A, ∀ y' ∈ A, realPeriodCoords ε * hcLe2 (periodPoint2 ρ z S S' σ y) = hcLe2 (periodPoint2 ρ z S S' σ y') * realPeriodCoords ε := fun y u y' v => by
    rw [(ok (hA u)).2, (ok (hA v)).2, hε, realPeriodCoords, map_blockProd, blockProd_mul G, blockProd_mul G, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _), zero_mul, zero_mul, mul_zero, one_mul, mul_one]
  have lt : 4 * (2 * g' : ℚ) < ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) ^ 2 := by
    have : 8 * g' + 1 ≤ d₀ * N * (8 * g' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact_mod_cast (by nlinarith : 4 * (2 * g') < (d₀ * N * (8 * g' + 1)) ^ 2)
  have e1 : Δ * ε = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [realPeriodCoords, Matrix.map_mul, mul_assoc, ce x hx x hx, ← mul_assoc, c1, mul_assoc]) (ce x hx x' hx')
    (by rw [← sub_one_mul, eK, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]) ((traceOrthogonalCenter _).mul hZSmul2) (by
      rw [symplecticTrace_eq (hIntertwine7.mul ae), mul_assoc, ← mul_assoc Δ', mul_eq_one_comm.1 hMulInv, one_mul, hTraceSq]) (by rw [symplecticTrace_eq ae, hTraceSq]) lt
  have e2 : ε * Δ = ε := small (ok (hA hx)).1 (ok (hA hx')).1 (by
      rw [realPeriodCoords, Matrix.map_mul, mul_assoc, c1, ← mul_assoc, ce x' hx' x' hx', mul_assoc]) (ce x hx x' hx')
    (by rw [← mul_sub_one, eK, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc]) (hZSmul2.mul (traceOrthogonalCenter _)) (by
      rw [symplecticTrace_eq (ae.mul hIntertwine7), ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hMulInv, one_mul, hTraceSq]) (by rw [symplecticTrace_eq ae, hTraceSq]) lt
  obtain ⟨g₀, b, c, f, hg⟩ : ∃ g₀ b c f, S' * Δ * S = fromBlocks g₀ b c f := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have s1 : ε * S = S * fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) := by
    rw [hε, epsilon_eq_first_offset_mul_ratio, Matrix.mul_assoc, F.e, Matrix.mul_assoc]; simp [fromBlocks_multiply]
  have s2 : S' * ε = fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) * S' := by
    rw [hε, epsilon_eq_first_offset_mul_ratio, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.e]; simp [fromBlocks_multiply]
  have f1 : fromBlocks g₀ b c f * fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) = fromBlocks e' 0 0 1 * fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) := by
    rw [← hg, ← F.e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← s1, ← Matrix.mul_assoc Δ, e1]
  have f2 : fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) * fromBlocks g₀ b c f = fromBlocks (0 : SquareMatrix m ℚ) 0 0 (1 : MatrixFamily g' ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc S' ε, e2]
  have hMulRight : fromBlocks g₀ b c f * fromBlocks e' 0 0 1 = fromBlocks g₀ b c f := by rw [← hg, Matrix.mul_assoc, F.mulVec_mulVec_cancel2]
  have hMulLeft : fromBlocks e' 0 0 1 * fromBlocks g₀ b c f = fromBlocks g₀ b c f := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.r]
  have hSymplectic : (fromBlocks g₀ b c f)ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks g₀ b c f =
      fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks e' 0 0 1 := by
    rw [← hg, ← F.e, transpose_mul, transpose_mul, Matrix.mul_assoc Sᵀ, Matrix.mul_assoc Δᵀ, F.a, ← Matrix.mul_assoc _ S',
      ← neg_neg (_ * S'), ← F.b, ← congrArg (fun M => -(Sᵀ * M) * S) sp]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S S', F.i, Matrix.one_mul]
  have hDeltaEq : Δ = S * fromBlocks g₀ b c f * S' := by
    rw [← hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.i, Matrix.one_mul, Matrix.mul_assoc, F.i, Matrix.mul_one]
  obtain ⟨K₁, hK1Spec⟩ := Z.ex (A := ((n : ℚ) • (S' * matrixCentralizer (of K) * S)).toBlocks₁₁) fun a b => hBoundAux _ (traceOrthogonalCenter _) _ _
  have hMapEq : matrixCentralizer (1 + (d₀ * N * (8 * g' + 1)) • K₁) = g₀ + (1 - e') := by
    have := congrArg (fun M => (S' * M * S).toBlocks₁₁) eK
    simp only [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_one, F.e, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [add_sub_left_comm, show g₀ - e' = ((d₀ * N * (8 * g' + 1) : ℕ) : ℚ) • matrixCentralizer K₁ from hK1Spec ▸ this, Nat.cast_smul_eq_nsmul]
    exact (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_nsmul]; rfl)
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    fromBlocks_inj] at f1 f2 hMulRight hMulLeft
  obtain ⟨-, rfl, -, rfl⟩ := f1
  obtain ⟨-, -, rfl, -⟩ := f2
  replace hSymplectic : g₀ᵀ * ψ * g₀ = ψ * e' := by simpa [fromBlocks_multiply, fromBlocks_transpose] using hSymplectic
  have hVId := V.id.1
  have g1 : realSquareMatrix g₀ * realSquareMatrix e' = realSquareMatrix g₀ := (realCast_mul2 _ _).symm.trans (congrArg realSquareMatrix hMulRight.1)
  have g2 : realSquareMatrix e' * realSquareMatrix g₀ = realSquareMatrix g₀ := (realCast_mul2 _ _).symm.trans (congrArg realSquareMatrix hMulLeft.1)
  have eq : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ y' ∈ IsTrivialOn D (realSquareMatrix l), realPeriodCoords Δ * hcLe2 (periodPoint2 ρ z S S' σ y) = hcLe2 (periodPoint2 ρ z S S' σ y') * realPeriodCoords Δ ↔
      realSquareMatrix (g₀ + (1 - e')) * (doubledPeriodMatrix ρ z y * realSquareMatrix e') = doubledPeriodMatrix ρ z y' * realSquareMatrix e' * realSquareMatrix (g₀ + (1 - e')) := fun y u y' v => by
    have c := (V.mv y u).2.2.1.eq
    rw [(ok u).2, (ok v).2, hDeltaEq, ← epsilon_eq_first_offset_mul_ratio, realPeriodCoords, map_blockProd, blockProd_mul G, blockProd_mul G, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one,
      blockEmbed_eq_iff G, show g₀.map (Rat.castHom ℝ) = realSquareMatrix g₀ from rfl, g1, mul_assoc (doubledPeriodMatrix ρ z y'), g2, ← mul_assoc, g2, mul_assoc (realSquareMatrix g₀), ← c, ← mul_assoc,
      ← mul_assoc (realSquareMatrix (_ + _)), mul_assoc (doubledPeriodMatrix ρ z y'), ← realCast_mul2 (_ + _), ← realCast_mul2 _ (_ + _), add_mul, mul_add, sub_mul, mul_sub, hVId, hMulRight.1,
      hMulLeft.1, one_mul, mul_one, sub_self, add_zero, g1, ← mul_assoc (realSquareMatrix e'), (V.mv y' v).2.2.1.eq, mul_assoc, mul_assoc, ← mul_assoc (realSquareMatrix e'),
      g2, g1]
  obtain ⟨γ, m1, hGammaMem, hGammaProp, hGammaEq, hGammaBound⟩ := hStab2 N _ hThetaBounds x hx x' hx' (fun a b => ⟨(8 * g' + 1) * K₁ a b, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; push_cast; ring⟩) (by
      rw [hMapEq, transpose_add, add_mul, (coordIndex5.one2.sub2 V.id.2.1 :), add_mul, mul_add, hSymplectic, ← hMulLeft.1, transpose_mul, mul_assoc g₀ᵀ, V.id.2.1]
      simp [mul_assoc, mul_add, mul_sub, sub_mul, hVId, ← mul_assoc e' e'])
    (by rw [hMapEq, add_mul, mul_sub, hMulRight.1, mul_one, sub_self, zero_add, (IsIdempotentElem.one_sub hVId).eq])
    (hMapEq ▸ (eq x (hA hx) x' (hA hx')).1 c1)
  refine ⟨γ, m1, hGammaMem, hGammaProp, hGammaEq, fun y u => ?_⟩
  have v : PureShimura2.act2 γ y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨(((L.canonical_heights_holds3 D N).1 γ).1 m1).1.2.le ⟨y, u.1, rfl⟩, show reindexRat l _ = _ by
    rw [← GradedRelations.reindex_eq_action, ← GradedRelations.reindexRat_mul, ← hGammaMem, GradedRelations.reindexRat_mul, show reindexRat l y = y from u.2]⟩
  exact (complex_structure_properties g).2.1 (ok v).1 (ac _ (ok u).1).1 (((IsUnit.of_mul_eq_one _ hMulInv).map (Rat.castHom ℝ).mapMatrix).mul_right_cancel
    (((eq y u _ v).2 (hMapEq ▸ hGammaBound y u.2)).symm.trans (ac _ (ok u).1).2))

end PureShimura2.ModularFunctionBounds.WeightProof
