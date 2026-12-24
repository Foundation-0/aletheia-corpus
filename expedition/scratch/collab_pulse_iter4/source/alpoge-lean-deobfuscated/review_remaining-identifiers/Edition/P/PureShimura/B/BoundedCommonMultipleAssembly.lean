/- Reading edition
Shows that finitely many positive integers bounded by X have a common multiple bounded by
an explicit power of X+2. Then combines one‑point positivity and subdatum construction to
derive the uniform statement.
-/

import P.PureShimura.C.CommutantCongruenceLemmas
import P.PureShimura.U.UniformConjugatorBoundStatement

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset PureShimura2.L
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator AdmissibleExtension ExponentVector)
open SubdataAndModularForms (queryKey neatCompatibleMonoid GaussianFiltrationData FixedLocusEmbedding hMem8 complexRho Intertwining2 DualityCondition)
open SubdataAndModularForms.A ModularFunctionBounds ModularFunctionBounds.GaloisTransferData
open ModularFunctionBounds.SubmoduleModel hiding M

theorem exists_equivariant_lift {D H : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
    {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {c : Vec2 D.n ℝ} (p : Pair D m ρ ψ a z t e) (u : Embedding4 H D φ c) (inj : Function.Injective (rhoLinear ρ))
    {q N : ℕ} (hPos13 : 0 < N) (hqMem3 : 2 * m < q) (dq : ∀ k, q • up ℝ (ρ k) ∈ Λ m) (hDetDvd : (killingMatrix2 D.L ℤ).det ∣ q) (hScaleMem : ∀ x ∈ Λ m, q • degree4 ψ x ∈ Λ m)
    {L : SquareMatrix D.n ℝ} (hL : harm D.L L) (hInvol7 : L * L = 1) {E F g w G v : SquareMatrix m ℝ} (cr : ∀ v, L *ᵥ v = v ↔ Commute E (rhoLinear ρ v)) (hCommEA : Commute E (realSquareMatrix a))
    (e1 : E * E = E) (e2 : degree4 ψ E = E) (e3 : q • E ∈ Λ m) (FieldClosureComparison : E * F = F) (fa : ∀ v, rhoLinear ρ (realMatrix φ *ᵥ v) * F = 0 → v = 0) {x x' : Vec2 H.n ℝ}
    (hx : x ∈ H.X ∧ realMatrix φ *ᵥ x + c ∈ W.IsTrivialOn D L) (hx' : x' ∈ H.X ∧ realMatrix φ *ᵥ x' + c ∈ W.IsTrivialOn D L) (hOrderAux : productCoeff ψ (doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x + c)))
    (hCommF : Commute (doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x + c)) F) (eg : g = 1 + (q ^ 13 * N) • w) (hw : w ∈ Λ m) (g1 : degree4 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E)
    (hComp10 : g * (doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x + c) * E) = doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x' + c) * E * g) (hCommWithG : Commute F g) (hGDef3 : G = 1 + (q ^ 4 * N) • v)
    (hWitness : v ∈ Λ m) (hOneLe11 : degree4 ψ G * G = 1) (aG : Commute (realSquareMatrix a) G) (G2 : G * F = g * F) (hCommFG : Commute F G) (hCommEG : Commute E G)
    (Gc : Commute G (rhoLinear ρ c)) (ValuationFieldModels : ∀ x, G * rhoLinear ρ x * degree4 ψ G ∈ LinearMap.range (rhoLinear ρ))
    (hTwoLeShift : ∀ x, G * rhoLinear ρ (realMatrix φ *ᵥ x) * degree4 ψ G ∈ LinearMap.range (rhoLinear ρ ∘ₗ (realMatrix φ).mulVecLin)) :
    ∃ γ ∈ D.level2 N, hgZero2 ℝ γ * L = L * hgZero2 ℝ γ ∧ act2 γ '' ((realMatrix φ *ᵥ · + c) '' H.X) = (realMatrix φ *ᵥ · + c) '' H.X ∧
      act2 γ (realMatrix φ *ᵥ x + c) = realMatrix φ *ᵥ x' + c ∧ ∀ y, L *ᵥ y = y → g * (doubledPeriodMatrix ρ z y * E) = doubledPeriodMatrix ρ z (act2 γ y) * E * g := by
  have sk := exists_poincare_approximants p
  have q0 : 0 < q := by omega
  obtain ⟨γ, cg, hm, hγ⟩ := exists_integral_lift_of_congruence p inj q0 dq hDetDvd hScaleMem hPos13 hWitness hGDef3 hOneLe11 ValuationFieldModels
  have i := mul_eq_one_comm.1 hOneLe11
  have hApply := lift_mul_doubledPeriodMatrix p (g := hgZero2 ℝ γ) ⟨sk.wittVariables.2 hOneLe11, aG.symm, fun x => by rw [rho_linear_apply, rho_linear_apply, ← hγ, mul_assoc, hOneLe11, mul_one]⟩
  have gc : hgZero2 ℝ γ *ᵥ c = c := inj (by rw [← hγ, Gc.eq, mul_assoc, i, mul_one])
  have k : ∀ v, ∃ w, realMatrix φ *ᵥ w = hgZero2 ℝ γ *ᵥ realMatrix φ *ᵥ v := fun v => (hTwoLeShift v).imp fun _ r => inj (r.trans (hγ _))
  have hCommute15 : ∀ {y}, L *ᵥ y = y → Commute E (doubledPeriodMatrix ρ z y) := fun r => commute_doubledPeriodMatrix p hCommEA ((cr _).1 r)
  have s := comm2 sk g1 g2 e2
  have ex : hgZero2 ℝ γ *ᵥ (realMatrix φ *ᵥ x + c) = realMatrix φ *ᵥ x' + c := by
    obtain ⟨y, r⟩ := k x
    have j := hApply (realMatrix φ *ᵥ x + c)
    rw [mulVec_add, gc, ← r] at j ⊢
    have : (doubledPeriodMatrix ρ z (realMatrix φ *ᵥ y + c) - doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x' + c)) * F * G = 0 := by
      generalize doubledPeriodMatrix ρ z (realMatrix φ *ᵥ y + c) = J₁, doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x' + c) = J', doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) (J₁ - J') * hCommFG.eq - j * F + G * hCommF.eq + G2 * J - g * hCommF.eq - g * J * FieldClosureComparison + hComp10 * F -
        J' * E * hCommWithG.eq + J' * FieldClosureComparison * g + J' * hCommWithG.eq - J' * G2
    rw [(IsUnit.of_mul_eq_one _ i).mul_left_eq_zero, doubledPeriodMatrix, doubledPeriodMatrix, add_sub_add_right_eq_sub, ← smul_sub, smul_mul_assoc, rho_linear_apply, rho_linear_apply, ← map_sub,
      add_sub_add_right_eq_sub, ← mulVec_sub, smul_eq_zero_iff_right two_ne_zero] at this
    rw [sub_eq_zero.1 (fa _ this)]
  have hMulEq20 : G * E = g * E := by
    have j := hApply (realMatrix φ *ᵥ x + c)
    have b := hCommute15 hx.2.2
    rw [ex] at j
    have l := trace_le_of_commute sk hOrderAux e1 e2 (.one_right _) b.symm (.one_left _)
    have := eq_of_trace_bound2 sk hOrderAux b.symm (k' := degree4 ψ G * g * E) ((IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
      generalize doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x' + c) = J', doubledPeriodMatrix ρ z (realMatrix φ *ᵥ x + c) = J at *
      linear_combination (norm := noncomm_ring) j * degree4 ψ G * g * E + J' * i * g * E + J' * s - hComp10 - g * b.eq - i * g * E * J))
      (N := q * N) (by simp only [sk.mul, sk.hInvol, mul_assoc]; rw [← mul_assoc G, i, one_mul, ← mul_assoc _ g, g1, one_mul])
      (?_ : _ = _ • -(q • E * (q • degree4 ψ v * g + q ^ 10 • w) * q • E)) (neg_mem (mul_mem (mul_mem e3 (add_mem (mul_mem (hScaleMem _ hWitness)
        (eg ▸ add_mem (one_mem _) (nsmul_mem hw _))) (nsmul_mem hw _))) e3)) (by
        simp only [one_mul, sk.one2, trace_one, Fintype.card_fin] at l
        exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast hqMem3.trans_le (Nat.le_mul_of_pos_right _ hPos13)))
    · simpa only [← mul_assoc, i, one_mul] using congrArg (G * ·) this
    rw [hGDef3, map_add, sk.one2, add_mul, add_mul, one_mul, congrArg (· * E) eg, e2]
    simp only [map_nsmul, mul_add, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨γ, SubdataAndModularForms.U.mem_congruence_of_residue hm hx.2.1 (ex ▸ hx'.2.1) cg, commute_of_fixed_iff hm (cast_integral_matrix_inv_products γ).1 hL hInvol7 fun v => ?_, u.upper_companion hm (mulVec_injective_iff_isUnit.2
    (.of_mul_eq_one _ (cast_integral_matrix_inv_products γ).1)) k gc hx.1 hx'.1 ex, ex, fun y r => ?_⟩
  · rw [cr, cr, ← hγ, ← commute_conj_iff hOneLe11 (x := E) (y := rhoLinear ρ v), ← hCommEG.eq, mul_assoc E, i, mul_one]
  rw [← (hCommute15 r).eq, ← mul_assoc, ← hMulEq20, mul_assoc, (hCommute15 r).eq, ← mul_assoc, hApply, mul_assoc, hMulEq20, s, mul_assoc]
  rfl

theorem exists_common_multiple_bounded {k n X m m' C den4 r1 r2 hAbsorb coeffDen firstMod secondMod2 detAbs : ℕ} {hRespectsZero : Fin k → ℕ} (hn : k ≤ n) (hMLe21 : m ≤ m') (C0 : 0 < C) (hDenPos3 : 0 < den4)
    (b1 : 0 < r1 ∧ r1 ≤ X) (b2 : 0 < r2 ∧ r2 ≤ X) (first_index_card_le_two_pow_T : 0 < hAbsorb ∧ hAbsorb ≤ X) (hNormPowBound2 : ∀ k, 0 < hRespectsZero k ∧ hRespectsZero k ≤ X) (hCoeffDenBound : 0 < coeffDen ∧ coeffDen ≤ X)
    (hPosLeX : 0 < firstMod ∧ firstMod ≤ X) (hBoundSq : 0 < secondMod2 ∧ secondMod2 ≤ 1 * (X * X)) (hDetBound7 : 0 < detAbs ∧ detAbs ≤ X) : ∃ q, 0 < q ∧
    q ≤ (X + 2) ^ ((C + den4 + 2 * m' + 2 + 2) * (n + 9)) ∧ ∀ i, Sum.elim hRespectsZero ![r1, r2, hAbsorb, den4 * coeffDen, firstMod, secondMod2, detAbs, 2 * X + 2 * m + 1, C] i ∣ q := by
  generalize hK : C + den4 + 2 * m' + 2 = K
  have l : 2 * X + 2 ≤ (X + 2) ^ 2 ∧ X * X ≤ (X + 2) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  generalize hT : (X + 2) ^ 2 = T at l
  have l' : T ≤ K * T := Nat.le_mul_of_pos_left _ (by omega)
  have hRange : ∀ {r}, 0 < r ∧ r ≤ X → 0 < r ∧ r ≤ K * T := fun k => ⟨k.1, by omega⟩
  refine (computable_nat_mul (T := K * T) _ (Sum.forall.2 ⟨fun k => hRange (hNormPowBound2 k), ?_⟩)).imp fun q h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩
  · simp only [Sum.elim_inr, Fin.forall_fin_succ, cons_val_zero, cons_val_succ, IsEmpty.forall_iff, and_true]
    exact ⟨hRange b1, hRange b2, hRange first_index_card_le_two_pow_T, ⟨mul_pos hDenPos3 hCoeffDenBound.1, Nat.mul_le_mul (by omega) (by omega)⟩, hRange hPosLeX, ⟨hBoundSq.1, by omega⟩, hRange hDetBound7,
      ⟨by omega, (by omega : _ ≤ K + T).trans (Nat.add_le_mul (by omega) (by omega))⟩, C0, (by omega : C ≤ K).trans
        (Nat.le_mul_of_pos_right _ (by omega))⟩
  rw [pow_mul]
  exact pow_le_pow (by rw [pow_add, hT]; exact Nat.mul_le_mul_right _ (scale_le_level_bound K X)) (Nat.one_le_pow _ _ (by omega)) (by simpa using hn)

set_option maxHeartbeats 1000000 in
theorem main_of_positivity_and_subdatum (pos : GlobalPositivityFromOnePoint) (ld : subdatumConstruction) : UniformConjugatorBound := by
  intro D₀ m₀ ρ₀ hInit a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ d₀ σ₀ cut σ₁ hIdem4 hc U n
  have p₀ := d₀.pair.1
  have U₀ := (toEmbedding5 σ₀).comp (toEmbedding5 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.commutant_bound_of_pow_sub.superset ⟨cut.chartData2.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨Ψ, f⟩, hS, iso, fa⟩ := compatibility_of_successive_data d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (toEmbedding5 σ₀) (σ₀.commutant_bound_of_pow_sub.subset ⟨y', cut.chartData2.2.2.2, rfl⟩).1 hc U
  obtain ⟨c, c0, core⟩ := exists_integral_unitary_adjustment f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.chartData2.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨den4, hDenPos3, hda⟩ := exists_common_denom fun i : Fin m₀ × Fin m₀ => a₀ i.1 i.2
  have hFLeAux := f.le.2.1
  have hEMemCentralizer : e₀ i ∈ Subalgebra.centralizer ℚ (generators6 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, left_mul_eq_self σ₀])⟩
  refine ⟨(c.factorial + den4 + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, ?_⟩
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn hInitialBound ex R ⟨kappa, hκ, hm⟩ ⟨alphaEmb, witness, -⟩ hl ⟨A, hA2, eA⟩ de σ hDerivEval hφ hConstApproach ex' ⟨β, hIndep, hβ⟩
  have p := R.pair.1
  have sk := exists_poincare_approximants p
  obtain ⟨H', φ', ι'', σ', -, hφ', hLiftAux, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) hConstApproach
    (fun _ => ex' j) hIndep hβ
  have U' := (toEmbedding5 σ).comp (toEmbedding5 σ')
  obtain ⟨h, hMapSpec, A', hLiftedA, hh, hLiftEq⟩ := exists_lift_of_framework p (toEmbedding5 σ) _ hIndep.2.1
  have hProductSpec := mul24 hLiftedA hA2
  have hMulEq20 : A * up ℝ (e i) * degree4 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (lift_inverse_and_conj p hA2).2.1, mul_one]; rfl)
  have cr := hMulEq20 ▸ fixed_iff_commute p alphaEmb hl hA2
  have hConjProductEq : A' * A * up ℝ (e i) * degree4 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (degree4 ψ A), hMulEq20, ← mul_assoc,
      ← (hLiftEq _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← ratMatrixToReal_mul, left_mul_eq_self σ])).eq, mul_assoc, (lift_inverse_and_conj p hLiftedA).2.1, mul_one]
  generalize A' * A = P at hProductSpec hConjProductEq
  obtain ⟨hProductAux, hLeftInverse, hRightInverse⟩ := lift_inverse_and_conj p hProductSpec
  obtain ⟨κ, hKappaCommute, hKappaRestrict⟩ : ∃ κ : SquareMatrix m₀ ℚ →ₗ[ℚ] SquareMatrix m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = kappa ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨kappa.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg kappa (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have hKappaOne : κ 1 = 1 := (hKappaRestrict (one_mem _)).trans (map_one kappa)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [hKappaRestrict r, hKappaRestrict s, hKappaRestrict (mul_mem r s), ← map_mul]; rfl
  have hKappaAdjoint : ∀ {x}, x ∈ B a₀ → κ (degree4 hInit x) = degree4 ψ (κ x) := fun r => by
    rw [hKappaRestrict r, hKappaRestrict (f.fx.sk.stabilizer_proj_eq_of_cond_indep f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have hKappaRho : ∀ v, κ (rhoRat ρ₀ v) = rhoRat ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ rhoRat ρ₀) (g := rhoRat ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (hKappaRestrict (hCommuteSum p₀ _)).trans ((hκ _).2.2.1 k (rhoLinear_single k)))
  have hBaseMem : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : SquareMatrix m₀ ℚ → SquareMatrix m ℝ, ∀ x, P * up ℝ (κ x) * degree4 ψ P = θ x := ⟨_, fun _ => rfl⟩
  have hThetaRho : ∀ v, θ (rhoRat ρ₀ v) = rhoLinear ρ (h *ᵥ realMatrix (α * ι) *ᵥ countable_algebraicClosure_rat v) := fun v => by
    rw [← hθ, hKappaRho, up_rho, hRightInverse, ratMatrixToReal_mul, ← realMatrix_mulVec_cast, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have hThetaMul : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, hProductAux, one_mul]
  have hThetaCommute : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (hThetaMul r s).symm.trans ((congrArg θ k).trans (hThetaMul s r))
  have da' : degree4 ψ (up ℝ a) = -up ℝ a := by rw [adjoint_up_comm, adjoint_a_eq_neg p, map_neg]
  have hACommuteP : Commute (up ℝ a) P := hProductSpec.2.1.symm
  have hACommuteTheta : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (hACommuteP.mul_right ((hKappaCommute x).map (up ℝ))).mul_right (sk.stabilizer_proj_eq_of_cond_indep da' hACommuteP)
  have hThetaAdjointFixed : ∀ {x}, x ∈ B a₀ → degree4 hInit x = x → degree4 ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.hInvol, adjoint_up_comm, ← hKappaAdjoint r, s, ← mul_assoc]
  have hThetaE : θ (e₀ i) = up ℝ e' := by rw [← hθ, hKappaRestrict (hFLeAux hEMemCentralizer), (hκ _).2.2.2.1 i rfl, hConjProductEq]
  have hMulVecPhi : ∀ v, h *ᵥ realMatrix (α * ι) *ᵥ realMatrix φ₀ *ᵥ v = realMatrix φ *ᵥ realMatrix (β * ι') *ᵥ v := fun v => by
    rw [modularAction (show _ = realMatrix φ * realMatrix ι' by rw [← ratMatrixToReal_mul, ← hφ, ratMatrixToReal_mul]), modularAction hh, ratMatrixToReal_mul, ← mulVec_mulVec]; rfl
  have hMulVecPhiProduct : ∀ v, h *ᵥ realMatrix (α * ι) *ᵥ realMatrix (φ₀ * φ₁) *ᵥ v = realMatrix (φ * φ') *ᵥ realMatrix ι'' *ᵥ v := fun v => by
    rw [ratMatrixToReal_mul φ₀, ← mulVec_mulVec, hMulVecPhi, modularAction (show realMatrix (β * ι') * _ = realMatrix φ' * realMatrix ι'' by rw [← ratMatrixToReal_mul, ← hφ', ratMatrixToReal_mul]), ratMatrixToReal_mul, ← mulVec_mulVec]
  have hStableSubmoduleAux : ∀ {G G'} {W : Submodule ℝ (SquareMatrix m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have hSqMulMem : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (algebraicPeriodicity x).toSubmodule, up ℝ a * up ℝ a * y ∈ (algebraicPeriodicity x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have hRhoLinearMem : ∀ W : Submodule ℝ (SquareMatrix m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rhoRat ρ₀ x) ∈ W) → ∀ v, rhoLinear ρ v ∈ W := fun W k r v => by
    have := mem_of_tower_generators p (embedding_data_refl R.cut.1) hInitialBound (hStableSubmoduleAux (G' := degree4 ψ P) hACommuteP k) (fun x => by
      simpa only [realMatrix_one, one_mulVec, ← hθ, hKappaRho, up_rho, realMatrix_mulVec_cast] using! r x) ((h * realSquareMatrix α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, hRightInverse, realMatrix_one, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isAut_of_mem_component (mul_mem_component hMapSpec witness)).1.1, one_mulVec] at this
  have hProductSpanAux : ∀ W : Submodule ℝ (SquareMatrix m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rhoRat ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, rhoLinear ρ (realMatrix (φ * φ') *ᵥ v) ∈ W := fun W k r => mem_of_tower_generators p U' hLiftAux k fun x => by simpa only [hThetaRho, ← realMatrix_mulVec_cast, hMulVecPhiProduct] using r x
  obtain ⟨r1, b1, hFirstDenomSpec⟩ := hDist7 R.den.2.1
  obtain ⟨r2, b2, hSecondDenomSpec⟩ := hDist7 R.den.2.2.1
  obtain ⟨hAbsorb, first_index_card_le_two_pow_T, hEvalDenomSpec⟩ := hDist7 de
  choose hRespectsZero hNormPowBound2 hDenSpec using fun k => hDist7 (R.den.1 k)
  obtain ⟨coeffDen, hCoeffDenBound, hKappaDenomSpec⟩ := hDist7 ((hκ ⟨_, hS.le (nsmul_mem hBaseMem den4)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨firstMod, hPosLeX, hInitialDenomSpec⟩ := hDist7 hInitialBound.1
  obtain ⟨secondMod2, hBoundSq, hCompositeDenomSpec⟩ := hDist7 (denomBound_mul hDerivEval (denomBound_mul hIndep.2.2 hConstApproach.1))
  have hMLe21 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.chartData2.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have hDetBound7 : 0 < (killingMatrix2 D.L ℤ).det.natAbs ∧ (killingMatrix2 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [sq_le_mul_self, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, hQUpper, hDenomsDvdQ⟩ := exists_common_multiple_bounded hn hMLe21 c.factorial_pos hDenPos3 b1 b2 first_index_card_le_two_pow_T hNormPowBound2 hCoeffDenBound hPosLeX hBoundSq hDetBound7
  have hPowSmulMem : ∀ {x : SquareMatrix m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} hK6 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one hK6] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => smul_mem_lattice2 (hDenSpec k q (hDenomsDvdQ (.inl k)))
  have hScaleMem : ∀ x ∈ Λ m, q ^ 2 • degree4 ψ x ∈ Λ m := fun x w => by
    simpa only [adjoint_def, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (smul_mem_lattice2 (hSecondDenomSpec q (hDenomsDvdQ (.inr 1)))) (lam w).2.2.1) (smul_mem_lattice2 (hFirstDenomSpec q (hDenomsDvdQ (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := hPowSmulMem two_ne_zero (by
    obtain ⟨w, r⟩ : den4 * coeffDen ∣ q := hDenomsDvdQ (.inr 3)
    have := smul_mem_lattice2 (hKappaDenomSpec _ (dvd_mul_right coeffDen w))
    rwa [← hKappaRestrict (nsmul_mem hBaseMem den4), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (hDenomsDvdQ (.inr 7))
  have hQLeSq := Nat.le_self_pow two_ne_zero q
  obtain ⟨hCoreAux, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, adjoint_a_eq_neg p, R.pair.2.1⟩, hKappaOne, km, hKappaAdjoint, hKappaCommute, fun x r w => mem_adjoin_a_of_commute_all R.hCommutant2 r.symm
    (hRhoLinearMem _ (hSqMulMem r) fun v => hθ _ ▸ (w _ (hCommuteSum p₀ v)).symm), fun x r => kerFixedField p.cm.2.2.2.1 (R.hCommutant2 x (Commute.of_map up_injective5 (commute_of_mem_adjoin rfl r).symm)
      fun k => Commute.of_map up_injective5 (commute_of_mem_adjoin (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨hProductAux, hACommuteP⟩, pow_pos q0 2, by omega, hScaleMem,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← rhoLinear_single (ρ := ρ₀), hKappaRho]; exact frameZeroSet dq (hInitialDenomSpec q (hDenomsDvdQ (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, hKappaRestrict hBaseMem ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) hACommuteP.symm).eq, mul_assoc, hLeftInverse, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, hThetaRho, ← realMatrix_mulVec_cast, hMulVecPhi, realMatrix_mulVec_cast, realMatrix_mulVec_cast, mulVec_mulVec, ← up_rho]; exact frameZeroSet dq (hCompositeDenomSpec q (hDenomsDvdQ (.inr 5))) k⟩⟩
    ((hDenomsDvdQ (.inr 8)).pow two_ne_zero) hθ
  have hLeSelfPow := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, by positivity, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hQUpper 2) c) 13
  replace hScaleMem := fun x w => hPowSmulMem c0.ne' (hScaleMem x w)
  replace dq := fun k => hPowSmulMem c0.ne' (hPowSmulMem two_ne_zero (dq k))
  have hEvalPowAux := hPowSmulMem c0.ne' (hPowSmulMem two_ne_zero (smul_mem_lattice2 (hEvalDenomSpec q (hDenomsDvdQ (.inr 2)))))
  have hDetDvd : (killingMatrix2 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((hDenomsDvdQ (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, hExp⟩ := f.hIdem4
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam hCoreAux).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have hThetaCommuteRho : ∀ b ∈ Subalgebra.centralizer ℚ (generators6 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (rhoLinear ρ (realMatrix (φ * φ') *ᵥ v)) := fun b r =>
    hProductSpanAux _ (hSqMulMem (hACommuteTheta b)) fun x => hThetaCommute (hFLeAux r) (hCommuteSum p₀ _) (commute_of_mem_centralizer r x)
  have nz : rhoLinear ρ (realMatrix (φ * φ') *ᵥ countable_algebraicClosure_rat (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (SquareMatrix m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← realMatrix_mulVec_cast, ← hMulVecPhiProduct, realMatrix_mulVec_cast, ← hThetaRho, hF, ← hThetaMul (hCommuteSum p₀ _) (hFLeAux hExp), ← hθ, (IsUnit.of_mul_eq_one _ hProductAux).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ hLeftInverse).mul_right_eq_zero, map_eq_zero_iff _ up_injective5] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_hom_apply_eq_zero f.fx hKappaOne km (mul_mem (hCommuteSum p₀ _) (hFLeAux hExp)) r)) k)).elim)
  have hFixedAux := hF ▸ injective_of_mul_ne_zero p U' (hF ▸ hThetaCommuteRho _ hExp) nz
  have inj : Function.Injective (rhoLinear ρ) := (injective_iff_map_eq_zero _).2 fun v r => injective_of_mul_ne_zero p (embedding_data_refl R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [realMatrix_one, one_mulVec, map_one, mul_one, realMatrix_mulVec_cast] using left_ne_zero_of_mul nz)
    v (by simp [realMatrix_one, r])
  have hAffineMulVec : h *ᵥ realMatrix (α * ι) *ᵥ (realMatrix φ₀ *ᵥ c₁ + c₀) = realMatrix φ *ᵥ reindexRat (β * ι') c₁ + reindexRat (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, hMulVecPhi]
    refine congrArg _ (inj ?_)
    rw [← (lift_inverse_and_conj p hLiftedA).2.2, ← show _ = A' * rhoLinear ρ (realMatrix _ *ᵥ _) from hLiftEq _ (commute_offset_image p (toEmbedding5 σ)), mul_assoc, (lift_inverse_and_conj p hLiftedA).2.1, mul_one]; rfl
  have hCommuteTransfer : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (rhoLinear ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (rhoRat ρ₀ x)) → Commute y (θ (rhoRat ρ₀ x))) →
      Commute y (rhoLinear ρ (h *ᵥ realMatrix (α * ι) *ᵥ v)) := fun r k => mem_of_commuting_rational r (W := (algebraicPeriodicity _).toSubmodule.comap
    (rhoLinear ρ ∘ₗ h.mulVecLin ∘ₗ (realMatrix (α * ι)).mulVecLin)) fun x w => (hThetaRho x ▸ k x w :)
  have hA : (fun x => reindexRat φ x + reindexRat (α * ι) c₀) '' W.IsTrivialOn H (realSquareMatrix l') = (realMatrix (φ * φ') *ᵥ · + (realMatrix φ *ᵥ reindexRat (β * ι') c₁ + reindexRat (α * ι) c₀)) '' H'.X := by
    rw [← σ'.commutant_bound_of_pow_sub, Set.image_image]
    exact Set.image_congr fun x _ => by rw [ratMatrixToReal_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.commutant_bound_of_pow_sub.subset)
  rw [hA]
  generalize realMatrix φ *ᵥ reindexRat (β * ι') c₁ + reindexRat (α * ι) c₀ = c' at *
  have hCommuteThetaCorner : ∀ b ∈ Subalgebra.centralizer ℚ (generators6 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (doubledPeriodMatrix ρ z (realMatrix (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commute_doubledPeriodMatrix p (hACommuteTheta b).symm (by
      have := hCommuteTransfer (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => hThetaCommute (hFLeAux r) (hCommuteSum p₀ _) (w b rfl)
      rw [← hy₁, show realMatrix φ₀ *ᵥ _ + c₀ = realMatrix (φ₀ * φ₁) *ᵥ y₁ + (realMatrix φ₀ *ᵥ c₁ + c₀) by
        rw [ratMatrixToReal_mul, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, hMulVecPhiProduct, hAffineMulVec] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (hThetaCommuteRho b r (w - realMatrix ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ hPos13 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 hComp10
  choose w hw using cg
  have eg : up ℝ (Transfer4.queryKey g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have hIntMatrixMem : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.wittVariables.1 (show (up ℝ (Transfer4.queryKey g₀))ᵀ * _ * _ = _ by simpa only [map_mul, up_transpose] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at hComp10
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, realMatrix l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (Transfer4.queryKey g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst hThetaE
  have hOrderAux := hOrderAux p (posDef_condition_transfer p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have hThetaEIdempotent := (hThetaMul (hFLeAux hEMemCentralizer) (hFLeAux hEMemCentralizer)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := hThetaAdjointFixed (hFLeAux hEMemCentralizer) d0
  have hThetaCornerIdempotent := (hThetaMul (hFLeAux hExp) (hFLeAux hExp)).symm.trans (congrArg θ e1)
  have hThetaCornerFixed := hThetaAdjointFixed (hFLeAux hExp) e2
  have hCornerMulE := (hThetaMul (hFLeAux hExp) (hFLeAux hEMemCentralizer)).symm.trans (congrArg θ hIdem4)
  have FieldClosureComparison : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, hThetaCornerFixed] using congrArg (degree4 ψ) hCornerMulE
  have hCommute15 : ∀ {y}, y ∈ H'.X → Commute (doubledPeriodMatrix ρ z (realMatrix (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commute_doubledPeriodMatrix p (hACommuteTheta _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have hCommuteA : ∀ y, Commute (doubledPeriodMatrix ρ z y) (up ℝ a) := fun y => (commute_doubledPeriodMatrix p (Commute.refl _) (commute_productMultiplicity_a p y).symm).symm
  have hCommF := hCommuteThetaCorner _ hExp (by rw [e1, e1])
  have hCommWithG := commute_of_special sk g1 g2 E2 (hCommute15 hx) hComp10 hCornerMulE FieldClosureComparison (hCommF x') hOrderAux (hCommF x) hPos13 hScaleMem eg hIntMatrixMem hCoreAux (by
    have l := trace_le_of_commute sk hOrderAux hThetaCornerIdempotent hThetaCornerFixed (.one_right _) (hCommF x) (.one_left _)
    simp only [one_mul, sk.one2, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := commute_of_special sk g1 g2 E2 (hCommute15 hx) hComp10 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, hThetaEIdempotent]) (by rw [← mul_assoc, ← (hACommuteTheta _).eq, mul_assoc, hThetaEIdempotent])
    ((hCommuteA _).mul_right (hCommute15 hx')) hOrderAux ((hCommuteA _).mul_right (hCommute15 hx)) hPos13 hScaleMem eg hIntMatrixMem (by
      obtain ⟨r, k, w⟩ := hDist7 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (smul_mem_lattice2 (w 1 (le_antisymm k.2 k.1).dvd)) hEvalPowAux) (by
      have l := trace_le_of_commute sk hOrderAux hThetaEIdempotent E2 (hCommuteA _) (hCommute15 hx) (hACommuteTheta _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_up, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have hACommuteW : Commute (up ℝ a) w := nsmul_injective (mul_pos (pow_pos (by omega : 0 < Q) 13) hPos13) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * comm2 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (hACommuteTheta (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have hAdjointGCommuteCorner : degree4 ψ g * θ e₁ = θ e₁ * degree4 ψ g := by simpa only [sk.mul, hThetaCornerFixed] using congrArg (degree4 ψ) hCommWithG.eq
  have hAdjointCornerSum : degree4 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * degree4 ψ g := by rw [map_add, map_sub, sk.one2, sk.mul, hThetaCornerFixed]
  obtain ⟨G, v, hWitness, hGDef3, hOneLe11, aG, G2, ValuationFieldModels, hTwoLeShift⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) hOrderAux (hCommuteA _).symm
    (mul_pos (pow_pos (by omega) 4) hPos13) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem hIntMatrixMem hCoreAux) (hACommuteW.mul_right ((hACommuteTheta _).smul_right Q)) (by
      rw [hAdjointCornerSum]
      linear_combination (norm := noncomm_ring) hThetaCornerIdempotent + hThetaCornerIdempotent - hCommWithG.eq * θ e₁ - g * hThetaCornerIdempotent - θ e₁ * hAdjointGCommuteCorner - hThetaCornerIdempotent * degree4 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) hThetaCornerIdempotent - g * hThetaCornerIdempotent) fun b r k => ⟨hCommuteThetaCorner b r k x, by
      have u1 : θ e₁ * θ b = θ b := (hThetaMul (hFLeAux hExp) (hFLeAux r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have hThetaBMulCorner : θ b * θ e₁ = θ b := (hThetaMul (hFLeAux r) (hFLeAux hExp)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [hAdjointCornerSum, ← hAdjointGCommuteCorner, ← hCommWithG.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, hThetaBMulCorner, mul_one, sub_self, zero_add, ← mul_assoc]
      exact map_log_jacobian_det sk g1 g2 E2 (hCommute15 hx) hComp10 (by rw [← hThetaBMulCorner, mul_assoc, hCornerMulE]) (by rw [← u1, ← mul_assoc, FieldClosureComparison]) (hCommuteThetaCorner b r k x')⟩
  have hCutMap := pieceRange p (embedding_data_refl R.cut.1)
  simp only [realMatrix_one, mulVecLin_one, LinearMap.comp_id] at hCutMap
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, mul_inv_cancel2 alphaEmb, mul_one]
  refine (exists_equivariant_lift p U' inj hPos13 (by omega) dq hDetDvd hScaleMem (realMatrix_mul_ad_eq_ad_mul (basisChange_mul (basisChange_mul alphaEmb (p.inv i).1) (basisChange_inv alphaEmb)).2.2) (by
    rw [← ratMatrixToReal_mul, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, mul_inv_cancel2 alphaEmb, realMatrix_one]) cr (hACommuteTheta _).symm hThetaEIdempotent E2 hEvalPowAux FieldClosureComparison hFixedAux
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ hOrderAux (hCommF x) eg hIntMatrixMem g1 g2 hComp10 hCommWithG hGDef3 hWitness hOneLe11 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * hThetaCornerIdempotent) (ValuationFieldModels _ hExp) (ValuationFieldModels _ hEMemCentralizer) (hAffineMulVec ▸ hCommuteTransfer (S := generators6 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commute_productMultiplicity_a p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [up_rho, ← realMatrix_mulVec_cast]; exact (commute_offset_image p₀ U₀ _).symm⟩)
      fun x r => (ValuationFieldModels _ r).symm) (hRhoLinearMem _ (hStableSubmoduleAux aG hCutMap) fun x => hTwoLeShift 0 _ hCutMap ?_ _ ⟨x, rfl⟩)
    (hProductSpanAux _ (hStableSubmoduleAux aG (pieceRange p U')) fun x => hTwoLeShift 1 _ (pieceRange p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, up_injective5 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hThetaRho x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨realMatrix ι'' *ᵥ countable_algebraicClosure_rat x, ((hThetaRho _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (realMatrix_mulVec_cast _ x).symm).trans (hMulVecPhiProduct _)))).symm⟩
  rw [map_mul, map_mul _ _ (queryKey γ), show up ℝ (queryKey γ) = hgZero2 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end PureShimura2.CommutantLifting
