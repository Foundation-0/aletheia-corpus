/- Reading edition
States an effective height bound for nested embedding data, proves Ackermann-style numeric
estimates, and combines linear-algebra, positivity and lifting assumptions to establish
the bound.
-/

import P.PureShimura.H.HeightBoundedUnitaryAdjustment
import P.PureShimura.B.BoundedCommonMultipleAssembly
import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.R.RootsOfBoundedIntegerPolynomials

set_option autoImplicit false
noncomputable section
namespace PureShimura2.CommutantLifting
open Matrix Finset PureShimura2.L
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator AdmissibleExtension ExponentVector)
open SubdataAndModularForms (queryKey neatCompatibleMonoid GaussianFiltrationData FixedLocusEmbedding hMem8 complexRho Intertwining2 DualityCondition CutOutInWeight2 HasCompatibleGaloisLift)
open SubdataAndModularForms.A ModularFunctionBounds ModularFunctionBounds.GaloisTransferData
open ModularFunctionBounds.SubmoduleModel hiding M
open PureShimuraBounds2 (ReducedFourVertexData flagWeightsSatisfy HeightAtMost2)

def EffectiveHeightBound2 : Prop := ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, PureShimuraBounds2.ScaleAtLeast65536 R → n ≤ R → m₀ ≤ R → Datum2.n D₀ ≤ R →
  (∀ k, ReducedFourVertexData R (ρ₀ k)) → ReducedFourVertexData R a₀ → ReducedFourVertexData R φ₀ → ReducedFourVertexData R φ₁ → GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ →
  FixedLocusEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight2 H₀ y' s₀ → FixedLocusEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ Intertwining2 ρ₀ a₀ φ₀, b * hMem8 e₁ = hMem8 e₁ * b) →
  PureShimuraBounds2.LatticeExpressionJoinBound.boundedPolynomialMatrixLift R ρ₀ backMap a₀ (reindexRat φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ PureShimuraBounds2.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q → shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X → neatCompatibleMonoid D X α →
    l * α = α * t i → HasIntertwiningLift ρ ψ a (realSquareMatrix α) (e i) e' → hasBoundedDenominator X e' → FixedLocusEmbedding D l H φ (reindexRat (α * ι) c₀) → hasBoundedDenominator 1 φ → φ * ι' = α * ι * φ₀ →
    AdmissibleExtension H₀ H ι' X X → ExponentVector H ι' s₀ s → HasCompatibleGaloisLift H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : SquareMatrix m ℤ) A, 0 < N →
      A = (fun x => reindexRat φ x + reindexRat (α * ι) c₀) '' W.IsTrivialOn H (realSquareMatrix l') → ∀ x ∈ A, ∀ x' ∈ A, sameValueAt (d * N) g 1 → (Transfer4.queryKey g)ᵀ * ψ * Transfer4.queryKey g = ψ →
      Transfer4.queryKey g * (1 - e') = 1 - e' → realSquareMatrix (Transfer4.queryKey g) * (doubledPeriodMatrix ρ z x * realSquareMatrix e') = doubledPeriodMatrix ρ z x' * realSquareMatrix e' * realSquareMatrix (Transfer4.queryKey g) →
      ∃ γ ∈ D.level2 N, queryKey γ * l = l * queryKey γ ∧ act2 γ '' A = A ∧ act2 γ x = x' ∧
        ∀ y, reindexRat l y = y → realSquareMatrix (Transfer4.queryKey g) * (doubledPeriodMatrix ρ z y * realSquareMatrix e') = doubledPeriodMatrix ρ z (act2 γ y) * realSquareMatrix e' * realSquareMatrix (Transfer4.queryKey g)

theorem heightAtMost_of_weights {R : ℕ} {q : ℚ} (h : flagWeightsSatisfy R q) : HeightAtMost2 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds2.K.EqualityExpansion.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds2.K.EqualityExpansion.inv2 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds2.K.EqualityExpansion.den p1 c' e']
theorem le_ack (k R : ℕ) : GrowthBounds.E k R ≤ PureShimuraBounds2.A k R := by
  have t : ∀ x j, GrowthBounds.slotDegree j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [GrowthBounds.tower_succ2, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [GrowthBounds.E_succ, PureShimuraBounds2.Setup6.A_succ_eq]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (GrowthBounds.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem factorial_bound_le_ack {Q c n m : ℕ} (g : PureShimuraBounds2.ScaleAtLeast65536 Q) (h : c ≤ GrowthBounds.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ PureShimuraBounds2.A 23 Q :=
  (GrowthBounds.le_E_succ_of_Le g (GrowthBounds.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.factorial3 (.pairSub h)) (.factorial3 (.pairSub (GrowthBounds.le_E 22 Q))))
    (.mul .discriminant_estimates_le_bound (.mul (.pairSub (GrowthBounds.le_E_of_le 22 v)) (.pairSub (GrowthBounds.le_E_of_le 22 u))))) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound) (.add (.pairSub (GrowthBounds.le_E_of_le 22 u)) .discriminant_estimates_le_bound)) .discriminant_estimates_le_bound) (.pairSub h))
    .discriminant_estimates_le_bound))).trans (le_ack 23 Q)
section
variable {D H H' : Datum2} {m Q : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a f : SquareMatrix m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ psiPrime2 : SquareMatrix m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev CompositeExtensionData := IsAdmissibleData2 ψ a f (Algebra.adjoin ℚ (generators6 ρ a φ)) (Subalgebra.centralizer ℚ (generators6 ρ a (φ * φ'))) ![LinearMap.range (rhoRat ρ),
  LinearMap.range (rhoRat ρ ∘ₗ (φ * φ').mulVecLin)]
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem extension_data_transfer {y : Vec2 D.n ℝ} (F : CompositeExtensionData ρ ψ a f φ φ' psiPrime2) (hΨ : rowSchedule (fun U : DualityCondition ρ ψ a y (φ * φ') f => U.ext) Ψ) : CompositeExtensionData ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 hComp10 hGAux hGSpec => ?_⟩
  have sk := F.fx.sk
  have hCentral2 := F.hIdem4.2.2
  have cm : ∀ {H : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (generators6 ρ a φ) ↔ hMem8 b ∈ Intertwining2 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map up_injective5⟩).trans mem_commutant_iff.symm
  obtain ⟨h1, h2, h3, h4, h5, hPsiConclusion⟩ := hΨ g _ rfl (sk.wittVariables.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (hMem8 f, hMem8 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (hMem8 f, hMem8 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (hComp10 _ (mul_mem (mul_mem hCentral2 r) hCentral2) (by simp only [← mul_assoc, F.hIdem4.1, mul_assoc _ f f])).eq)
    (mem_span_up_centralizer_of_commute (mem_commutant_iff.1 r))) hGAux hGSpec
  refine ⟨h1, h2, sk.wittVariables.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (hMem8 1 *ᵥ fun i => x i)
    rw [complexRho_cast_mulVec, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rhoLinear_single i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := hPsiConclusion fun i => x i
  rw [complexRho_cast_mulVec] at r
  exact ⟨_, sum_mem_of_generators_mem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem exists_bounded_schedule (lin : PseudoInverseHeightBound) (g : PureShimuraBounds2.ScaleAtLeast65536 Q) (mQ : m ≤ Q) (hDimLeQ : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (hRhoSpec3 : ∀ k, ReducedFourVertexData Q (ρ k)) (haStep : ReducedFourVertexData Q a)
    (hPhiHeight : ReducedFourVertexData Q φ) (hCoreInput3 : ReducedFourVertexData Q φ') (isFormula_set_eq : ReducedFourVertexData Q f) (hCoeffHeight8 : ∀ i j, PureShimuraBounds2.productCoeff Q (Ψ i j)) (F : CompositeExtensionData ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ GrowthBounds.E 22 Q, rowSchedule (fun _ : True => exists_integral_unitary_adjustment F hS) c := by
  replace g : GrowthBounds.ScaleAtLeast65536 Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, ReducedFourVertexData Q x → EntriesBounded 0 Q x := fun h i j => heightAtMost_of_weights (h i j)
  have s : ∀ {H : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, EntriesBounded 1 Q φ → ∀ i, EntriesBounded 4 Q (rhoRat ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (sum4 g hDimLeQ fun k => exponent_arith_bound g (PureShimuraBounds2.B.matrixTracedHeight.smul (h.smooth_hypersurfaces_result k i) ((z (hRhoSpec3 k)).mono (l := 1)).smooth_hypersurfaces_result)).mono
  have hMSqTowerBound : GrowthBounds.Le 1 Q (m * m) := .mul (.pairSub mQ) (.pairSub mQ)
  have hMSqLeTower : m * m ≤ GrowthBounds.E 4 Q := GrowthBounds.up (GrowthBounds.le_E_one_of_Le g hMSqTowerBound.mono)
  have hATowerBound : EntriesBounded 4 Q a := (z haStep).mono
  have e : generators6 ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => rhoRat ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← GrowthBounds.E_comp 18 4]
  refine exists_bounded_unitary_adjustment_of_height (g.E 4) hMSqLeTower lin F hS (Set.forall_mem_insert.2 ⟨hATowerBound, Set.forall_mem_range.2 fun k => (z (hRhoSpec3 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨hATowerBound, Set.forall_mem_range.2 (s (z hPhiHeight).mono)⟩) ?_ ((z isFormula_set_eq).mono (l := 4)) fun i j k =>
      GrowthBounds.le_E_of_le 4 (heightAtMost_of_weights ((hCoeffHeight8 i j).2 k)).2
  rw [e]
  exact fun x => mem_span_bounded (g.E 4) hMSqLeTower lin (GrowthBounds.up (GrowthBounds.le_E_one_of_Le g (GrowthBounds.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.pairSub hQ') .discriminant_estimates_le_bound) hMSqTowerBound))))
    (by exact Option.forall.2 ⟨hATowerBound, s (mul_rect g ((Fintype.card_fin _).trans_le hQ) (z hPhiHeight) (z hCoreInput3))⟩)
end

set_option maxHeartbeats 1000000 in
theorem effective_bound_of_assumptions (lin : PseudoInverseHeightBound) (pos : GlobalPositivityFromOnePoint) (ld : subdatumConstruction) : EffectiveHeightBound2 := by
  rintro D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ hQBound mQ hDimLeQ hRhoSpec3 haStep hPhiHeight hCoreInput3 d₀ σ₀ cut σ₁ hIdem4 hc ⟨U, isFormula_set_eq, Ψ, hCoeffHeight8, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (toEmbedding5 σ₀).comp (toEmbedding5 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.commutant_bound_of_pow_sub.superset ⟨cut.chartData2.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := compatibility_of_successive_data d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (toEmbedding5 σ₀) (σ₀.commutant_bound_of_pow_sub.subset ⟨y', cut.chartData2.2.2.2, rfl⟩).1 hc U
  replace f := extension_data_transfer (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans hDimLeQ)
  obtain ⟨c, hCBound, c0, core⟩ := exists_bounded_schedule lin g₀ mQ hDimLeQ h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) hRhoSpec3 haStep hPhiHeight hCoreInput3 isFormula_set_eq hCoeffHeight8 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.chartData2.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨denom, hDenPos3, hda, hDenFactorial⟩ : ∃ denom : ℕ, 0 < denom ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, denom • a₀ i.1 i.2 = z) ∧ denom = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => factorial_smul_rat_int_of_den_le (heightAtMost_of_weights (haStep _ _)).2, rfl⟩
  have hFLeAux := f.le.2.1
  have hEMemCentralizer : e₀ i ∈ Subalgebra.centralizer ℚ (generators6 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, left_mul_eq_self σ₀])⟩
  refine ⟨(c.factorial + denom + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, hDenFactorial ▸ factorial_bound_le_ack g₀ hCBound hQBound mQ, ?_⟩
  clear g₀ hCBound hDenFactorial
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn hInitialBound ex R ⟨kappa, hκ, hm⟩ ⟨alphaEmb, witness, -⟩ hl ⟨A, hA2, eA⟩ de σ hDerivEval hφ hConstApproach ex' ⟨β, hIndep, hβ⟩
  have p := R.pair.1
  have sk := exists_poincare_approximants p
  obtain ⟨H', φ', ι'', σ', -, hφ', hLiftAux, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) hConstApproach
    (fun _ => ex' j) hIndep hβ
  have U' := (toEmbedding5 σ).comp (toEmbedding5 σ')
  obtain ⟨h, hMapSpec, A', hLiftedA, hh, hLiftEq⟩ := exists_lift_of_framework p (toEmbedding5 σ) _ hIndep.2.1
  have hProductSpec := mul24 hLiftedA hA2
  have hConjAEq : A * up ℝ (e i) * degree4 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (lift_inverse_and_conj p hA2).2.1, mul_one]; rfl)
  have cr := hConjAEq ▸ fixed_iff_commute p alphaEmb hl hA2
  have hConjProductEq : A' * A * up ℝ (e i) * degree4 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (degree4 ψ A), hConjAEq, ← mul_assoc,
      ← (hLiftEq _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← ratMatrixToReal_mul, left_mul_eq_self σ])).eq, mul_assoc, (lift_inverse_and_conj p hLiftedA).2.1, mul_one]
  generalize A' * A = P at hProductSpec hConjProductEq
  obtain ⟨hProductAux, hLeftInverse, hRightInverse⟩ := lift_inverse_and_conj p hProductSpec
  obtain ⟨κ, hKappaCommute, hKappaRestrict⟩ : ∃ κ : SquareMatrix m₀ ℚ →ₗ[ℚ] SquareMatrix m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = kappa ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨kappa.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg kappa (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have hKappaOne : κ 1 = 1 := (hKappaRestrict (one_mem _)).trans (map_one kappa)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [hKappaRestrict r, hKappaRestrict s, hKappaRestrict (mul_mem r s), ← map_mul]; rfl
  have hKappaAdjoint : ∀ {x}, x ∈ B a₀ → κ (degree4 backMap x) = degree4 ψ (κ x) := fun r => by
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
  have hThetaAdjointFixed : ∀ {x}, x ∈ B a₀ → degree4 backMap x = x → degree4 ψ (θ x) = θ x := fun r s => by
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
  obtain ⟨r1, hFirstDenomBound, hFirstDenomSpec⟩ := hDist7 R.den.2.1
  obtain ⟨r2, hSecondDenomBound, hSecondDenomSpec⟩ := hDist7 R.den.2.2.1
  obtain ⟨evalDenom, hEvalDenomBound, hEvalDenomSpec⟩ := hDist7 de
  choose hRespectsZero hNormPowBound2 hDenSpec using fun k => hDist7 (R.den.1 k)
  obtain ⟨kappaDenom, hKappaDenomBound, hKappaDenomSpec⟩ := hDist7 ((hκ ⟨_, hS.le (nsmul_mem hBaseMem denom)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨initialDenom, hInitialDenomBound, hInitialDenomSpec⟩ := hDist7 hInitialBound.1
  obtain ⟨compositeDenom, hCompositeDenomBound, hCompositeDenomSpec⟩ := hDist7 (denomBound_mul hDerivEval (denomBound_mul hIndep.2.2 hConstApproach.1))
  have hMLeBaseMulN : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.chartData2.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have hDetAbsBounds : 0 < (killingMatrix2 D.L ℤ).det.natAbs ∧ (killingMatrix2 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [sq_le_mul_self, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, hQUpper, hDenomsDvdQ⟩ := exists_common_multiple_bounded hn hMLeBaseMulN c.factorial_pos hDenPos3 hFirstDenomBound hSecondDenomBound hEvalDenomBound hNormPowBound2 hKappaDenomBound hInitialDenomBound hCompositeDenomBound hDetAbsBounds
  have hPowSmulMem : ∀ {x : SquareMatrix m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} hK6 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one hK6] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => smul_mem_lattice2 (hDenSpec k q (hDenomsDvdQ (.inl k)))
  have hSqSmulAdjointMem : ∀ x ∈ Λ m, q ^ 2 • degree4 ψ x ∈ Λ m := fun x w => by
    simpa only [adjoint_def, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (smul_mem_lattice2 (hSecondDenomSpec q (hDenomsDvdQ (.inr 1)))) (lam w).2.2.1) (smul_mem_lattice2 (hFirstDenomSpec q (hDenomsDvdQ (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := hPowSmulMem two_ne_zero (by
    obtain ⟨w, r⟩ : denom * kappaDenom ∣ q := hDenomsDvdQ (.inr 3)
    have := smul_mem_lattice2 (hKappaDenomSpec _ (dvd_mul_right kappaDenom w))
    rwa [← hKappaRestrict (nsmul_mem hBaseMem denom), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (hDenomsDvdQ (.inr 7))
  have hQLeSq := Nat.le_self_pow two_ne_zero q
  obtain ⟨hCoreAux, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, adjoint_a_eq_neg p, R.pair.2.1⟩, hKappaOne, km, hKappaAdjoint, hKappaCommute, fun x r w => mem_adjoin_a_of_commute_all R.hCommutant2 r.symm
    (hRhoLinearMem _ (hSqMulMem r) fun v => hθ _ ▸ (w _ (hCommuteSum p₀ v)).symm), fun x r => kerFixedField p.cm.2.2.2.1 (R.hCommutant2 x (Commute.of_map up_injective5 (commute_of_mem_adjoin rfl r).symm)
      fun k => Commute.of_map up_injective5 (commute_of_mem_adjoin (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨hProductAux, hACommuteP⟩, pow_pos q0 2, by omega, hSqSmulAdjointMem,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← rhoLinear_single (ρ := ρ₀), hKappaRho]; exact frameZeroSet dq (hInitialDenomSpec q (hDenomsDvdQ (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, hKappaRestrict hBaseMem ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) hACommuteP.symm).eq, mul_assoc, hLeftInverse, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, hThetaRho, ← realMatrix_mulVec_cast, hMulVecPhi, realMatrix_mulVec_cast, realMatrix_mulVec_cast, mulVec_mulVec, ← up_rho]; exact frameZeroSet dq (hCompositeDenomSpec q (hDenomsDvdQ (.inr 5))) k⟩⟩
    ((hDenomsDvdQ (.inr 8)).pow two_ne_zero) hθ
  have hQSqLePow := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hQUpper 2) c) 13
  replace hSqSmulAdjointMem := fun x w => hPowSmulMem c0.ne' (hSqSmulAdjointMem x w)
  replace dq := fun k => hPowSmulMem c0.ne' (hPowSmulMem two_ne_zero (dq k))
  have hEvalPowAux := hPowSmulMem c0.ne' (hPowSmulMem two_ne_zero (smul_mem_lattice2 (hEvalDenomSpec q (hDenomsDvdQ (.inr 2)))))
  have hDetDvdPow : (killingMatrix2 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((hDenomsDvdQ (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, hCentral2⟩ := f.hIdem4
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam hCoreAux).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have hThetaCommuteRho : ∀ b ∈ Subalgebra.centralizer ℚ (generators6 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (rhoLinear ρ (realMatrix (φ * φ') *ᵥ v)) := fun b r =>
    hProductSpanAux _ (hSqMulMem (hACommuteTheta b)) fun x => hThetaCommute (hFLeAux r) (hCommuteSum p₀ _) (commute_of_mem_centralizer r x)
  have nz : rhoLinear ρ (realMatrix (φ * φ') *ᵥ countable_algebraicClosure_rat (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (SquareMatrix m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← realMatrix_mulVec_cast, ← hMulVecPhiProduct, realMatrix_mulVec_cast, ← hThetaRho, hF, ← hThetaMul (hCommuteSum p₀ _) (hFLeAux hCentral2), ← hθ, (IsUnit.of_mul_eq_one _ hProductAux).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ hLeftInverse).mul_right_eq_zero, map_eq_zero_iff _ up_injective5] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_hom_apply_eq_zero f.fx hKappaOne km (mul_mem (hCommuteSum p₀ _) (hFLeAux hCentral2)) r)) k)).elim)
  have hFixedAux := hF ▸ injective_of_mul_ne_zero p U' (hF ▸ hThetaCommuteRho _ hCentral2) nz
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
  rintro N g₀ _ groupElement rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 hComp10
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
  have hCutAux := hOrderAux p (posDef_condition_transfer p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have hThetaEIdempotent := (hThetaMul (hFLeAux hEMemCentralizer) (hFLeAux hEMemCentralizer)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := hThetaAdjointFixed (hFLeAux hEMemCentralizer) d0
  have hThetaCornerIdempotent := (hThetaMul (hFLeAux hCentral2) (hFLeAux hCentral2)).symm.trans (congrArg θ e1)
  have hThetaCornerFixed := hThetaAdjointFixed (hFLeAux hCentral2) e2
  have hCornerMulE := (hThetaMul (hFLeAux hCentral2) (hFLeAux hEMemCentralizer)).symm.trans (congrArg θ hIdem4)
  have hEMulCorner : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, hThetaCornerFixed] using congrArg (degree4 ψ) hCornerMulE
  have hCommuteThetaE : ∀ {y}, y ∈ H'.X → Commute (doubledPeriodMatrix ρ z (realMatrix (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commute_doubledPeriodMatrix p (hACommuteTheta _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have hCommuteA : ∀ y, Commute (doubledPeriodMatrix ρ z y) (up ℝ a) := fun y => (commute_doubledPeriodMatrix p (Commute.refl _) (commute_productMultiplicity_a p y).symm).symm
  have hCommuteThetaCorner2 := hCommuteThetaCorner _ hCentral2 (by rw [e1, e1])
  have hGCommuteCorner := commute_of_special sk g1 g2 E2 (hCommuteThetaE hx) hComp10 hCornerMulE hEMulCorner (hCommuteThetaCorner2 x') hCutAux (hCommuteThetaCorner2 x) groupElement hSqSmulAdjointMem eg hIntMatrixMem hCoreAux (by
    have l := trace_le_of_commute sk hCutAux hThetaCornerIdempotent hThetaCornerFixed (.one_right _) (hCommuteThetaCorner2 x) (.one_left _)
    simp only [one_mul, sk.one2, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := commute_of_special sk g1 g2 E2 (hCommuteThetaE hx) hComp10 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, hThetaEIdempotent]) (by rw [← mul_assoc, ← (hACommuteTheta _).eq, mul_assoc, hThetaEIdempotent])
    ((hCommuteA _).mul_right (hCommuteThetaE hx')) hCutAux ((hCommuteA _).mul_right (hCommuteThetaE hx)) groupElement hSqSmulAdjointMem eg hIntMatrixMem (by
      obtain ⟨r, k, w⟩ := hDist7 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (smul_mem_lattice2 (w 1 (le_antisymm k.2 k.1).dvd)) hEvalPowAux) (by
      have l := trace_le_of_commute sk hCutAux hThetaEIdempotent E2 (hCommuteA _) (hCommuteThetaE hx) (hACommuteTheta _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_up, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have hACommuteW : Commute (up ℝ a) w := nsmul_injective (mul_pos (pow_pos (by omega : 0 < Q) 13) groupElement) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * comm2 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (hACommuteTheta (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have hAdjointGCommuteCorner : degree4 ψ g * θ e₁ = θ e₁ * degree4 ψ g := by simpa only [sk.mul, hThetaCornerFixed] using congrArg (degree4 ψ) hGCommuteCorner.eq
  have hAdjointCornerSum : degree4 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * degree4 ψ g := by rw [map_add, map_sub, sk.one2, sk.mul, hThetaCornerFixed]
  obtain ⟨G, v, hV, hGEq, hGSpec2, aG, G2, hVAux, hShiftBound⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) hCutAux (hCommuteA _).symm
    (mul_pos (pow_pos (by omega) 4) groupElement) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem hIntMatrixMem hCoreAux) (hACommuteW.mul_right ((hACommuteTheta _).smul_right Q)) (by
      rw [hAdjointCornerSum]
      linear_combination (norm := noncomm_ring) hThetaCornerIdempotent + hThetaCornerIdempotent - hGCommuteCorner.eq * θ e₁ - g * hThetaCornerIdempotent - θ e₁ * hAdjointGCommuteCorner - hThetaCornerIdempotent * degree4 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) hThetaCornerIdempotent - g * hThetaCornerIdempotent) fun b r k => ⟨hCommuteThetaCorner b r k x, by
      have u1 : θ e₁ * θ b = θ b := (hThetaMul (hFLeAux hCentral2) (hFLeAux r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have hThetaBMulCorner : θ b * θ e₁ = θ b := (hThetaMul (hFLeAux r) (hFLeAux hCentral2)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [hAdjointCornerSum, ← hAdjointGCommuteCorner, ← hGCommuteCorner.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, hThetaBMulCorner, mul_one, sub_self, zero_add, ← mul_assoc]
      exact map_log_jacobian_det sk g1 g2 E2 (hCommuteThetaE hx) hComp10 (by rw [← hThetaBMulCorner, mul_assoc, hCornerMulE]) (by rw [← u1, ← mul_assoc, hEMulCorner]) (hCommuteThetaCorner b r k x')⟩
  have hCutMap := pieceRange p (embedding_data_refl R.cut.1)
  simp only [realMatrix_one, mulVecLin_one, LinearMap.comp_id] at hCutMap
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, mul_inv_cancel2 alphaEmb, mul_one]
  refine (exists_equivariant_lift p U' inj groupElement (by omega) dq hDetDvdPow hSqSmulAdjointMem (realMatrix_mul_ad_eq_ad_mul (basisChange_mul (basisChange_mul alphaEmb (p.inv i).1) (basisChange_inv alphaEmb)).2.2) (by
    rw [← ratMatrixToReal_mul, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, mul_inv_cancel2 alphaEmb, realMatrix_one]) cr (hACommuteTheta _).symm hThetaEIdempotent E2 hEvalPowAux hEMulCorner hFixedAux
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ hCutAux (hCommuteThetaCorner2 x) eg hIntMatrixMem g1 g2 hComp10 hGCommuteCorner hGEq hV hGSpec2 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * hThetaCornerIdempotent) (hVAux _ hCentral2) (hVAux _ hEMemCentralizer) (hAffineMulVec ▸ hCommuteTransfer (S := generators6 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commute_productMultiplicity_a p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [up_rho, ← realMatrix_mulVec_cast]; exact (commute_offset_image p₀ U₀ _).symm⟩)
      fun x r => (hVAux _ r).symm) (hRhoLinearMem _ (hStableSubmoduleAux aG hCutMap) fun x => hShiftBound 0 _ hCutMap ?_ _ ⟨x, rfl⟩)
    (hProductSpanAux _ (hStableSubmoduleAux aG (pieceRange p U')) fun x => hShiftBound 1 _ (pieceRange p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, up_injective5 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hThetaRho x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨realMatrix ι'' *ᵥ countable_algebraicClosure_rat x, ((hThetaRho _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (realMatrix_mulVec_cast _ x).symm).trans (hMulVecPhiProduct _)))).symm⟩
  rw [map_mul, map_mul _ _ (queryKey γ), show up ℝ (queryKey γ) = hgZero2 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end PureShimura2.CommutantLifting
