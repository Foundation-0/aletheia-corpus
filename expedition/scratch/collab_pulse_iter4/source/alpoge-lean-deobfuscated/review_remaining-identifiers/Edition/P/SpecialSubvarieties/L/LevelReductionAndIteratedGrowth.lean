/- Reading edition
Collects facts on iterated growth functions, monotone congruence subgroups, lowering level
conditions from nine to seven, divisibility by three and building fibre data for tower
bounds.
-/

import P.SpecialSubvarieties.I.IntegralDescentOfHomogeneousEquations
import P.SpecialSubvarieties.C.ClosedFibersAndSchemeAssembly
import P.SpecialSubvarieties.S.SizeMonotonicityAndRefinement
import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.SpecialPoints.T.ThetaPowerGraphAndGrowthBounds
import P.SpecialPoints.F.FinitePowersOfPeriodDomains
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ShimuraComponentBounds.EntrywiseAnalyticAt
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel Set OptimalSubvarietyBounds
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar integerLogHeight coeffBound2 scaledThetaPairs isBoundedDatum)
open GrowthBounds (Le E le_E_one_of_Le)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open ZilberPink3 (RankPresentation StepFiber)

theorem tensor_product_construction (adjugateTracePairing : complexEquivalenceExtension) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : ScaleAtLeast65536 R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : coeffBound2 R C₁) (d₂ : coeffBound2 R C₂) (g : ∀ i, coeffBound2 R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    coeffBound2 (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := equivalenceExtension.hcLe3 adjugateTracePairing b
  have : levelPowerOperator (hcLe3 b) j 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d₁).comp
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d₂).comp
  have := fun i => (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) (g i)).comp
  exact predicate_bound_at_level (hcLe3 b) 45
def IntegralBasisChangeBound : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : Datum2) j (e : Fin j × Fin D.n ≃ Fin E.n), PureShimuraBounds2.U.PowerOfTwoConstraints e → ∀ p q,
  PureShimuraBounds2.U.shiftedVertexProduct e q ∈ PureShimura2.orbitSet (E.level2 M) {PureShimuraBounds2.U.shiftedVertexProduct e p} → ∀ i, q i ∈ PureShimura2.orbitSet (D.level2 M) {p i}
theorem card_le_E_one {g r M R : ℕ} (b : ScaleAtLeast65536 R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ E 1 R := le_E_one_of_Le b (by
  have r' : ∀ {j}, Le j R r := Le.pairSub (by omega)
  have g' : ∀ {j}, Le j R g := Le.pairSub (by omega)
  refine Le.of_le2 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.discriminant_estimates_le_bound).mul ((Le.pairSub m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : Scheme2} {g r M R m n k : ℕ}
theorem exists_model_with_given_periods (γ : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (m : ℕ) : ScaleAtLeast65536 (F^[m] R) := b.trans (iterate_mono_count (m := 0) γ (Nat.zero_le m) R)
theorem intStep {x : ℕ} (γ : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (le_E_one_of_Le (exists_model_with_given_periods γ b m) h).trans (iterate_bound_step γ (exists_model_with_given_periods γ b m) le_rfl)
theorem haStep {x : ℕ} (γ : MonotoneWithAckermannLowerBound F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (aLeM γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem assemble_theta_level_estimates {D : Datum2} (d : m ∣ n) : D.level2 n ≤ D.level2 m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem level_seven_of_level_nine (h : ZilberPink3.logT 9 g M) : ZilberPink3.logT 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by omega) _)).trans h.2⟩
theorem three_dvd_admissible_level (h : ZilberPink3.logT 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (GrowthBounds.le_E 9 _))).trans h.2
theorem exists_local_datum (a : OptimalSubvarietyInputs) (lm : RationalPeriodMapAtLevel) (fa : embeddingFactorizationBound F S) (h : ZilberPink3.logT 9 g M) (r : ℕ) (B : MixedDatum g) : RationalPeriodMap B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : MixedShimura2.AsympMonotone g r M ⊥) (ε : Fin 𝒟.n ≃ MixedShimura2.PreservesUpper g r M) (f : QuasiperiodicLift S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = MixedShimura2.co M T (ε i)) ∧
      ∀ Q R, ScaleAtLeast65536 Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → IsBoundedContext B R → layeredSizeAtMost ⟨r, ⊥, 𝒟, B⟩ R ∧ natSmulCancels f.toFamily2 (F R) := by
  have l := lm g M (level_seven_of_level_nine h) r B _ _ _ ((S.C B.D).base M h.1 (three_dvd_admissible_level h)).1
  obtain ⟨c, hWitness, hWeightedBound⟩ := l.level2.2.2.1
  obtain ⟨⟨hHeightLeft, hHeightRight⟩, -⟩ := a.b.hDefMatrix _ r _ c hWitness hWeightedBound
  obtain ⟨𝒟, ε, d, q⟩ := ZilberPink3.ProjectiveTransfer.exists_linear_coordinate_family a.l.hMatrixInput (a.b.hMLeB2 _ _ _ c hWitness hWeightedBound) hHeightRight
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(GrowthBounds.E_mono 95 v).trans w, u.trans ((GrowthBounds.le_E 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((GrowthBounds.up (card_le_E_one b u v)).trans w), fun i => (d i).trans_le (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable (a : OptimalSubvarietyInputs) (fx : GrowthBounds.IsTrivialOn) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (adjugateTracePairing : complexEquivalenceExtension) (defectIdeal : LatticeIndexBound) (algebraic_height_properties : algebraicHeightProperties) (kerFixedField : boundedPrimitiveElementStatement) (scale2 : PureShimuraBounds2.U.auxiliaryStatement2) (sl : IntegralBasisChangeBound) (bL : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility)
  (lm : RationalPeriodMapAtLevel) (projectiveNumerator : ProductOptimalTransfer) (slotDegree : ProductClosedTransfer) (x : TenVarPoly F S) (fa : embeddingFactorizationBound F S) (zp : LiftedFinitenessCount F S)
include a fx p1 adjugateTracePairing defectIdeal algebraic_height_properties kerFixedField scale2 sl bL lm projectiveNumerator slotDegree x fa zp
theorem pow {B : MixedDatum g} (lv : ZilberPink3.logT 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : IsBoundedContext B Q) (l : j ≤ Q) : ∃ isSpecial neighborhood,
    PowerOfTwoConstraints (B.X r) (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) (SpecialSet2 M ⊥) (uniformAuxiliaryCoordinateData M ⊥) j ((g + r) ^ 2 + B.E.n) isSpecial neighborhood ∧ ∀ R ≤ Q, ∀ 𝒢, RankPresentation R 𝒢 →
      OptimalCountBound2 (BoxCombinatorics.piPower j (B.X r)) (BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) isSpecial (F^[30] Q)
        (StepFiber (BoxCombinatorics.piPower j (B.X r)) (BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.inducedMap.toMonotoneWithAckermannLowerBound
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => iterate_mono_count γ h Q
  have hSqAddLeIterate : Q * Q + 65536 ≤ F^[1] Q := intStep γ b 0 (((Le.pairSub le_rfl).mul (Le.pairSub le_rfl)).add Le.discriminant_estimates_le_bound)
  have hDimLeSq : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, hProductBound⟩ := scale2 B.D j
  obtain ⟨B', rfl, s'⟩ := x.main_reduction (g * j) D' (Q * Q) (by omega) (hProductBound Q s.1 l)
  obtain ⟨M', d, hLevel, v'⟩ : ∃ M', M ∣ M' ∧ ZilberPink3.logT 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, intStep γ b 2 ((Le.pairSub (v.trans (up (m := 0) (by omega)))).mul (Le.pairSub (iterate_bound_step (m := 1) γ le_add_self (by omega))).factorial3)⟩
  obtain ⟨h, -⟩ := exists_local_datum a lm fa lv r B
  obtain ⟨-, hLevelSpec, ε₁, f₁, e₁, k₁⟩ := exists_local_datum a lm fa ⟨hLevel.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := exists_local_datum a lm fa hLevel (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := iterate_bound_step γ (exists_model_with_given_periods γ b 3) le_rfl
  replace s' := bounded_mono239 s' ((apply_le_iterate_succ5 (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := bounded_mono239 s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (exists_model_with_given_periods γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (exists_model_with_given_periods γ b 3) ((hDimLeSq.trans (le_self_add.trans hSqAddLeIterate)).trans (up (by omega))) v' w s'
  have L : PureShimuraBounds2.logT M (F^[4] Q) := ⟨lv.1, three_dvd_admissible_level lv, v.trans (up (m := 0) (by omega))⟩
  have L' : PureShimuraBounds2.logT M' (F^[4] Q) := ⟨hLevel.1, three_dvd_admissible_level hLevel, v'.trans (up (by omega))⟩
  have hIterateSucc : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.inducedMap _ _ (blockProjectionMatrix e i) 0 M' M _ s'.1 s.1 L' L (fun a k => bounded_polynomial_root_of_idempotent s.1.1 (by
    simp only [blockProjectionMatrix, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => bounded_polynomial_root_of_idempotent s.1.1 (mul_zero (0 : ℝ))) (block_projection_properties p i).1
  simp only [(block_projection_properties p _).2] at G
  have hRankM := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have hRankOther := (x.nm.nm _ M' _ s'.1 L').r
  rw [hIterateSucc] at c₁ c₂ n₂ G hRankM r2 hRankOther
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' hLevel.1 d
  have hDimLeIterate := ((card_le_E_one b u v).trans (iterate_bound_step (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have hJLeIterate := l.trans (up (m := 0) (n := 5) (by omega))
  have hCardFinLe : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have hMapMemProduct : ∀ z ∈ BoxCombinatorics.piPower j (B.X r), shiftedVertexProduct e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : coeffBound2 (F^[10] Q) (scaledThetaPairs (BoxCombinatorics.piPower j (B.X r)) (BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) fun z => f.toFamily2.θ (shiftedVertexProduct e z)) := by
    refine PureShimuraBounds2.K.P.predicate_bound_mono ((congrArg (coeffBound2 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (tensor_product_construction adjugateTracePairing (exists_model_with_given_periods γ b 5) hJLeIterate hDimLeIterate (hCardFinLe hRankM) (hCardFinLe (t₁.1.2.1.trans (up (by omega))))
      (hCardFinLe r2) (hCardFinLe (t₂.1.2.1.trans (up (by omega)))) (hCardFinLe hRankOther) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (haStep γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, hMapMemProduct z m, t', t1, rfl⟩, fun i => hLevelSpec.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (shiftedVertexProduct e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (hMapMemProduct z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (block_of_flatten_blocks (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, hBaseRelation⟩, X, V', V, y, t, t0, o, hParamLeft, hParamRight⟩
    rw [funext hParamRight] at hBaseRelation
    obtain ⟨τ, hTauSpec, rfl⟩ := (orthogonal_of_tensor2 (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) hBaseRelation (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (orthogonal_of_tensor2 (a := hLevelSpec.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' liftHom9 σ1 q using fun i => (o i).2
    have hBlockMem : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((flatten_blocks_of_vector z).symm ▸ m)
    choose β hBetaNeZero hβ using fun i => show NonzeroScalarProportional ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (liftHom9 i)) hTauSpec, by
        rw [mul_smul, eq_inv_smul_iff₀ (liftHom9 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, assemble_theta_level_estimates d g,
        _, (flatten_blocks_of_vector _).symm, (flatten_blocks_of_vector _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (hBlockMem _ m₀.2 i) _ (hBlockMem _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, hBlockMem _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (hBetaNeZero i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) hTauSpec, Prod.ext (funext fun c => (hParamLeft c).trans ?_) (funext fun k => (hParamRight k).trans ?_)⟩
    · show _ = _ * ∏ i, MixedShimura2.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (MixedShimura2.periodMatrix3.shiftedVertexProduct j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (PureShimuraBounds2.U.shiftedVertexProduct e fun i a => z₀.2 (e (i, a))) k.2)
      rw [flatten_blocks_of_vector, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have hThetaCoordEq : ∀ z k, f.toFamily2.θ z k = stateAt (MixedShimura2.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have hThetaInvariantEq : coordForm (stateAt (MixedShimura2.co M') ((S.C B'.D).θ M')) = coordForm f.toFamily2.θ :=
    (MixedShimura2.periodMatrix3.homogeneous_forms_eq_of_reindex (ε.prodCongr (.refl _)) hThetaCoordEq _).symm
  have n₁ : Fintype.card (Fin j → MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := intStep γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.pairSub hDimLeIterate).mul (Le.pairSub (hCardFinLe hRankM))).pow (Le.pairSub (hCardFinLe hJLeIterate)))
  obtain ⟨𝒯, normExponent⟩ := h.mod
  obtain ⟨hProductLeft, hProductRight⟩ := BoxCombinatorics.exists_importedModel_piPower normExponent j
  obtain ⟨x1, hPreimageExists⟩ := projectiveNumerator g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (slotDegree g r j B B' e p M _ _ _ _ _ d h h').1 _ (stepFiber_closed_of_rank_presentation i)
  replace hPreimageExists := fun W => hPreimageExists _ W (stepFiber_closed_of_rank_presentation i)
  obtain ⟨U, u1, hUSpec⟩ := exists_cut_out (X := BoxCombinatorics.piPower j (B.X r)) (θ := BoxCombinatorics.scale2 (stateAt (MixedShimura2.co M) ((S.C B.D).θ M))) p1 i
    ((intStep γ b 0 (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub lR))).trans (up (n := 10) (by omega)))
  rw [hThetaInvariantEq] at cl hPreimageExists
  have hProportionalRefl : ∀ {κ} (v : κ → ℂ), NonzeroScalarProportional v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, hKSpec, c', g2, hCompLeft, hCompRight⟩, hFamilySpec⟩ := integral_presentation_of_closed adjugateTracePairing (exists_model_with_given_periods γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) defectIdeal gp algebraic_height_properties kerFixedField u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (hMapMemProduct z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, hUSpec ▸ n, t, t0, _root_.funext fun k => (hThetaCoordEq w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (hThetaCoordEq _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (hMapMemProduct z n.1) _ (hMapMemProduct z n.1)).1 (hProportionalRefl _); ⟨γ, a, δ, c, _, ⟨z, hUSpec.ge n, w.symm⟩, o⟩, rfl⟩
  have hAckLeIterate : A 20 (F^[10] Q) ≤ F^[13] Q := haStep γ 3 le_rfl
  obtain ⟨ω, hOmegaBound, hOmegaSpec, hOmegaAux, hScaleLe⟩ := zp _ M' hLevel _ f _ (level_bound_mono t₂ ((up (n := 10) (by omega)).trans (PureShimuraBounds2.AlgebraicHeight.le_ack_iterate2 20 _))) 1
    (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero ((exists_model_with_given_periods γ b 10).trans (PureShimuraBounds2.AlgebraicHeight.le_ack_iterate2 20 _))) 𝒢' g1 c _ _ ⟨K, hKSpec, c', g2, hCompLeft, hCompRight⟩
  have hAckLevelBound : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.pairSub (haStep γ 4 le_rfl)
  replace hOmegaBound : ω ≤ F^[15] Q := le_trans (by exact_mod_cast hOmegaBound) (intStep γ b 14 (((hAckLevelBound.add hAckLevelBound).add (Le.discriminant_estimates_le_bound (a := 2))).pow (Le.pairSub (apply_le_iterate_succ5 γ hAckLeIterate))))
  rw [hFamilySpec] at hPreimageExists
  have hSubsetImage : {W | _} ⊆ down2 e M '' {W | _} := fun W o => (hPreimageExists W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(hOmegaSpec.image _).subset hSubsetImage, (((ncard_le_ncard hSubsetImage (hOmegaSpec.image _)).trans (ncard_image_le hOmegaSpec)).trans hOmegaAux).trans (hOmegaBound.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := hPreimageExists W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.toFamily2.κ) := Le.pairSub (n₂.trans (up (by omega)))
  obtain ⟨Z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := ZilberPink3.A.hShiftPartition fx f.model o'.1 ((intStep γ b 5 ((Le.pairSub n₂).add Le.discriminant_estimates_le_bound)).trans (up (n := 15) (by omega))) (ZilberPink3.A.CoordinateRelationDegreeBound.mono (hScaleLe W' o').1 hOmegaBound)
  obtain ⟨ω', dg⟩ := exists_coordinate_relation_bound fx hProductRight o.1
  refine ZilberPink3.A.CoordinateRelationDegreeBound.mono (bound_of_cutOut_cover (V := {z ∈ BoxCombinatorics.piPower j (B.X r) | shiftedVertexProduct e z ∈ W'}) (W := down2 e M W') adjugateTracePairing (exists_model_with_given_periods γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) defectIdeal
    (PureShimuraBounds2.K.P.predicate_bound_mono (scaledThetaPairs_swap (exists_model_with_given_periods γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (haStep γ 6 le_rfl))
    ⟨Z, fun P m => coordDual_mono2 (hOneLeZ2 P m) (intStep γ b 15 ((Le.pairSub le_rfl).pow ((Le.pow Le.discriminant_estimates_le_bound ((N.add Le.discriminant_estimates_le_bound).mul (N.add Le.discriminant_estimates_le_bound))).mul
      ((N.add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 dvd_of_hat_eq_zero _).trans (and_iff_right (hMapMemProduct z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (hProportionalRefl _)⟩, m.2⟩) (fun q m => ?_) dg) (haStep γ 13 (haStep γ 1 le_rfl))
  obtain ⟨z, m1, hWitnessCondition⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, hWitnessCondition⟩, PureShimuraBounds2.U.PeriodDomainPowers.proportional_prod fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem tower_bound_of_inputs (y : LieAndAnalyticInputs) (t : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (hLocalInput12 : KeyVanishingStatement) : boundedOptimalBounds (integerLogHeight (hxPolar F)) S := fun g r M R B lv hSize s δ V hVSpec => by
  have γ := x.inducedMap.toMonotoneWithAckermannLowerBound
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => iterate_mono_count γ h R
  have v := (GrowthBounds.le_E 95 M).trans hSize.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := exists_local_datum a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b hSize.2 v (iterate_bound_step (m := 0) γ b le_rfl) (bounded_mono239 s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, normExponent⟩ := h.mod
  obtain ⟨ω, d⟩ := exists_coordinate_relation_bound fx normExponent (top a t l1 h)
  replace d := ZilberPink3.A.CoordinateRelationDegreeBound.mono (bound_of_cutOut_cover adjugateTracePairing (exists_model_with_given_periods γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) defectIdeal (PureShimuraBounds2.K.P.predicate_bound_mono (self adjugateTracePairing (exists_model_with_given_periods γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (haStep γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (haStep γ 3 (haStep γ 1 le_rfl))
  have hSqAddLeIterate2 := (intStep γ b 0 (((Le.pairSub hSize.2).pow (Le.discriminant_estimates_le_bound (a := 2))).add (Le.pairSub s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have hNLeIterate := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have hIterateSpec := exists_model_with_given_periods γ b (3 + (1 + 3))
  have hRLeIterate := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have hIterateLeShift : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have hAckShiftBound : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (ackIterate_mono (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine optimal_count_bound_mono (derive_level_vanishing_bound fx _ _ _ _ 𝒯 _ β _ normExponent (top a t l1 h) hIterateSpec hNLeIterate d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) hAckShiftBound (hLocalInput12 _ _ _ _ 𝒯 _ _ β _ normExponent (special_closure_bot a t l1 h) (auxiliary_special_closure_bot a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) hIterateSpec hNLeIterate c1 fun R' j l => ?_) δ V hVSpec) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 adjugateTracePairing defectIdeal algebraic_height_properties kerFixedField scale2 sl bL lm projectiveNumerator slotDegree x fa zp (Q := R' + R) lv (hSize.2.trans le_add_self) (v.trans le_add_self)
      (bounded_mono239 s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.left_independent_input_proof, fun Y Z p hY hZ T hT hTBound => (k.up Y Z p hY hZ T hT hTBound).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 hSqAddLeIterate2) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have boxFinset := hIterateSpec.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.pairSub (h.trans (iterate_mono_count (m := 0) γ (Nat.zero_le m) x))
    exact haStep γ 1 (intStep γ boxFinset (30 + 3) (((Le.pairSub ((γ.mono.iterate 30 (intStep γ boxFinset 2 ((Le.pairSub (haStep γ 1 (intStep γ boxFinset 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (hRLeIterate.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((PureShimuraBounds2.AlgebraicHeight.le_ack_iterate2 1 x).trans (hAckShiftBound x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have boxFinset : ScaleAtLeast65536 (δ + R) := b.trans le_add_self
  have hOneLeZ2 := intStep γ boxFinset 7 ((Le.pairSub (le_self_add.trans (iterate_mono_count (m := 0) γ (Nat.zero_le 7) _))).add (Le.pairSub hIterateLeShift))
  have dvd_of_hat_eq_zero := (intStep γ boxFinset 7 ((Le.pairSub hIterateLeShift).add (Le.pairSub hIterateLeShift))).trans (iterate_mono_count (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ hOneLeZ2).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((iterate_mono_count γ
    (n := 99 * F^[99] (δ + R)) (by unfold ScaleAtLeast65536 at hIterateSpec; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 adjugateTracePairing defectIdeal algebraic_height_properties kerFixedField scale2 sl bL lm projectiveNumerator slotDegree x fa zp
theorem sum_single_mul_eq (ch : N.BoundedFrobeniusPrime) (cn : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (S : Scheme2) : IntegralBasisChangeBound := fun _ m0 hBound2_2 D _ _ _ h p q =>
  ((PureShimuraBounds2.U.PeriodDomainPowers.combine_domain_arithmetic_inputs ch cn lv hBound2_2 base hPrimeCase dq m0 (S.C D) h).2.2.2 p q).1
end ShimuraComponentBounds.EntrywiseAnalyticAt
