/- Reading edition
Proves a discreteness constant for level-three congruence elements, bounds auxiliary
polynomial degrees and logarithmic sizes, and combines these to obtain the counting bound
for each scheme.
-/

import P.PureShimura.E.EvaluationCompatibilityAndAssemblySteps
import P.PureShimura.S.SpanBoundMonotonicityAndRationalActions
import P.PureShimura.M.ModularSectionsAndOrbitDescent
import P.PureShimura.L.LieIntertwinerTransport

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Auxiliary56.DiscretenessAndSeparatedSets
open Matrix PureShimura2.Z.logT PureShimura2.AlgebraicIdempotentExists PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers PureShimura2.scaleFactor5.K BoundMonotonicityAndRationalAction
open Transfer4 (logT IsAdaptedPoint queryKey)
open W (reindexRat HasBoundedRepresentative)
open GeometricPointStabilizers (IsSeparatedSet IsAdmissibleIsogenyFamily KernelTestBounds)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply arithmeticAction_one_apply)
open scaleFactor5 (certificateBoxes)
variable {D : Datum2}

theorem exists_discreteness_constant (D : Datum2) : ∃ Z : ℕ, ∀ γ ∈ D.level2 3, Z * SubdataAndModularForms.hPolar D D.y₀ (act2 γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_of_automorph (D := D) L.cayley_param_bijection
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : SquareMatrix D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := SubdataAndModularForms.hPolar D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.hodgeMetric_posDef2 D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, hInvCLeZ⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul hInvCLeZ (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖act2 γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (eq_of_action_eq g (one_mem _) hyPos ((sub_eq_zero.1 z).trans (arithmeticAction_one_apply _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g) _ hyPos i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (act2 γ D.y₀) D.y₀
    gcongr; linarith
  generalize act2 γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, SubdataAndModularForms.hPolar, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem eval2 (cn : ProjectiveThetaImageInvariance) (D : Datum2) : ∃ Z : ℕ, ∀ Γ N, GeometricPointStabilizers.GradingRep D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.level2 3) ≤ Ξ.card ∧ IsSeparatedSet D Γ Z Ξ := by
  classical
  refine (exists_discreteness_constant D).imp fun Z h Γ N l => ?_
  have hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, hPowLe45⟩ := exists_finite_coset_representatives3 l.1 l.2.2.1 (le_refl (D.level2 3))
  refine ⟨Finset.univ.image fun q => act2 (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => hPowLe45 q q' (by
      rw [eq_of_action_eq (r1 q) (r1 q') hyPos e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨action_mem_domain2 (r1 q) hyPos, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((SubdataAndModularForms.A.isIntertwiner_of_aut (realAut_of_intAut cn (r1 q))).hPolar (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((arithmeticAction_mul_apply _ _ _).symm.trans (by rw [mul_inv_cancel_left, arithmeticAction_mul_apply]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := hPowLe45 q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem supportFiltration (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cls : SchemeClassFromZeroBound) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.IsAutomorphicForm 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.IsAutomorphicForm 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ approxClosure D p E 3, ∀ y ∈ D.X, G (reindexRat a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := height_bound_of_offdiag D
  have hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, hTProperty⟩, hTMinimal⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.level2 3, a = queryKey γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (hTMinimal ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := hTProperty g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [castMatrix_mul4, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have hFactorMem := fun a : t => isGood_realMatrix_of_rational (equivariant_of_mem_approxClosure (t2 a.2))
  have hProdMem : ∀ s : Finset t, ∏ a ∈ s, certificateBoxes D (realMatrix a.1) j G ∈ relMatrix D := fun s =>
    prod_mem fun a _ => slash_mem_growthFunctions cn L.cayley_param_bijection L.lie_domain_chart_structure ch (hFactorMem a) g.1
  refine ⟨t.card, t1, ∏ a : t, certificateBoxes D (realMatrix a.1) j G, ⟨hProdMem _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => hTProperty _ (conj_mem_approxClosure (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show castMap2 (1 : IntGL D.n) = 1 from map_one (height_mul2 _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => slash_equivariance cn (hFactorMem a) (hFactorMem ⟨_, q a⟩) w (by
        rw [← realMatrix_evalPolynomial_eq_cast, ← realMatrix_evalPolynomial_eq_cast, ← L.ratMatrixToReal_mul, ← L.ratMatrixToReal_mul]; exact congrArg realMatrix (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← evalPolynomial_mul_inv γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      castMatrix_mul4, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (queryKey (δ b)⁻¹.1), castMatrix_inv_mul_self, one_mul]
  · have ir := (overflow_le_bucket_capacity D ⊤ D.y₀ ⟨hyPos, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, hyPos, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.basis_change_bijective_surjective (equivariant_of_mem_approxClosure (t2 a.2))).2 m'
      exact (ir _ _ (slash_mem_growthFunctions cn L.cayley_param_bijection L.lie_domain_chart_structure ch (hFactorMem a) g.1).1 (hProdMem s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((certificateBoxes_eq_zero_iff cn (hFactorMem a) m).1 (u y ⟨m, L.mem_realSpan_top⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.mem_realSpan_top⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := hTProperty a' u'
  have := g.2 δ⁻¹ (inv_mem d) (act2 δ (reindexRat a y)) (action_mem_domain2 d ((t2 u).1.2 y m))
  rw [reindexRat_mul, reindexRat_eq_arithmeticAction2] at z
  rw [LinearGroup.arithmetic_action_inv_apply2, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((certificateBoxes_eq_zero_iff (f := G) (k := j) cn (hFactorMem ⟨a, u⟩) m).2 this)
theorem padded_tensor_map_iff {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have hNCastLeSum : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have hOneLeExpProduct := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def degreeBudget4 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem bound_lt_floor_degreeBudget_succ {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (MatrixInvDetDerivative : 2 ≤ U) (hJPos5 : 0 < J) (hK6 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (ten_pow_eight_le_T : 0 ≤ T)
    (hrZeroCond : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊degreeBudget4 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * degreeBudget4 c U := by rw [degreeBudget4]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hJPos5

set_option maxHeartbeats 1000000 in
theorem counting_bound_holds (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (S : Scheme2) : stabilizerVariantImplication S := by
  intro hLiftable aux hAuxConstruction hAuxEstimate pl lp cls hClassCondition _ D₀ D ι _ cr
  classical
  by_cases al : HasBoundedAnnihilatingPolynomial (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ projectiveNumerator => (al ⟨x, (projectiveNumerator x (.inl rfl)).1.1, X,
      uniformBasisDegreeBound_of_integralSize (projectiveNumerator x (.inl rfl)).1.1 (projectiveNumerator x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, hLiftable⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (hLiftable D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (eval2 cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨hCoreCondition, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.right_base_of_compatible_forms ((4 * .X ^ 2 + .X + (2 * (degreeBudget4 c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', hPolyBound⟩ := A.right_base_of_compatible_forms ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [degreeBudget4, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he hPolyBound
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 hLevelData _ pt _ hX cp st _ hAuxBound hLambdaBound => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', IsAdmissibleIsogenyFamily Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨hDBound, hDescent, lv, hTwoLeX, hSizeBound, hABound, ι', Y₀, hAuxLevel, hAuxYBound, hA⟩ := id s0
  obtain ⟨⟨projectiveNumerator, hx⟩, hYMem, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have hLogTCube : logT p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have hEPos8 := pos_of_forwardStep st
  have hFinrankAddELeX : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have hELeX : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hFinrankAddELeX
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 hLogTCube.2.2
  obtain ⟨Q, _, r, r1, r2, hPowLe45⟩ := exists_finite_coset_representatives3 hLogTCube.1 (le_refl (D₀.level2 (M ^ 3))) (le_refl (D₀.level2 3))
  have hCardQLe : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨hLogTCube.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => hPowLe45 q q'
      ((mul_inv_mem_iff_congr (r1 q) (r1 q')).2 (LinearGroup.congr_iff_reduce_eq2.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have hOneLeX : 1 ≤ X := one_le_two.trans hTwoLeX
  have hPowLeXPowKappa : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (add_one_le_pow_of_two_le hTwoLeX (b + 3)) (zero_le_one.trans hOneLeX)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ hOneLeX) l')
  replace hLambdaBound := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeX (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt hLambdaBound
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at hLambdaBound
  generalize X ^ κ = U at hLambdaBound hPowLeXPowKappa UW
  push_cast at hPowLeXPowKappa
  have hBMulXNonneg : 0 ≤ b * X := by positivity
  have hXLeU : X ≤ U := (pow_one X).symm.trans_le (hPowLeXPowKappa X 1 (by linarith) (by linarith) (by omega))
  have parameterVariableGenerators : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (hPowLeXPowKappa 2 Z zero_le_two (by linarith) (by omega))
  have MatrixInvDetDerivative := hTwoLeX.trans hXLeU
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, hEmbeddingCondition, ch, w₁, w₂, lw, pb⟩ := hLiftable D ι' Y₀ hDBound hDescent hAuxLevel
  have hCastLeU : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (hPowLeXPowKappa (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have hRhoHeightBound := hCastLeU ρ (le_add_self.trans em.pos.2.2.2.2)
  have hSecondHeightBound := hCastLeU w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', encodedChartWitness ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, hPairCondition, -, f, hFCondition, hFBound2, hFRelation⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, hPairCondition, by linarith, f, hFCondition, hFBound2, fun i => spanProductsNonzero_mono2 (hFRelation i) (hPowLeXPowKappa _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, hCardPZeroLe⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, reindexRat α (act2 (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => reindexRat α (act2 (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ hCardQLe)⟩
  obtain ⟨P₁, hP', hCardPOneLe⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, reindexRat α (reindexRat g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => reindexRat α (reindexRat g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right hEPos8 (by omega))))⟩
  have hUnionSubsetX : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (action_mem_domain2 (r1 q) projectiveNumerator.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ hYMem.1)
  have hUnionCardBound := padded_tensor_map_iff hTwoLeX hABound hSizeBound hELeX ((Finset.card_union_le _ _).trans (add_le_add hCardPZeroLe hCardPOneLe))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ hUnionSubsetX
  have hLogCardNonneg : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := gaussianRayAgreement_mono cs (hPowLeXPowKappa _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := gaussianRayAgreement_bounds cs
  have hp : ∀ b ∈ P₀, HasBoundedRepresentative (4 * U ^ 2) (s b) := fun b m => by
    have hMem65 := hUnionSubsetX (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := theta_proportional_under_congruence (first_index_card_le_two_pow_T (S.C D₀)) (r1 q) projectiveNumerator.1
    obtain ⟨n0, u, u0, a⟩ := uniformBasisDegreeBound_of_integralSize projectiveNumerator.1 hx
    exact uniformBasisDegreeBound_mono2 (hs _ hMem65 _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (action_mem_domain2 (r1 q) projectiveNumerator.1) X (by linarith) (ne_zero_of_coordinateRankEmbedding em hMem65)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul hSecondHeightBound hXLeU (by linarith) (by linarith)])
  obtain ⟨levelWitness, l', fr⟩ := fb Γ N hLevelData
  have hBasePointMem := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have hLogNLeX : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 hLevelData.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans hSizeBound
  obtain ⟨K, K0, F, hFProperty, hFBound, hFRestriction, hLocalConstruction, hExistsG⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h hDescent ⟨⟨ρ, _, z, (hCastLeU _ le_rfl).trans UY, em, hEmbeddingCondition,
    gaussianRayAgreement_mono cs UY⟩, wr, hLevelData, by linarith, by linarith, hUnionSubsetX, _, Finset.mem_union_left _ hBasePointMem, hp _ hBasePointMem⟩
    (P₀.filter (· ∈ KernelTestBounds S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) levelWitness d Z _
    (2 * (⌊degreeBudget4 c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (hAuxBound.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ degreeBudget4 c₂ U by rw [degreeBudget4]; positivity)
        push_cast
        gcongr
        exact this) (he U MatrixInvDetDerivative)) d.cast_nonneg) hLambdaBound)
  have hReindexEquivariant : ∀ α ∈ A', ∀ δ ∈ D₀.level2 (M ^ 3), ∃ γ ∈ Γ, ∀ u, reindexRat α (act2 δ u) = act2 γ (reindexRat α u) :=
    fun α i δ q => ((hAuxConstruction D₀ D _ X Γ M A' hCoreCondition s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← reindexRat_eq_arithmeticAction2, ← reindexRat_mul, o.2, reindexRat_mul, reindexRat_eq_arithmeticAction2]⟩
  have hExistsOrbitPoint : ∀ α ∈ A, ∃ g ∈ s₁, IsAdaptedPoint D F (reindexRat α (reindexRat g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, hWeightCondition, hGFixed, hGRelation, hGBound, hGLocal⟩ := hLocalConstruction K (s₁.image fun g => reindexRat α (reindexRat g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G hGFixed.1.1 ((hClassCondition _ _ _ _ _ _ _ _ _ _ z one_pos hGRelation).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊degreeBudget4 c₂ U⌋₊ + 1)) (fun _ => ψ) hLogTCube projectiveNumerator hYMem hy hFinrankAddELeX (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := hReindexEquivariant α (sub i) _ a
        have hMem65 := action_mem_domain2 c projectiveNumerator.1
        refine ⟨0, (h3 _ hMem65).2 _ (hGLocal _ ((pb α (sub i)).1.2 _ hMem65) _ ?_)⟩
        change IsAdaptedPoint D F (reindexRat α _) _
        rw [← inv_mul_cancel_right γ (r q), arithmeticAction_mul_apply, e1]
        exact ((hAuxEstimate D).2.2 Γ lv.2.2.2 _ F hFProperty γ' c' _ ((pb α (sub i)).1.2 _ (action_mem_domain2 (r1 q) projectiveNumerator.1)) _).2 ((congrArg _ (by ring)).mp
          (hFBound _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            LinearGroup.sameValueAt_trans (LinearGroup.sameValueAt_mul2 LinearGroup.congr_refl2 (LinearGroup.sameValueAt_symm ((mul_inv_mem_iff_congr c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := bound_lt_floor_degreeBudget_succ (c := c₂) MatrixInvDetDerivative (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (hOneLeX.trans hXLeU) hWeightCondition (hCastLeU w₁ (le_self_add.trans lw)) hSecondHeightBound
          (hPowLeXPowKappa (X + 2) c₃ (by positivity) (by linarith) (by omega)) hRhoHeightBound
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ hYMem.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := hReindexEquivariant α (sub i) δ c1
    have := hGFixed.2 γ⁻¹ (inv_mem c2) _ (action_mem_domain2 (lv.2.2.2 c2) (hUnionSubsetX (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [LinearGroup.arithmetic_action_inv_apply2, ← e1, ← reindexRat_eq_arithmeticAction2 δ, ← reindexRat_mul (queryKey δ.1), show G (reindexRat α (reindexRat (queryKey δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact hGBound _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, hJCondition, g1, g2, hGConclusion⟩ := hExistsG (by_contra fun o => (hFRestriction levelWitness (fun b m => ⟨1, one_mem _, b, m, (arithmeticAction_one_apply b).symm⟩) l' fr).elim
    fun b a => a.2 (Auxiliary56.A.congr_of_eqOn2 (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, hFConclusion⟩ := supportFiltration cn height_bound_of_offdiag overflow_le_bucket_capacity cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have hNCastNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((hPolyBound _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (hJCondition.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := hExistsOrbitPoint α i
  obtain ⟨g', a', e1⟩ := (hAuxConstruction D₀ D _ X Γ M A' hCoreCondition s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine hFConclusion g' ⟨a'.1, a'.2.1, eqv_one_iff.2 ((eqv_one_iff.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ hYMem.1) ?_
  rw [← reindexRat_mul, ← e1, reindexRat_mul]
  exact hGConclusion _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end PureShimura2.Auxiliary56.DiscretenessAndSeparatedSets
