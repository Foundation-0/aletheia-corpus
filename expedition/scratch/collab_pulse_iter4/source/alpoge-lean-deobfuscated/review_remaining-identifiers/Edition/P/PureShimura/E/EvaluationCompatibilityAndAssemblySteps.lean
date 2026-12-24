/- Reading edition
Relates pointwise evaluation of elements of the generated algebra to evaluation
homomorphisms at the unit fiber, with polynomial growth, rank bounds and assembly lemmas
combining earlier inputs.
-/

import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.A.AlgebraicIndependenceOfDifferentialCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Auxiliary56.A
open MvPolynomial Classical
open W (domainComplexDimension)
open GeometricPointStabilizers (isAutomorphicOfWeight GradingRep IsSeparatedSet)

theorem right_base_of_compatible_forms (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : Scheme2} {D : Datum2} {Γ : Subgroup (IntGL D.n)} {M w k : ℕ} {y : Vec2 D.n ℝ} {f g h : Vec2 D.n ℝ → ℂ} {s : Vec2 D.n ℝ → heightFactor D → ℂ}
  {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {x : heightFactor D → ModularFunctionAlgebra D M w} {δ : heightFactor D → Derivation ℂ (ModularFunctionAlgebra D M w) (ModularFunctionAlgebra D M w)}
theorem le_dimension (D : Datum2) : domainComplexDimension D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem eq_of_comp_equiv_symm_eq {γ : IntGL D.n} (g : γ ∈ D.level2 M) (u : act2 γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : IntGL D.n) y, act2 (a * b) y = act2 a (act2 b y) := fun a b y => by
    rw [act2, act2, act2, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : Vec2 D.n ℝ, act2 1 y = y := fun y => by simp [act2]
  have k : ∀ y, act2 γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem subst_computed_eq_eval_one (m : y ∈ D.X) (r : ModularFunctionAlgebra D M w) : evalAtOne3 r y = evalAlgHom4 ⟨y, m⟩ 1 r := dif_pos m
theorem eval_comp_eq (d : leftKer s β h x δ) (y : D.X) : evalAlgHom4 y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem eval_aeval_eq2 (d : leftKer s β h x δ) (y : D.X) (P : MvPolynomial (heightFactor D) ℂ) : evalAlgHom4 y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (eval_comp_eq d y))
theorem congr_of_eqOn2 (e : Set.EqOn f g D.X) (o : Transfer4.IsAdaptedPoint D f y k) : Transfer4.IsAdaptedPoint D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : GradingRep D Γ M) (m : isAutomorphicOfWeight D Γ (w * k) f) : ∃ r ∈ Point3 M w Γ k, ∀ y : D.X, evalAlgHom4 y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem budget {Ξ Y 𝔇} (c : LocalAlgebraicChart S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.IsBoundedAlgebraic Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem abs2 (hSmallPoints : MultiplicityEstimate) (hHomogeneous12 : gradedModularAlgebraAxioms) (minimalBreakpoints : ExistsGoodChart S) (hDescentInput3 : vanishingOrderAxioms) (hTangentAux : vanishingIdealCompatibility S) (tan : GaloisEquivarianceOfCharpoly S) : uniformTraceDescentCondition S := fun n => by
  obtain ⟨⟨_, hTangentAux⟩, _, tan⟩ := And.intro (hTangentAux n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h down2 c subset2 sub d ⟨m, U, x₀, d', sd, hWitnessRelation, hWitnessConclusion⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, hBreakpoints⟩ := minimalBreakpoints D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨aevalTower_aeval_scaled, hTangentSpec⟩ := hTangentAux D Γ M w Ξ Y s 𝔇 β h x δ down2 c dl hBreakpoints
  obtain ⟨_, hSmallPoints⟩ := hSmallPoints (domainComplexDimension D)
  obtain ⟨-, hWidthBound, d1, -, nz⟩ := budget c
  obtain ⟨lv, -, y2, hStab2, -⟩ := c.level2
  have coordForm := fun k r => ((hHomogeneous12 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have hOneLeY8 : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : ModularFunctionAlgebra D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ domainComplexDimension D ∧ ∀ r ∈ Point3 M w Γ k,
      Λ r = 0 → ∀ y ∈ D.subspaceSlice (U i) (x₀ i), evalAtOne3 (aeval x 𝔇) y ≠ 0 → Transfer4.IsAdaptedPoint D (evalAtOne3 r) y j := fun i => by
    by_cases e : ∃ y ∈ D.subspaceSlice (U i) (x₀ i), evalAtOne3 (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, hFirstCond, hSum8⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ down2 c dl hBreakpoints _ _ (hWitnessRelation i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (ModularFunctionAlgebra D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.subspaceSlice (U i) (x₀ i), evalAtOne3 r y = 0 :=
      ⟨⨅ y : D.subspaceSlice (U i) (x₀ i), RingHom.ker (evalAlgHom4 ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (subst_computed_eq_eval_one b.1 r).trans (a ⟨y, b⟩), fun a y => (subst_computed_eq_eval_one y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := hSmallPoints _ _ x δ 𝔇 _ hBreakpoints 𝔭 J (fun k => d' i * (w * k + 1) ^ D.hFinMod (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (hSum8 k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((hWitnessRelation i).2.2 (w * k) (fun l => evalAtOne3 (f l)) fun l => (coordForm _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [subst_computed_eq_eval_one u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (hTangentSpec r ⟨y, u.1⟩ j).1 ((((exists_galois_basis _).choose_spec _ _ x δ 𝔇 _ hBreakpoints).2.2.2 _ _ _ aevalTower_aeval_scaled _ k j r a).2
      (subst_computed_eq_eval_one u.1 _ ▸ v) fun l e => (subst_computed_eq_eval_one u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have hK6 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hJNonneg5 : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul hWidthBound (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 hOneLeY8) hFirstCond)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 routing_lower_bound using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (le_dimension D).trans down2
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := hWitnessConclusion b hb
  refine ((hDescentInput3 D).2.2 Γ lv.2.2.2 _ _ (coordForm _ _ a).1 γ g y u.1 j).2 (routing_lower_bound i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← eval_aeval_eq2 dl ⟨_, hStab2 (sub hb)⟩, ← subst_computed_eq_eval_one, (coordForm _ _ (aeval_homogeneous_mem hBreakpoints hBreakpoints.hInvol.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem derive_analytic_dimension_bound : analyticDimensionBoundImplication S := fun _ isDomain_quotient_of_padicLift multiplicity_estimate_holds sum_single_mul_eq hConstExists3 hChartInput hHomogeneous12 minimalBreakpoints hDescentInput3 hTangentAux extended_group_law_consequences span abs chartsCombined n => by
  choose c₂ multiplicity_estimate_holds using multiplicity_estimate_holds
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, hTangentAux⟩, ⟨c₁, extended_group_law_consequences⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, chartsCombined⟩ := And.intro (hTangentAux n) (And.intro (extended_group_law_consequences n) (And.intro (span n)
    (And.intro (abs n) (chartsCombined n))))
  obtain ⟨c, hc⟩ := right_base_of_compatible_forms ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h down2 ch subset2 sub hSubAux d Z R m k₀ hp hIndexCondition lt => ?_⟩
  obtain ⟨x, δ, dl, hBreakpoints⟩ := minimalBreakpoints D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨aevalTower_aeval_scaled, hTangentSpec⟩ := hTangentAux D Γ M w Ξ Y s 𝔇 β h x δ down2 ch dl hBreakpoints
  obtain ⟨Δ, hDelta, cl⟩ := extended_group_law_consequences D Γ M w Ξ Y s 𝔇 β h x δ down2 ch dl hBreakpoints
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ down2 ch dl hBreakpoints
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h down2 ch subset2 sub d hIndexCondition
  obtain ⟨hBudget, hWidthBound, d1, hz, nz⟩ := budget ch
  obtain ⟨lv, hLevel, y2, hStab2, al⟩ := ch.level2
  obtain ⟨x', δ', hXSpec, hDeltaSpec⟩ := minimalBreakpoints D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.bounded_wronskian_power_expansion, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, hLevel, y2, hStab2, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (hXSpec i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 hBreakpoints
  have coordForm := fun k r => ((hHomogeneous12 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (le_dimension D).trans down2
  have hYNonneg : 0 ≤ Y := by linarith
  have hOneLeY8 : 1 ≤ Y := by linarith
  have hOneLeM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have hEvalNe : ∀ b : D.X, b.1 ∈ Ξ → evalAlgHom4 b 1 (aeval x 𝔇) ≠ 0 := fun b a => eval_aeval_eq2 dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have hYLeY1 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := multiplicity_estimate_holds (domainComplexDimension D) _ _ x δ 𝔇 e hBreakpoints Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 hYLeY1)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) hLevel (Real.log_nonneg hOneLeM) (by positivity))
      linarith)
  have hPowYLe : Y₁ ^ c₂ (domainComplexDimension D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (hOneLeY8.trans hYLeY1) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (domainComplexDimension D) := pow_nonneg (hYNonneg.trans hYLeY1) _
  generalize Y₁ ^ c₂ (domainComplexDimension D) = P at op P0 hPowYLe
  have hPolyLe : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, hMemT⟩ : ∃ 𝒯 : Finset (Finset (Vec2 D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ hSubAux ∧ ∃ subfamily : Finset _, R ≤ subfamily.card ∧ IsSeparatedSet D Γ Z subfamily ∧
      ∀ b ∈ subfamily, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = act2 γ a :=
    ⟨hSubAux.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', sum_single_mul_eq⟩ := (sum_single_mul_eq (domainComplexDimension D)).choose_spec _ _ x δ 𝔇 e hBreakpoints m' φ κ N P C K _ _ _ (subset2.subtype (· ∈ D.X)) Y 𝒯.card op aevalTower_aeval_scaled P0 hYNonneg
    fun b a => ⟨hEvalNe b (sub (Finset.mem_subtype.1 a)), eval_comp_eq dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', hConstExists3⟩ := (hConstExists3 (domainComplexDimension D)).choose_spec _ _ x δ 𝔇 e hBreakpoints Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have hFirstCond : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have hSum8 : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, hRho, hΛ⟩ := abs k (m * k)
  have hRhoLt : (m + 1 + 1) * ρ < R * j₀ ^ domainComplexDimension D := by
    have hTwoLe : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hSumBounds : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ hTwoLe
    generalize Y + Z + m = U at hTwoLe hSumBounds u4 lt
    have u0 : 0 < U := by linarith
    have hKLe : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [hSumBounds.2.1, hSumBounds.2.2]
    have hPowLe : (U * (2 * U ^ c₄)) ^ domainComplexDimension D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have hJNonneg5 : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ domainComplexDimension D * U ^ c₃) := mul_le_mul hSumBounds.2.1 (hRho.trans (by gcongr; exact hSumBounds.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ domainComplexDimension D * U ^ c₃) * j₀ ^ domainComplexDimension D := by ring
      _ ≤ d * U ^ c * j₀ ^ domainComplexDimension D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (Vec2 D.n ℝ) → Submodule ℂ (ModularFunctionAlgebra D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ vanishingIdeal4 b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (vanishingIdeal4 b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, hF⟩ := sum_single_mul_eq k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (hTangentSpec r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, subfamily, a1, a2, a3⟩ := (hMemT _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := chartsCombined D Γ M Z subfamily down2 lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k hBudget))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (Point3 M w Γ k).smul_mem (a i) (r1 i)
          refine congr_of_eqOn2 (fun y u => ?_) (((hDescentInput3 D).2.2 Γ lv.2.2.2 _ _ (coordForm _ _ m).1 γ g b v _).2 ((hTangentSpec _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [subst_computed_eq_eval_one u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (hRhoLt.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, evalAtOne3 F, (coordForm _ _ f1.1).1, fun b a => (hTangentSpec F ⟨b, hStab2 (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun subfamily a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have hActionMem : ∀ γ ∈ Γ, ∀ a, act2 γ a ∈ D.X → a ∈ D.X := fun γ g a u => eq_of_comp_equiv_symm_eq (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 hF ⟨hSubAux.filter fun a => ∃ γ ∈ Γ, act2 γ a ∈ subfamily, (hMemT _).2 ⟨Finset.filter_subset _ _,
      subfamily, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, hActionMem γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (hTangentSpec F b _).2 (((hDescentInput3 D).2.2 Γ lv.2.2.2 _ _ (coordForm _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, hGProp, hGAux, hGLast⟩ := hConstExists3 _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j aevalTower_aeval_scaled ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨hEvalNe b (a1 (Finset.mem_subtype.1 a)), mt (hTangentSpec F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have hK6 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hJNonneg5 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, evalAtOne3 G, by push_cast; nlinarith, (coordForm _ _ g1).1, ((isDomain_quotient_of_padicLift (domainComplexDimension D)).choose_spec _ _ x δ 𝔇 e hBreakpoints).1 _ _ G g2 (fun τ χ a =>
      (hGProp τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨evalAlgHom4 ⟨y, u⟩ 1, (subst_computed_eq_eval_one u G).symm, eval_comp_eq dl _⟩, fun b a => subst_computed_eq_eval_one (hStab2 (a1 a)) G ▸ hGAux _ (Finset.mem_subtype.2 a),
      fun y u i o => (hTangentSpec G ⟨y, u⟩ i).1 (hGLast _ i ((hTangentSpec F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have htLeK : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hPolyLe (add_nonneg hK6 hJNonneg5), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 hYNonneg) hK6,
      mul_nonneg hJNonneg5 P0, mul_nonneg hJNonneg5 (mul_nonneg hYNonneg hYNonneg), mul_nonneg hJNonneg5 hYNonneg]
  obtain ⟨j, a1, Ψ, a2, a3, hPsi⟩ := (hChartInput (domainComplexDimension D)).choose_spec _ _ x δ 𝔇 e hBreakpoints _ _ _
    ((Ξ.filter (Transfer4.IsAdaptedPoint D (evalAtOne3 F) · k)).subtype (· ∈ D.X)) _ k F f1.1 aevalTower_aeval_scaled cl.1 (by omega) (fun z => v (by rw [subst_computed_eq_eval_one u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (hEvalNe b) (hTangentSpec F b k).2
  obtain ⟨g1, g2⟩ := ((hHomogeneous12 D M w).2.2.2.2 _ le_rfl j _).1 (aeval_homogeneous_mem hDeltaSpec a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (algebraicIndependent2 hBreakpoints (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (subst_computed_eq_eval_one (hStab2 a) _).trans (hPsi _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right hYNonneg hOneLeM
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) hOneLeY8
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (hWidthBound.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (hDelta.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (hOneLeY8.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end PureShimura2.Auxiliary56.A
