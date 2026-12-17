/- Reading edition
Develops congruence invariance of norms and automorphic forms, polynomial bounds on fixed
sets, and separating forms, then derives nonvanishing neighbourhoods, approximating
translates and a point vanishing criterion from these inputs.
-/

import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.W.WeightedNormAlgebraAndExpBounds
import P.PureShimura.H.HolomorphicMatrixEntriesAndChartVolume
import P.PureShimura.L.LatticeActionImages
import P.Siegel.P.PolynomialGrowthAndVandermondeBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.V
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration
open W (realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions approxClosure LipschitzNormBound)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l : SquareMatrix D.n ℚ} {x y z : Vec2 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : Vec2 D.n ℝ → ℂ}

theorem mem_coefficientSpace_iff2 : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y := by
  simp only [coefficientSpace, SubdataAndModularForms.AsympMonotone, mem_fixedSet_one_iff, mul_one, one_mul, forall_const]; rfl
theorem isAut_unipotent_real (h : γ ∈ D.level2 3) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D 3).1 γ).1 h).1
theorem equivariant_of_mem_congruence2 (h : γ ∈ D.level2 3) : D.EquivariantBasisChanges D (queryKey γ) := (canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real h)
theorem intMatrix_action_eq (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (queryKey γ) y = act2 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem toRat_mul (γ δ : IntGL D.n) : queryKey (γ * δ) = queryKey γ * queryKey δ := cast_integral_matrix_mul γ δ
theorem intMatrix_mul_inv (γ : IntGL D.n) : queryKey γ * queryKey γ⁻¹ = 1 ∧ queryKey γ⁻¹ * queryKey γ = 1 := cast_integral_matrix_inv_products γ
theorem rationalAction_mul2 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : Vec2 c ℝ) : reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec y _ _).symm
theorem normFromZero_congruence_eq (cn : ProjectiveThetaImageInvariance) (h : γ ∈ D.level2 3) (m : y ∈ D.X) (e : g (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y) :
    norm2 D k g (act2 γ y) = norm2 D k f y := by
  rw [norm2, norm2, e, ← (finite_coord_valuations_below_one cn (isAut_unipotent_real h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem isAnalyticallyIrreducible_X (overflow_le_bucket_capacity : F.SpecialLieStructure) (D : Datum2) : D.IsAnalyticallyIrreducible D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_realSpan_top : D.subspaceSlice ⊤ D.y₀ = D.X) ▸
  (overflow_le_bucket_capacity D ⊤ _ ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩).2.2.2.2.2.2.2.1
theorem hZero5 (a : D.EquivariantBasisChanges D l) : hasFamilySizeWithAdvice D (realSquareMatrix l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (cast_isAutomorphism a).e), (cast_isAutomorphism a).h⟩, a.2.2.2⟩
theorem realSquareMatrix_involution (e : l * l = 1) : realSquareMatrix l * realSquareMatrix l = 1 := (ratMatrixToReal_mul l l).symm.trans ((congrArg realSquareMatrix e).trans realSquareMatrix_one)
theorem domainPairMatrix_congruence (h : γ ∈ D.level2 3) (y v : Vec2 D.n ℝ) : hPolar D (act2 γ y) (act2 γ v) = hPolar D y v := by
  rw [← intMatrix_action_eq, ← intMatrix_action_eq]; exact (cast_isAutomorphism (equivariant_of_mem_congruence2 h)).hPolar (m := D.mem) (m' := D.mem) y v
theorem distance_congruence_invariant (h : γ ∈ D.level2 3) (y x : Vec2 D.n ℝ) : domainSeparation D (act2 γ y) (act2 γ x) = domainSeparation D y x := by
  rw [domainSeparation, domainSeparation, ← domainPairMatrix_congruence h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem theta_transform_exists_scalar (h : γ ∈ D.level2 3) (m : IsReduced2 D B y) : IsReduced2 D B (act2 γ y) := by
  simpa only [one_pow, mul_one, intMatrix_action_eq] using
    spreadGain_transport (equivariant_of_mem_congruence2 h) ((congrArg (hasBoundedDenominator 1) (inv_eq_right_inv (intMatrix_mul_inv γ).1)).mpr (denomBound_intCast γ⁻¹.1)) m
theorem congruence_maps_fixedSet {l' : SquareMatrix D.n ℚ} (h : γ ∈ D.level2 3) (e : queryKey γ * l = l' * queryKey γ) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) : act2 γ y ∈ IsTrivialOn D (realSquareMatrix l') :=
  ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real h) m.1, by
    change reindexRat _ _ = _
    rw [← intMatrix_action_eq, ← rationalAction_mul2, ← e, rationalAction_mul2, show reindexRat l y = y from m.2]⟩
theorem inv_conj_comm {l' : SquareMatrix D.n ℚ} (e : l' * queryKey γ = queryKey γ * l) : queryKey γ⁻¹ * l' = l * queryKey γ⁻¹ := by
  rw [← mul_one l', ← (intMatrix_mul_inv γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (intMatrix_mul_inv γ).2, one_mul]
theorem grading_rep (D : Datum2) : GradingRep D (D.level2 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem approxClosure_refl {r : ℝ} (m : y ∈ D.X) : approxClosure D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem mono26 (h : approxClosure D (1 / B) x y) (ten_pow_eight_le_T : 0 < T) (le : T ≤ B) : approxClosure D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem one_add_sqrt_le_two (h : approxClosure D (1 / B) x y) : 1 + √(domainSeparation D y x) ≤ 2 := by
  have : √(domainSeparation D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem coefficientSpace_smul_general (h : coefficientSpace D Γ l k f) (c : ℂ) : coefficientSpace D Γ l k (c • f) := ⟨asympMonotone_smul h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem coefficientSpace_mul (L : Γ ≤ D.level2 3) (hu : coefficientSpace D (D.level2 3) 1 k₀ u) (h : coefficientSpace D Γ l k f) : coefficientSpace D Γ l (k₀ + k) (u * f) :=
  ⟨asympMonotone_mul (asympMonotone_of_one hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, modular_transform_eq hu (L m) p.1]; ring⟩
theorem normFromZero_inv_smul {C : ℝ} (C0 : 0 < C) (y : Vec2 D.n ℝ) : norm2 D k (((C⁻¹ : ℝ) : ℂ) • f) y = norm2 D k f y / C := by
  rw [normFromZero_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem cellsFromWires : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (exp_neg_le_half_pow 1).trans (by norm_num)
theorem normalized_lub_bounds {C : ℝ} {S : Set (Vec2 D.n ℝ)} (h : IsLUB (norm2 D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, norm2 D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < norm2 D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [normFromZero_inv_smul C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : NumericalBounds) (m : z ∈ D.X) (M : SquareMatrix D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + hPolar D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, hPolar D z ((M * (killingMatrix2 D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (domainPairMatrix_nonneg m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (killingMatrix2 D.L ℝ)⁻¹) i) w).2
  have e : (M * (killingMatrix2 D.L ℝ)⁻¹) i ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (killingMatrix2 D.L ℝ)⁻¹) *ᵥ killingMatrix2 D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (killing_det_ne_zero (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => hPolar D z ((M * (killingMatrix2 D.L ℝ)⁻¹) i)) (fun i _ => domainPairMatrix_nonneg m _) (Finset.mem_univ i)).trans hA
  have a := domainPairMatrix_nonneg m ((M * (killingMatrix2 D.L ℝ)⁻¹) i)
  have b := domainPairMatrix_nonneg m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (hPolar D z w), mul_nonneg (a.trans q) b]
theorem exists_poly_bound_fixedSet (cn : ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (nm : NumericalBounds) (torsion_coset_definable_holds : nearbyBoundedFixedPoint) (left_independent_input_proof : SmallPointGapAndCounting) (s : isIrreducibleDatum D) (L : GradingRep D Γ Y) (i : D.EquivariantBasisChanges D l) (d : hasBoundedDenominator B l)
    (h : coefficientSpace D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D Z y → norm2 D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := torsion_coset_definable_holds D.n, left_independent_input_proof D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(killingMatrix2 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : SquareMatrix D.n ℚ × Vec2 D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * queryKey γ = queryKey γ * l → ∃ δ ∈ Γ, queryKey δ * l = l * queryKey δ ∧
      ∀ y, ‖act2 δ y‖ ≤ A + hPolar D p.2 (act2 γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * queryKey γ = queryKey γ * l
    · obtain ⟨m, γ₀, hGammaWitness, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem hGammaWitness) g, by
        rw [toRat_mul, mul_assoc, ← e, ← mul_assoc, inv_conj_comm e0, mul_assoc], fun y => by rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : encodedChartWitness fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, hYOneMem, y2, hYOneAux⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, hGammaAux⟩ := hS l y₁ i (denomBound_mono d (by omega)) hYOneMem.2 (spreadGain_mono y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p hGammaAux.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := congruence_maps_fixedSet (L.1 g') e m
  have n1 := (h3 D le_rfl _ hGammaAux.1 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (L.1 g)) hYOneMem.1)).2.2.2.1 (act2 γ y)
  obtain ⟨-, -, -, hPairBound, -, -, hPairAux, -⟩ := h3 D le_rfl _ hYOneMem.1 _ m.1
  have hSqrtPairBound : √(domainSeparation D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((tensor2 D y m.1).2.2.1 y₁ hYOneMem.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (hYOneAux Z t).trans (by nlinarith)⟩
  have hAPLeSum : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [domainPairMatrix_congruence (L.1 g)] at n1
  rw [← normFromZero_congruence_eq cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add hAPLeSum (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (one_add_sqrt_le_two hGammaAux) _) ((hPairBound y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hSqrtPairBound) _)
      hPairAux (domainPairMatrix_nonneg m.1 y) (by positivity))) (domainPairMatrix_nonneg hYOneMem.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem rowSchedule (cn : ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (nm : NumericalBounds) (torsion_coset_definable_holds : nearbyBoundedFixedPoint) (left_independent_input_proof : SmallPointGapAndCounting) (dec : boundedQuotientFamily) (s : isIrreducibleDatum D) (L : GradingRep D Γ Y) (i : D.EquivariantBasisChanges D l)
    (d : hasBoundedDenominator B l) (h : coefficientSpace D Γ l k f) (hK6 : 0 < k₀) (hu : coefficientSpace D (D.level2 3) 1 k₀ u) (b : ∀ y ∈ D.X, norm2 D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := exists_poly_bound_fixedSet cn tensor2 nm torsion_coset_definable_holds left_independent_input_proof s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(killingMatrix2 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : encodedChartWitness fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (grading_rep D) (isEquivariant_one D) (mul_one 1) denomBound_one hK6 hu (fun y m => b y m.1) y
    (mem_fixedSet_one_iff.2 m.1)
  have q : ∀ κ : ℕ, IsReduced2 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → norm2 D k₀ u y ≤ Real.exp (1 - κ) →
      norm2 D k₀ u y * norm2 D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (normFromZero_nonneg _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [normFromZero_mul]
  by_cases e : ∃ κ : ℕ, IsReduced2 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : norm2 D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (normFromZero_nonneg _ _ _ _)).trans (by positivity)

theorem representativeOrZero {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem sum_coeff_abs_eq (y : Vec2 D.n ℝ) : ‖f y * (√(blockMinGram D y ^ k) : ℝ)‖ = norm2 D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm2]
def SeparatingFormsExist2 : Prop := forAllPeriodPoints fun c D X => ∀ (Z k : ℕ) (s : Finset (Vec2 D.n ℝ)), (∀ y ∈ s, IsReduced2 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  coefficientSpace D (D.level2 3) 1 k u ∧ (∀ x ∈ D.X, norm2 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * norm2 D k u y
theorem combinedTensor (selectByKeyOrder : LocalApproximation) : SeparatingFormsExist2 := fun n => by
  obtain ⟨c, hc⟩ := selectByKeyOrder n
  obtain ⟨a, ha⟩ : encodedChartWitness fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, coefficientSpace D (D.level2 3) 1 k u ∧ (∀ x ∈ D.X, norm2 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ norm2 D k u y := fun y => by
    obtain ⟨u, u1, hLeMul3, hUBound14⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, mem_coefficientSpace_iff2.2 u1, hLeMul3, ?_⟩
    have p := hUBound14 y (approxClosure_refl (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.idx5 (EntrywiseAnalyticAt.tensor2 D y) y ^ k / (√(blockMinGram D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.idx5 (EntrywiseAnalyticAt.tensor2 D y) y‖ = blockMinGram D y from rfl, Real.div_sqrt] at q
    unfold norm2
    linarith
  choose u u1 hLeMul3 hUBound14 using this
  obtain ⟨b, hb⟩ := representativeOrZero (fun q p : S => u q p * (√(blockMinGram D p ^ k) : ℝ)) fun p => (hUBound14 p).trans_eq (sum_coeff_abs_eq _).symm
  have e : ∀ x, norm2 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(blockMinGram D x ^ k) : ℝ))‖ := fun x => by
    rw [← sum_coeff_abs_eq, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, coefficientSpace_smul_general (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (coefficientSpace D (D.level2 3) 1 k) (fun _ _ => coefficientSpace_add)
    coefficientSpace_zero (s := Finset.univ) fun q _ => coefficientSpace_smul_general (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [normFromZero_inv_smul C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, sum_coeff_abs_eq, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (hLeMul3 q x m) (normFromZero_nonneg _ _ _ _) (Nat.cast_nonneg _)
  · rw [normFromZero_inv_smul C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem ne_zero_of_norm_bound {c : ℝ} (h : 1 ≤ c * norm2 D k f y) : f y ≠ 0 := fun e => by
  rw [norm2, e, norm_zero, zero_mul, mul_zero] at h; linarith
def NonvanishingNeighborhoodExists : Prop := forAllPeriodPoints fun c D X => ∀ Γ Y k v, GradingRep D Γ Y → IsNonvanishingForm2 D Γ k v → ∃ y, IsReduced2 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  approxClosure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → approxClosure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem nonvanishingNeighborhood_holds (cn : ProjectiveThetaImageInvariance) (overflow_le_bucket_capacity : F.SpecialLieStructure) (tensor2 : ModelDimensionFormula) (nm : NumericalBounds) (torsion_coset_definable_holds : nearbyBoundedFixedPoint) (left_independent_input_proof : SmallPointGapAndCounting) (dec : boundedQuotientFamily) (twisted_norm_sub_bounds : LipschitzNormBound) (selectByKeyOrder : LocalApproximation) : NonvanishingNeighborhoodExists := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := torsion_coset_definable_holds n, combinedTensor selectByKeyOrder n, dec n, twisted_norm_sub_bounds n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (isEquivariant_one D) denomBound_one (mem_fixedSet_one_iff.2 base_point_mem_domain)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, hLeMul3, hUBound14⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have hK6 : 0 < k₀ := by rw [e]; positivity
  have ten_pow_eight_le_T : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := rowSchedule cn tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec s L (isEquivariant_one D) denomBound_one v1 hK6 u1 hLeMul3
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (mem_fixedSet_one_iff.2 m)).image (norm2 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (isAnalyticallyIrreducible_X overflow_le_bucket_capacity D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, mem_fixedSet_one_iff.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => ne_zero_of_norm_bound (hUBound14 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, hZSpec, hZAux⟩ := normalized_lub_bounds hC C0
  have g := coefficientSpace_smul_general (coefficientSpace_mul L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have exceptionRateNNReal := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (isEquivariant_one D) (mul_one 1) denomBound_one (by omega) g g1 z hZSpec
    n).trans cellsFromWires).not_gt hZAux
  refine ⟨z, spreadGain_mono exceptionRateNNReal ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (hZero5 (isEquivariant_one D)) (realSquareMatrix_involution (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (mem_fixedSet_one_iff.2 (And.left a)) y (mem_fixedSet_one_iff.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : norm2 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [norm2, o]
  linarith [(w x z a hZSpec.1).1, (w x' x b a.1).1]
theorem bounded_from_nonvanishing (htPos2 : NonvanishingNeighborhoodExists) (hkLe3 : fixedPointRationalApprox) : vanishingAtSmallPointsCriterion := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := htPos2 n, hkLe3 n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', cartanForm_map_one, complement_mul_add, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨isEquivariant_one D,
    denomBound_mono denomBound_one (Nat.one_le_pow _ _ (by omega)), (mem_fixedSet_one_iff.2 t.1).2⟩) t
  exact p x x' (approxClosure_refl t.1) complement_mul_add (z _ (mono27 cartanForm_map_one ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def ApproximatingTranslateExists : Prop := forAllGenerators fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → IsReduced2 D T y → ∃ α, neatCompatibleMonoid D ((X + T + 2) ^ c) α ∧ approxClosure D (1 / T) (reindexRat α y₀) y
theorem approximatingTranslateExists (gp : QuadraticFieldExtensionBound) (nm : NumericalBounds) (orbit_cover : pairReduction) : ApproximatingTranslateExists := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := orbit_cover D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y ten_pow_eight_le_T exceptionRateNNReal => ?_⟩
  have m := b.2.2.2.1 _ C.chartData2.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y exceptionRateNNReal.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ spreadGain_mono exceptionRateNNReal (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, denomBound_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem approximation_from_nonvanishing (htPos2 : NonvanishingNeighborhoodExists) (hProd5 : ApproximatingTranslateExists) : nonvanishingAtTranslate := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := htPos2 n, hProd5 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, exceptionRateNNReal, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exceptionRateNNReal
  exact ⟨α, ⟨a.1, a.2.1, denomBound_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (approxClosure_refl exceptionRateNNReal.1) q⟩
theorem growthBound_scale (htPos2 : NonvanishingNeighborhoodExists) (hProd5 : ApproximatingTranslateExists) (hkLe3 : fixedPointRationalApprox) (reduction_framework_holds : BoundedCenterConfiguration) : boundedPointVanishingCriterion := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, finalConstant, h5⟩ := htPos2 n, hProd5 D₀ y₀ t₀ C n, hkLe3 n, reduction_framework_holds D₀ y₀ t₀ C n, hEqOn n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ finalConstant)) ^ c₃ := by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, exceptionRateNNReal, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exceptionRateNNReal
  obtain ⟨-, hK6, -, k1_2⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, k1_2, -, k2⟩ := k1_2 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have hXAddTwoLeTotal : X + 2 ≤ X + Y + k + 2 := by omega
  have ten_pow_eight_le_T : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := denomBound_mono a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel2 a.1), mul_one]
  obtain ⟨boundWitness, -, hWitnessSpec⟩ := k2 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) finalConstant
  obtain ⟨x', cartanForm_map_one, complement_mul_add, hXAux⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ finalConstant) (fun _ => α * t 0 * α⁻¹)
    (reindexRat α (reindexRat ι y₀)) (by omega) (fun _ => ⟨boundWitness, denomBound_mono hWitnessSpec (by omega), by rw [← rationalAction_mul2 _ α, e, rationalAction_mul2, k1_2]⟩)
    (spreadGain_mono ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (spreadGain_mono hK6 (Nat.pow_le_pow_left hXAddTwoLeTotal _))) (by omega))
  exact p _ x' q (mono26 complement_mul_add ten_pow_eight_le_T (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, denomBound_mono a' (by omega)⟩, e⟩ (hXAux 0)
    (mono27 cartanForm_map_one ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : ProjectiveThetaImageInvariance) (overflow_le_bucket_capacity : F.SpecialLieStructure) (tensor2 : ModelDimensionFormula) (nm : NumericalBounds) (torsion_coset_definable_holds : nearbyBoundedFixedPoint) (left_independent_input_proof : SmallPointGapAndCounting) (dec : boundedQuotientFamily) (twisted_norm_sub_bounds : LipschitzNormBound) (selectByKeyOrder : LocalApproximation)
include cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder
theorem bounded_holds (hkLe3 : fixedPointRationalApprox) : vanishingAtSmallPointsCriterion := bounded_from_nonvanishing (nonvanishingNeighborhood_holds cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder) hkLe3
theorem approximation_holds (gp : QuadraticFieldExtensionBound) (orbit_cover : pairReduction) : nonvanishingAtTranslate := approximation_from_nonvanishing (nonvanishingNeighborhood_holds cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder) (approximatingTranslateExists gp nm orbit_cover)
theorem point_vanishing_criterion_holds (gp : QuadraticFieldExtensionBound) (orbit_cover : pairReduction) (hkLe3 : fixedPointRationalApprox) (reduction_framework_holds : BoundedCenterConfiguration) : boundedPointVanishingCriterion := growthBound_scale (nonvanishingNeighborhood_holds cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder) (approximatingTranslateExists gp nm orbit_cover) hkLe3 reduction_framework_holds
end
end PureShimura2.ModularFunctionBounds.V
