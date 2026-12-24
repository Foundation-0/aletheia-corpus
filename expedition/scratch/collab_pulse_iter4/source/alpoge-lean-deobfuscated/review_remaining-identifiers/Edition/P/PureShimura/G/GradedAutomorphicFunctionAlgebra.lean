/- Reading edition
Establishes congruence-group conjugation and orbit finiteness for involutions, then
constructs the domain function algebra and its graded weight submodules with finite-rank
and basis-lifting properties.
-/

import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.W.WeightedNormAlgebraAndExpBounds
import P.PureShimura.G.GradedAlgebraMonicRelations
import P.PureShimura.B.BoundedIntegralityFromRootBounds
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l t : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {B k Y : ℕ} {f g : Vec2 D.n ℝ → ℂ}

theorem mem_coefficientSpace_iff2 : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y := by
  simp only [coefficientSpace, SubdataAndModularForms.AsympMonotone, mem_fixedSet_one_iff, mul_one, one_mul, forall_const]; rfl
theorem isAut_unipotent_real (h : γ ∈ D.level2 3) : IsAut2 D.L D.y₀ γ := (((canonical_heights_holds3 D 3).1 γ).1 h).1
theorem isAutomorphism_of_congruence (h : γ ∈ D.level2 3) : D.EquivariantBasisChanges D (queryKey γ) := (canonical_heights_holds3 D 3).2 γ (isAut_unipotent_real h)
theorem reindex_eq_action (γ : IntGL D.n) (y : Vec2 D.n ℝ) : reindexRat (queryKey γ) y = act2 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem intMatrixToRat_mul (γ δ : IntGL D.n) : queryKey (γ * δ) = queryKey γ * queryKey δ := cast_integral_matrix_mul γ δ
theorem mul_inv_cast2 (γ : IntGL D.n) : queryKey γ * queryKey γ⁻¹ = 1 ∧ queryKey γ⁻¹ * queryKey γ = 1 := cast_integral_matrix_inv_products γ
theorem reindexRat_mul {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : Vec2 c ℝ) : reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec y _ _).symm
theorem arithmeticAction_mem_conj_locus (h : γ ∈ D.level2 3) (m : y ∈ IsTrivialOn D (realSquareMatrix l)) : act2 γ y ∈ IsTrivialOn D (realSquareMatrix (queryKey γ * l * queryKey γ⁻¹)) := ⟨arithmeticAction_mem_of_terms (isAut_unipotent_real h) m.1, by
  change reindexRat _ _ = _
  rw [← reindex_eq_action, ← reindexRat_mul, mul_assoc, (mul_inv_cast2 γ).2, mul_one, reindexRat_mul, show reindexRat l y = y from m.2]⟩
theorem congruence_preserves_subfamily (h : γ ∈ D.level2 3) (m : SubFamily D B y) : SubFamily D B (act2 γ y) := by
  simpa only [one_pow, mul_one, reindex_eq_action] using subFamily_transport (isAutomorphism_of_congruence h) (denomBound_intCast _) ((congrArg (hasBoundedDenominator 1) (inv_eq_right_inv (mul_inv_cast2 γ).1)).mpr (denomBound_intCast γ⁻¹.1)) m
theorem conj_congruence (gp : QuadraticFieldExtensionBound) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum D) (h : γ ∈ D.level2 3) (m : HasCompatibleGaloisLift D B t l) : HasCompatibleGaloisLift D B t (queryKey γ * l * queryKey γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((canonical_heights_holds3 D 3).1 γ).1 h).2
  have := inner_frame_apply_eq_matrix_sum D _ 1 s (isAutomorphism_of_congruence h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [queryKey, Matrix.one_apply, this])
  exact ⟨queryKey γ * α, ⟨basisChange_mul (isAutomorphism_of_congruence h) a1, (congrArg (· ∈ FrameworkConditions D) (ratMatrixToReal_mul (queryKey γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ denomBound_mul (denomBound_intCast _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (queryKey γ⁻¹), (mul_inv_cast2 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem mono28 {B' : ℕ} (m : HasCompatibleGaloisLift D B t l) (h : B ≤ B') : HasCompatibleGaloisLift D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, denomBound_mono a.1.2.2 h⟩, a.2⟩
def AdaptedValuationEstimates : Prop := forAllGenerators fun c D X _ t => ∀ Γ Y B, GradingRep D Γ Y → ∃ s : Finset (SquareMatrix D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, HasCompatibleGaloisLift D B (t i) l → (IsTrivialOn D (realSquareMatrix l)).Nonempty ∧ (∃ γ ∈ Γ, queryKey γ * l * queryKey γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, HasCompatibleGaloisLift D B (t i) (queryKey γ * l * queryKey γ⁻¹)
theorem relfinrank_bounds_of_orbit_card (gp : QuadraticFieldExtensionBound) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (left_independent_input_proof : SmallPointGapAndCounting) (thirdInput2 : nearbyBoundedFixedPoint) (reduction_framework_holds : BoundedCenterConfiguration) : AdaptedValuationEstimates := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := reduction_framework_holds D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := thirdInput2 n, left_independent_input_proof n
  obtain ⟨c, hc⟩ : encodedChartWitness fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, hPartTwo, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, hAdjointPairs, -, k⟩ := k i
  obtain ⟨one_le_I_two, -, alpha_add_three_le_two_pow_I_two⟩ := k B l m
  have x : ∃ x, x ∈ IsTrivialOn D (realSquareMatrix l) := m.elim fun α a => ⟨reindexRat α (reindexRat ι y₀), a.1.1.2.2.2 _ hPartTwo.1, by
    change reindexRat _ _ = _
    rw [← reindexRat_mul l, a.2, reindexRat_mul, hAdjointPairs]⟩
  obtain ⟨y₁, hy1Mem, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ one_le_I_two alpha_add_three_le_two_pow_I_two x.choose_spec
  obtain ⟨γ, g, q, hBoundedPreds, hGammaSecond, -⟩ := s2 l y₁ one_le_I_two (denomBound_mono alpha_add_three_le_two_pow_I_two (by omega)) hy1Mem.2 (spreadGain_mono y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, hBoundedPreds, by rw [← hGammaSecond, mul_assoc, (mul_inv_cast2 γ).1, mul_one]⟩⟩,
    fun γ g => conj_congruence gp inner_frame_apply_eq_matrix_sum s (L.1 g) m⟩
theorem normFromZero_action_eq (cn : ProjectiveThetaImageInvariance) (h : γ ∈ D.level2 3) (m : y ∈ D.X) (e : g (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k * f y) :
    norm2 D k g (act2 γ y) = norm2 D k f y := by
  rw [norm2, norm2, e, ← (finite_coord_valuations_below_one cn (isAut_unipotent_real h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem exists_torsion_mul_eval_ne_zero (overflow_le_bucket_capacity : F.SpecialLieStructure) (D : Datum2) : D.IsAnalyticallyIrreducible D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => mem_realSpan_top : D.subspaceSlice ⊤ D.y₀ = D.X) ▸
  (overflow_le_bucket_capacity D ⊤ _ ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩).2.2.2.2.2.2.2.1
theorem exists_domainDim_eq_succ (s : isIrreducibleDatum D) : ∃ e, domainComplexDimension D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (eq_zero_of_ad_eq_zero D.mem (by
  have := finrank_inf_pp_eq_two_mul (D := D) (U := ⊤) ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  rw [Datum2.hFinMod, (eq_top_iff.2 fun _ _ => mem_realSpan_top : project2 ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem dimension_le : domainComplexDimension D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem aeval_apply_eq_eval7 {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem eval_mem_subalgebra2 {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (aeval_apply_eq_eval7 s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def upper_companion : (Vec2 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def analyticSubalgebra : Subalgebra ℂ (D.X → ℂ) := (relMatrix D).map (upper_companion D)
def automorphicSpace (k : ℕ) : Submodule ℂ (analyticSubalgebra D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = act2 γ y → g.1 y' = D.idx5 (domainActionMatrix D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (automorphicSpace D Γ k) := (automorphicSpace D Γ k).addCommGroup
instance : Module.Free ℂ (automorphicSpace D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : coefficientSpace D Γ 1 k f) : analyticSubalgebra D := ⟨upper_companion D f, f, (mem_coefficientSpace_iff2.1 h).1, rfl⟩
theorem mk_mem_automorphicSpace (h : coefficientSpace D Γ 1 k f) : mk h ∈ automorphicSpace D Γ k := fun γ m y y' e => (congrArg f e).trans ((mem_coefficientSpace_iff2.1 h).2 γ m y y.2)
theorem exists_mk_of_mem_weightSpace (L : Γ ≤ D.level2 3) {g : analyticSubalgebra D} (h : g ∈ automorphicSpace D Γ k) : ∃ (f : _) (s : coefficientSpace D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, mem_coefficientSpace_iff2.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, arithmeticAction_mem_of_terms (isAut_unipotent_real (L a)) b⟩ rfl⟩, rfl⟩
theorem mul_mem_weightSpace {a b : ℕ} {x z : analyticSubalgebra D} (p : x ∈ automorphicSpace D Γ a) (q : z ∈ automorphicSpace D Γ b) : x * z ∈ automorphicSpace D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem hermitianDomain2 (i : D.IsAnalyticallyIrreducible D.X) : IsDomain (analyticSubalgebra D) := by
  haveI : Nonempty D.X := ⟨⟨_, base_point_mem_domain⟩⟩
  haveI : NoZeroDivisors (analyticSubalgebra D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem weightSpace_finite_and_finrank_le (L : Γ ≤ D.level2 3) {N : ℕ} (h : ∀ j (f : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (automorphicSpace D Γ k) ∧ Module.finrank ℂ (automorphicSpace D Γ k) ≤ N := by
  have : Module.rank ℂ (automorphicSpace D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => exists_mk_of_mem_weightSpace L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((analyticSubalgebra D).val.toLinearMap ∘ₗ (automorphicSpace D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem exists_spanning_forms_of_basis (L : Γ ≤ D.level2 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (automorphicSpace D Γ k)) : ∃ z : Vec2 D.n ℝ → Fin r → ℂ,
    Span D D.X (coefficientSpace D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => exists_mk_of_mem_weightSpace L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, mk_mem_automorphicSpace m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : automorphicSpace D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, mk_mem_automorphicSpace m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((analyticSubalgebra D).val.toLinearMap ∘ₗ (automorphicSpace D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def eval_comp_aeval (y : D.X) : analyticSubalgebra D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (analyticSubalgebra D).val
theorem evalAt_comp_aeval_mk {κ : Type} {s : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, coefficientSpace D Γ 1 k (s · i)) (y : D.X) :
    (eval_comp_aeval y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (eval_comp_aeval y) P
theorem hRelation3 {e w Δ : ℕ} {s : Vec2 D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.level2 3) (w0 : 0 < w) (h : ∀ i, coefficientSpace D Γ 1 w (s · i)) (one_le_I_two : IsNondegenerate2 D.X s)
    (alpha_add_three_le_two_pow_I_two : ∀ k f, coefficientSpace D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, coefficientSpace D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : GradedGenerationData (automorphicSpace D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := mul_mem_weightSpace
  mem := ⟨w0, fun i => mk_mem_automorphicSpace (h i)⟩
  ind j P p z := one_le_I_two j P p fun y m => (RingHom.congr_fun (evalAt_comp_aeval_mk h ⟨y, m⟩) P).symm.trans ((congrArg (eval_comp_aeval _) z).trans (map_zero _))
  dim k := weightSpace_finite_and_finrank_le L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := exists_mk_of_mem_weightSpace L m
    obtain ⟨P, p1, p2, hEvalEq⟩ := alpha_add_three_le_two_pow_I_two k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (eval_comp_aeval y).toRingHom _).trans
      (by rw [evalAt_comp_aeval_mk]; exact hEvalEq y y.2))⟩
end PureShimura2.ModularFunctionBounds.GradedRelations
