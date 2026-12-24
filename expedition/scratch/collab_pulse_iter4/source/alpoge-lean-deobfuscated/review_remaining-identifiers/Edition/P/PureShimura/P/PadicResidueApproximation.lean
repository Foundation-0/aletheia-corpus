/- Reading edition
Produces a congruence element with controlled p-adic norm whose action approximates a
given displacement near a domain point, using multiplicative weight bounds on elementary
generators.
-/

import P.PureShimura.A.ArithmeticLatticesInRealGroup
import P.PureShimura.C.ClosedSubmonoidsContainingExponentials
import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.S.SpecializationSeparationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation MeasureTheory RealInnerProductSpace
open W (FrameworkConditions realSquareMatrix reindexRat approxClosure IsReduced2)
open Siegel2.FrobeniusProjectiveFiltration.Height3 (encodedChartWitness)
open H.SpecializationSeparation (pow_const3)

theorem exists_residue_approx_element {D : Datum2} {r : ℕ} [hr : Fact r.Prime] [gp : Fact QuadraticFieldExtensionBound] (tau : KernelSquareTorsionApproximation) (derivation_kernel_of_local_constancy : DerivationKernelCondition) (approximate_nilpotent_ad_exp : ArithmeticElementsLiftToSiegel) (sp : W.isIrreducibleDatum D) (hRLe20 : 16 ≤ r) {Z}
    (T : hBetaLe5 D Z) {ν : SquareMatrix D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (neg_one_zpow_mul_self3 : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (hRoot18 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (adExp D (t • Z i j)) b) (hu : ∀ α ∈ UniformResiduesBelowDepth D r 3, realSquareMatrix α ∈ FrameworkConditions D) {y} (hy : y ∈ D.X)
    (h : ComponentGroup D) {c c' V R E W : ℕ} (hNorm11 : hPolar D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : ComponentGroup D, domainSeparation D y (g.1 *ᵥ y) ≤ c ^ 2 → PolynomialAction (D.twistedKillingForm y) R g.1 ∧ PolynomialAction (D.twistedKillingForm y) R g⁻¹.1)
    (hInd6 : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.level2 3, γ ≠ 1 → 1 ≤ W * domainSeparation D x (act2 γ x)) {p : ℕ → Vec2 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ i, 0 < m i ∧ approxClosure D 1 (act2 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, approxClosure D 1 y (p i) → m i ≤ {γ ∈ D.level2 3 | approxClosure D c (act2 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ UniformResiduesBelowDepth D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖ratMatrixCastHom ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, hPolar D (h.1 *ᵥ y) ((realSquareMatrix α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * hPolar D y v := by
  letI : MeasurableSpace (ComponentGroup D) := borel _
  haveI : BorelSpace (ComponentGroup D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := exists_planeNorm_of_posDef (mem_periods_of_mem_domain hy).2
  have hELower : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have hKPow : (2 : ℝ) ≤ E := le_trans (by simp; positivity) hELower
  have hEPos : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ hPolar D y v := fun v => (mem_periods_of_mem_domain hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → hPolar D y (A *ᵥ v) ≤ a ^ 2 * hPolar D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : ComponentGroup D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have hKappaCont : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.height_bound_of_offdiag.comp (continuous_subtype_val.sub continuous_const))))
  have hKappaSupport : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' hEPos).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have hKappaUnit : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have hKappaOneNeZero : κ 1 ≠ 0 := by rw [hκ, show (1 : ComponentGroup D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have hKappaCompact : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * hPolar D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, domainSeparation] using om _ _ y (hKappaSupport g z).le⟩
  have hKappaDistBound : ∀ (g w x : ComponentGroup D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → hPolar D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * hPolar D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, domainPairMatrix_invariant, div_eq_mul_one_div]
    exact om _ _ v (hN.controlled_approx_of_same_point (one_div_le_one_div_of_le two_pos hKPow) (hKappaSupport x a) (hKappaSupport _ b))
  have fr : ∀ g : ComponentGroup D, g = 1 ∨ g = h → ∀ γ ∈ congruenceSubgroupReal D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := hInd6 (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (hgZero2 ℝ) e).trans cast_integral_matrix_one)))
    rw [mul_assoc g⁻¹] at b
    have u := hKappaDistBound g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = act2 γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left hNorm11 (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (congruenceSubgroupReal D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (congruenceSubgroupReal D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ hKappaOneNeZero, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 hKappaOneNeZero (by simpa using e))⟩]
    exact isOpen_ne_fun (hKappaCont.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, hFSpec⟩ := exists_fundamentalDomain_volume_bound Measure.haar hu hy v1 v2 v3
  replace hFSpec := hFSpec.trans (mul_le_mul_left (measure_le_of_norm_bound Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l hEPos.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj hFSpec
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt hKappaCompact.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, hPredsDefinable, hScalarsFormula, hEvalAdNeg, hFourTensor⟩ := rep _ Measure.haar (congruenceSubgroupReal D 3) (arithmeticSubgroupReal D r) (fun j => congruenceSubgroupReal D (3 * r ^ j)) F κ (congruence_le_of_dvd dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => roundedWeight_le_scaled (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (relIndex_ne_zero_and_conj_absorb (by omega) hu) fd
    (hFSpec.trans_lt fin.lt_top) hKappaCont hKappaCompact hKappaUnit
  have := countable_discrete_subgroup (congruenceSubgroupReal D 3)
  have hHaarPos : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (hFSpec.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin hFSpec
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (hKappaUnit g).1)
      (hKappaCont.integrable_of_hasCompactSupport hKappaCompact) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (hFourTensor 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) hHaarPos
  obtain ⟨a, a1, a2, a3⟩ := exists_rational_hom_of_arithmetic hu
  obtain ⟨δ, g, d1, d2⟩ := exists_bounded_approx_element tau derivation_kernel_of_local_constancy approximate_nilpotent_ad_exp sp hRLe20 T n1 neg_one_zpow_mul_self3 hRoot18 a a2 Q (by simpa only [a3] using hPredsDefinable) hScalarsFormula hEvalAdNeg (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((hFourTensor 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have hTagOne := (hFourTensor 1).2.2.1 (fr 1 (.inl rfl))
      have hTagH := (hFourTensor h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ hHaarPos.ne' ((hFourTensor h).2.1.trans (hFourTensor 1).2.1.symm)] at hTagH
      have hTwoPowLarge : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have hInnerPos : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right hTwoPowLarge (mul_pos hInnerPos hInnerPos), mul_le_mul_of_nonneg_right s1 hInnerPos.le])
  obtain ⟨γ, m, γ', m', x, x1, hGammaSpec⟩ := ((hFourTensor 1).2.2.2 h).1 δ d1
  have z : ∀ ε : arithmeticSubgroupReal D r, ε.1 ∈ congruenceSubgroupReal D 3 → ‖ratMatrixCastHom ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show ratMatrixCastHom ℚ_[r] (queryKey γ) = domainActionMatrix ℚ_[r] γ.1 from ratCast_intCast_matrix _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : arithmeticSubgroupReal D r, ε.1 = γ := ⟨⟨γ, congruence_le_of_dvd dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : arithmeticSubgroupReal D r, ε.1 = γ' := ⟨⟨γ', congruence_le_of_dvd dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (hProd5 (z ε m) _).trans ((norm_mul_le_of_norm_le_one (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show realSquareMatrix (a (ε' * δ * ε)) = _ from a1 _]
  exact hKappaDistBound h _ x v x1 (by rwa [mul_one] at hGammaSpec)

theorem orbit_cover (tensor2 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (num : NumericalBounds) (hFrame25 : boundedBasisAndDisplacement) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (tr : HasPairedFlagTransfer) (coordForm : EmbeddingConjugacy) (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (derivation_kernel_of_local_constancy : DerivationKernelCondition)
    (approximate_nilpotent_ad_exp : ArithmeticElementsLiftToSiegel) (uniform_bound_implication : OrbitCountingBound) : pairReduction := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, hAdvice, hGenNeZero⟩ := cut.chartData2
  obtain ⟨r, hr, hRLe20, Z₀, T₀⟩ := exists_padic_torsion_values_of_frame hAdvice
  obtain ⟨quarterPart, hQuarterMin⟩ := exists_uniform_const T₀
  obtain ⟨d, hRateBound⟩ := squareThickening num tr coordForm s₀ hGenNeZero n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, hFrame25⟩ := hFrame25 n
  obtain ⟨primeData, uniform_bound_implication⟩ := uniform_bound_implication n
  have := Fact.mk gp
  have k := Siegel2.FrobeniusProjectiveFiltration.Height3.encodedChartWitness.const
  have i := Siegel2.FrobeniusProjectiveFiltration.Height3.encodedChartWitness.id2
  have pE := (((k (16 * c1)).mul (pow_const3 c2 (i.add ((k 2).mul (pow_const3 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((pow_const3 (quarterPart * 4) ((k 4).mul (((k 2).mul (pow_const3 n (pow_const3 n (((k 2).mul ((((k (2 * n ^ 4 * (1 + primeData) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + primeData) ^ c1)))).add (k 1))))).mul (pow_const3 primeData i)))).mul (pow_const3 quarterPart i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh hDegBound => ?_⟩
  obtain ⟨Z', ν, T, n1, neg_one_zpow_mul_self3, hRoot18, hSampleSpec⟩ := hQuarterMin D ι X b
  replace hRateBound := hRateBound D ι X sp le b
  replace hFrame25 := hFrame25 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := uniform_bound_implication D X le sp b.2.2.2.2.1
  have hu := fun α => realMatrix_mem_framework_of_mem (r := r) (α := α) (by omega) fun α q => inner_frame_apply_eq_matrix_sum D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize reindexRat ι y₀ = y at hRateBound hDegBound ⊢
  have hy := hRateBound.1
  have nn : ∀ v, 0 ≤ hPolar D y v := fun v => (mem_periods_of_mem_domain hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + primeData) ^ c1 * E + 1) * (1 + primeData) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ primeData = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, domainSeparation D x' x ≤ primeData ^ 2 → ∀ v, 0 ≤ hPolar D x' v → hPolar D x v ≤ ((1 + primeData) ^ c1 : ℕ) ^ 2 * hPolar D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg primeData, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have hInd6 : ∀ (Z' : ℕ) x, IsReduced2 D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.level2 3, γ ≠ 1 →
      1 ≤ W * domainSeparation D x (act2 γ x) := fun Z' x a l γ m n => (((hFrame25 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((mem_periods_of_mem_domain a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, hAlphaSpec⟩ := exists_residue_approx_element (of_basis_and_gram_bounds gatherAt routing_lower_bound) derivation_kernel_of_local_constancy approximate_nilpotent_ad_exp sp hRLe20 T n1 neg_one_zpow_mul_self3 hRoot18 hu hy ⟨h, hh⟩ (c := primeData) (V := (X + Z + 2) ^ primeData)
    (R := (1 + primeData) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (isAut_unipotent_real g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((tensor2 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [domainPairMatrix_invariant] at this
        exact this (nn v)
      exact (FinitenessEstimates.encodedChartWitness.twistedKillingForm_action_invariant (isAut_unipotent_real g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ hInd6 _ y hRateBound (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ hInd6 Z _ hDegBound (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨equivariant_of_uniformResidues a1, hu α a1, (bounded_denominator_of_norm_le a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ quarterPart) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ quarterPart ≤ (4 * Y) ^ (quarterPart * 4) * (X + Z + 2) ^ quarterPart := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((hSampleSpec g _ a2).trans (by exact_mod_cast this)) 1
  have hKPow : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (hAlphaSpec v) hZNonneg).trans (mul_assoc _ _ (hPolar D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end PureShimura2.SubdataAndModularForms.M
