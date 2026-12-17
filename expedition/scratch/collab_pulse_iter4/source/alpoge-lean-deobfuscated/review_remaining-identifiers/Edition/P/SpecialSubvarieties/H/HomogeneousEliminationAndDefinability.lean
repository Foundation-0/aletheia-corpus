/- Reading edition
Builds integer weighted homogeneous forms bounding determinantal eliminations, and derives
that suitable sets of period matrices are defined by bounded integer polynomial families
with bounded parameters.
-/

import P.SpecialSubvarieties.R.RationalGridDensityInAdmissibleFamilies
import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds
import P.SpecialSubvarieties.L.LinearCoordinateFamiliesAndScaling
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveVarieties2
open Matrix Complex MvPolynomial Filter Topology
open Siegel2 MixedShimura2 Siegel2.ThetaAndLieBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem exists_resultant_form_bound {μ κ : Type} {n e : ℕ} (j : Fin n → κ → μ) (β : Fin (n + 1) → κ →₀ ℕ) (h : ∀ l, (β l).degree = e) :
    ∃ F : MvPolynomial (μ ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) e ∧
      (∀ (t : μ ⊕ κ → ℂ) (ρ : ℝ), (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t F‖ ≤ (n + 1).factorial * ρ ^ (e * (n + 1))) ∧
      ∀ ρ : μ → ℂ, ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous e ∧ ∀ x, aeval (Sum.elim ρ x) F = eval x P ∧ eval x P =
        (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (fun a => ρ ∘ j a) a) (monomial (β l) 1)).det := by
  let v : Fin (n + 1) → κ → μ ⊕ κ := Fin.cons Sum.inr fun a => Sum.inl ∘ j a
  have e1 : ∀ t : μ ⊕ κ → ℂ, aeval t (of fun a l => rename (v a) (monomial (β l) (1 : ℤ))).det =
      (of fun a l => eval (t ∘ v a) (monomial (β l) 1)).det := fun t => by
    rw [AlgHom.map_det]
    congr 1
    ext a l
    simp [aeval_rename, aeval_monomial, eval_monomial]
  refine ⟨(of fun a l => rename (v a) (monomial (β l) 1)).det, ?_, fun t ρ ht => ?_, fun ρ => ⟨∑ l : Fin (n + 1), C ((-1) ^ (l : ℕ) *
    (of fun a k => eval (ρ ∘ j a) (monomial (β (l.succAbove k)) 1)).det) * monomial (β l) 1, IsHomogeneous.sum _ _ _
      fun l _ => (isHomogeneous_monomial 1 (h l)).C_mul _, fun x => ?_⟩⟩
  · rw [← det_transpose, det_apply']
    refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    convert (IsWeightedHomogeneous.prod Finset.univ _ (Fin.cons e 0) fun a _ => ?_).C_mul (Equiv.Perm.sign σ : ℤ)
    · simp
    · simp [Fin.sum_univ_succ]
    · rw [transpose_apply, of_apply, rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
      cases a using Fin.cases <;> simp [v, ← h (σ 0), Finsupp.degree_apply, Finsupp.sum]
  · rw [e1, pow_mul]
    refine (det_le (abv := NormedField.toAbsoluteValue ℂ) (x := ρ ^ e) fun a l => ?_).trans_eq (by simp)
    show ‖eval (t ∘ v a) (monomial (β l) 1)‖ ≤ _
    rw [eval_monomial, one_mul, Finsupp.prod, norm_prod, ← h l, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (ht _) _)
  · refine (and_iff_right_of_imp fun h => ?_).2 ?_
    · rw [h, e1]
      congr 1
      ext a l
      cases a using Fin.cases <;> rfl
    · rw [det_succ_row_zero, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, eval_C, mul_right_comm]; rfl

theorem exists_rank_presentation_of_samples (c1 : ThetaMatrixArithmetic.PointMorphisms) {M n e d η R : ℕ} {V : Set (CoordinateFamily (g + r))} (hV : GrowthBounds.IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) (MixedShimura2.co M) Set.univ e V)
    {p : Fin n → CoordinateFamily (g + r)} (hp : ∀ j, p j ∈ V) (h0 : ∀ k ≤ e, ∀ P : MvPolynomial (PreservesUpper g r M) ℂ, P.IsHomogeneous k →
      (∀ j, eval (MixedShimura2.co M (p j)) P = 0) → ∀ T ∈ V, eval (MixedShimura2.co M T) P = 0)
    (ar : ∀ j, ∃ (k : ThetaAndLieBounds.ComplexSubfield) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ d) ∧ s ≠ 0 ∧ ∀ i, s * MixedShimura2.co M (p j) i ∈ k ∧
      IsIntegral ℤ (s * MixedShimura2.co M (p j) i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * MixedShimura2.co M (p j) i)‖ ≤ Real.exp η)
    (b : n * Fintype.card (PreservesUpper g r M) * (η + 1) + (d ^ n + ((n + 1).factorial + e * (n + 1))) ≤ R) :
    ∃ μ ≤ R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ PreservesUpper g r M) ℤ)), RankPresentation R 𝒢 ∧ RelationInput ρ R R ∧
      V = StepFiber (siegelBlockMatrices g r) (MixedShimura2.co M) 𝒢 ρ := by
  choose k s k1_2 s0 k2 using ar
  obtain ⟨𝒢, g1, g2⟩ := hV
  obtain ⟨μ, hμ, ⟨E⟩⟩ : ∃ μ, μ = n * Fintype.card (PreservesUpper g r M) ∧ Nonempty (Fin n × PreservesUpper g r M ≃ Fin μ) :=
    ⟨_, rfl, ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])⟩⟩
  rw [← hμ, mul_add_one] at b
  let ρ : Fin μ → ℂ := fun i => s (E.symm i).1 * MixedShimura2.co M (p (E.symm i).1) (E.symm i).2
  refine ⟨μ, by omega, ρ, {F | RankPresentation R {F} ∧ ∀ T ∈ V, aeval (Sum.elim ρ (MixedShimura2.co M T)) F = 0}, fun F h => h.1 F rfl, ?_,
    Set.Subset.antisymm (fun T h => ⟨(g2.le h).1, fun F a => a.2 T h⟩) fun T h => g2.ge ⟨h.1, fun P a => by_contra fun x => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := finite_dimensional_sup_and_finrank_le_pow k k1_2 Finset.univ
    have m : ∀ i, ρ i ∈ Finset.univ.sup k := fun i => Finset.le_sup (f := k) (Finset.mem_univ _) (k2 _ _).1
    generalize Finset.univ.sup k = K at a1 a2 m
    have : NumberField K := {}
    rw [Finset.card_fin] at a2
    refine ⟨K, this, fun i => ⟨_, m i⟩, by omega, fun _ => rfl, (div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => log_height_le_of_integral_conjugate_bound (η := η) ((isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom
        Subtype.val_injective).1 (k2 _ _).2.1) η.cast_nonneg fun φ => ?_).trans ?_)⟩
    · obtain ⟨σ, hσ⟩ := ThetaMatrixArithmetic.exists_complex_aut_extending_embedding c1 K φ.toRatAlgHom
      exact (congrArg _ (hσ _).symm).trans_le ((k2 _ _).2.2 σ)
    · rw [Finset.card_fin, nsmul_eq_mul, mul_left_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (Nat.cast_nonneg _)
  obtain ⟨⟨m, m1, hMSpec⟩, -⟩ := g1 P a
  obtain ⟨c, j, β, a1, a2, a3, hCombo⟩ := exists_separating_monomial_minor (fun j => s j • MixedShimura2.co M (p j)) _ hMSpec (fun j => by
    rw [eval_smul_of_homogeneous2 hMSpec, (g2.le (hp j)).2 P a, mul_zero]) x
  obtain ⟨F, f1, f2, hLiftExists7⟩ := exists_resultant_form_bound (fun a i => E (j a, i)) β a2
  obtain ⟨P', hLiftExists7, hPPrime⟩ := hLiftExists7 ρ
  have e : (fun a => ρ ∘ fun i => E (j a, i)) = (fun j => s j • MixedShimura2.co M (p j)) ∘ j := by ext; simp [ρ]
  rw [e] at hPPrime
  rw [Fintype.card_fin] at a1
  refine hCombo ((hPPrime _).2.symm.trans ((hPPrime _).1.symm.trans (h.2 F ⟨?_, fun T' h' => (hPPrime _).1.trans (h0 m m1 P' hLiftExists7 (fun i =>
    (mul_eq_zero.1 ((eval_smul_of_homogeneous2 hLiftExists7 _ _).symm.trans ((hPPrime _).2.trans (a3 i)))).resolve_left (pow_ne_zero _ (s0 i))) T' h')⟩)))
  rintro _ rfl
  have := Nat.factorial_le (Nat.succ_le_succ a1)
  have := Nat.mul_le_mul m1 (Nat.succ_le_succ a1)
  exact ⟨fun t y hYMem y2 => (f2 t y y2).trans (mul_le_mul (GrowthBounds.lt_two_pow_of_le (Nat.cast_le.2 (by
    simp only [Nat.succ_eq_add_one] at *; omega))).le (pow_le_pow_right₀ hYMem (by
    simp only [Nat.succ_eq_add_one] at *; omega)) (by positivity) (by positivity)), m, f1⟩

theorem htSpec (fx : GrowthBounds.IsTrivialOn) (f : ThetaAndLieBounds.Frame) (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (fb : factorization3) (hTowerInput : GrowthBounds.AnalyticCurveSelection) (ms : BoundedLiftNormalizerStatement) (al : dimensionFormula 6)
    (go : UniformThetaBoundsAndRelations) (cn : CountingToAnalyticCurve) (dg : SpecialCountAndDegreeBounds) : BoundedLieOrbitEquations := by
  intro g M lv r R hRLarge 𝔥 T h sz
  have lo : ∀ k ≤ 8, logT k g M := fun k e => ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index e _)).trans lv.2⟩
  have hLvSix := lo 6 (by norm_num)
  have hGo := go g M hLvSix
  have A := hGo.pure.1.1.mono hRLarge.1
  have hFbGood := fb.hMLeB2 g r M _ _ hGo.good
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth A
  have hr := (Nat.le_add_left r g).trans hRLarge.2
  have hEZeroBound := GrowthBounds.le_E 0 R
  have hCardLeE : Fintype.card (PreservesUpper g r M) ≤ GrowthBounds.E 1 R := by
    rw [Fintype.card_prod, Fintype.card_option, show Fintype.card (LayeredIndex g M) = M ^ (2 * g) by simp [two_mul]]
    refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Fintype.card_subtype_le _) 1)).trans (GrowthBounds.le_E_one_of_Le hR ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := A.le.2
    repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound
  obtain ⟨e, e1, cut⟩ : ∃ e ≤ GrowthBounds.E 33 R, GrowthBounds.IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) (MixedShimura2.co M) Set.univ e (orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T)) := by
    obtain ⟨_, hFbProp⟩ := (fb.hDefMatrix g r M _ _ hGo.good).1
    obtain ⟨D, ε, d1, d2⟩ := ProjectiveTransfer.exists_linear_coordinate_family l.hMatrixInput hFbGood hFbProp
    have n1 : D.n ≤ GrowthBounds.E 1 R := (Fintype.card_fin _).ge.trans ((Fintype.card_congr ε).trans_le hCardLeE)
    have sp : D.SpecialSet2 (orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T)) := ⟨𝔥, T, h, LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, rfl, rfl⟩; simp), rfl⟩
    obtain ⟨𝒢, g1, g2⟩ := ZilberPink3.A.hShiftPartition fx D.model ((al g M hLvSix r ⊥ D).1.sub _ sp).1 (ω := GrowthBounds.E 32 R)
      (GrowthBounds.le_E_succ_of_Le (k := 31) hR (by rw [Fintype.card_fin]; have := GrowthBounds.up (k := 31) n1; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)) fun c => ((dg g M (lo 7 (by norm_num)) r ⊥ D _
        ⟨⟨GrowthBounds.le_E_of_le 1 hRLarge.1, GrowthBounds.le_E_of_le 1 hRLarge.2⟩, n1, fun i => (d1 i).trans_le (le_trans (by norm_num) (hR.E 1)), bot_le⟩ R).2 _ sp
        ⟨𝔥, T, h, sz, rfl⟩ c).imp fun P ⟨a, ⟨⟨k, k1_2, k2⟩, b⟩, d⟩ => ⟨a, ⟨⟨k, k1_2.trans (GrowthBounds.le_E_succ_of_Le (k := 31) hR (by
          have := (GrowthBounds.E_comp 30 1 R).le; have := GrowthBounds.up (k := 31) hEZeroBound; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)), k2⟩, b⟩, d⟩
    refine ⟨_, ?_, rename ε '' 𝒢, Set.forall_mem_image.2 fun P a => ⟨(g1 P a).1.imp fun k b =>
      ⟨b.1, b.2.rename_isHomogeneous⟩, fun _ => trivial⟩, g2.trans ?_⟩
    · exact GrowthBounds.le_E_succ_of_Le (k := 32) hR (by rw [ZilberPink3.A.levelStepCount, Fintype.card_fin]; have := le_refl (GrowthBounds.E 32 R); have := GrowthBounds.up (k := 32) n1; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
    · simp only [Set.forall_mem_image, eval_rename, Function.comp_def, ← d2]
      rfl
  obtain ⟨c, -, -, -, c0, hcR, -, red, -⟩ := GrowthBounds.exists_bounded_theta_constants A
  obtain ⟨a, a1, ms⟩ := ms g r c c0 R hR hκ hr hcR
  have a2 : (R + 2) ^ a ≤ GrowthBounds.E 11 R := GrowthBounds.le_E_succ_of_Le (k := 10) hR (by have := GrowthBounds.up (k := 10) hEZeroBound; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  have hMonoN : ∀ {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ}, SpannedByBounded U N → N ≤ N' → SpannedByBounded U N' := fun h e =>
    h.trans (Submodule.span_mono fun A ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (Nat.cast_le.2 e), z⟩)
  have mv : ∀ (𝔨 : Lie (g + r)) T, MixedShimura2.IsAdmissibleExtension 𝔨 T → SizeAtMost2 𝔨 R → ∃ γ 𝔩, FixesLowVectors γ ∧ IsReducedMixedPoint c (act2 γ.1 T) ∧ SizeAtMost2 𝔩 R ∧
      MixedShimura2.IsAdmissibleExtension 𝔩 (act2 γ.1 T) ∧ act2 γ.1 '' MixedShimura2.lieLocus 𝔨 T = MixedShimura2.lieLocus 𝔩 (act2 γ.1 T) := fun 𝔨 T h sz => by
    obtain ⟨γ, i, m⟩ := (l.hSymmetricInput g r).2.2.2.2.2.2 c red T h.1
    obtain ⟨𝔩, powAct⟩ := exists_conjugate_lie2 G γ 𝔨
    obtain ⟨t1, -, t2⟩ := eq_zero_of_posDef_adjoint_trace G l i powAct
    exact ⟨γ, 𝔩, i, m, t1 _ sz, (t2 T h.1).2.1 h, (t2 T h.1).2.2.1⟩
  obtain ⟨T₁, h₁, hx⟩ : ∃ T₁, MixedShimura2.IsAdmissibleExtension 𝔥 T₁ ∧ ∀ γ, FixesLowVectors γ → IsReducedMixedPoint c (act2 γ.1 T₁) → ∀ i j,
      |hcLe2 (tau2 (act2 γ.1 T₁)) i j| ≤ GrowthBounds.E 33 R := by
    obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T h sz
    obtain ⟨q, v₀, s₀, liePrime, -, -, u1, -, -, powAct, -, hLeMul3, hStepBound26, -⟩ := ms 𝔩 _ R m (x.left_combined_of_linear_input l) s
    obtain ⟨-, d1, d2⟩ := admissible_set_parametrization f l ((u1.map _).smul _) powAct (hLeMul3 x) x
    obtain ⟨τ, v, S, -, z, z'⟩ := d1 _ x
    have hProjSection : ∀ (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) s, tau2 (point2 τ v s) = τ := fun _ _ _ => by ext; simp [tau2, point2]
    obtain ⟨τ₁, hTauBound, hTauProp⟩ := exists_reduced_point_bounded_entries f c0 (hR.E 11) (GrowthBounds.le_E_of_le 11 hκ) (GrowthBounds.real_le_E_of_le_base 11 hcR) z.1 (hProjSection τ _ _ ▸ z' ▸ m.2.1)
      fun A hA => Submodule.span_mono (by
        rintro A ⟨x, B, y, z⟩
        exact ⟨x, B, z.symm, fun i j => by exact_mod_cast y i j⟩) (hMonoN hStepBound26 a2 hA)
    obtain ⟨T₁, hTMem, hTProp⟩ := y.ge (x.mem_lie_domain_iff_admissible.2 (d2 τ₁ 0 0 isSymm_zero ⟨hTauBound, zero_mem _, zero_mem _⟩))
    refine ⟨T₁, h.mem_lie_domain_iff_admissible.1 hTMem, fun δ i' m' => ?_⟩
    obtain ⟨P, hP⟩ := (l.hOptimalInput g r).2.1
    have hMemP := (hP _).1 (P.mul_mem ((hP _).2 i') ((hP _).2 (fixes_low_inv l i)))
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.hOptimalInput g r).2.2.1 _ hMemP
    have := (action_on_grid_components f l.hSymmetricInput (symm_of_fixes_low l.hOptimalInput hMemP e) e (arithmeticAction_mem_of_terms G l i hTMem.1)).2.1
    rw [← arithmeticAction_mul_apply G l i hMemP hTMem.1, inv_mul_cancel_right, hTProp, hProjSection] at this
    rw [GrowthBounds.E_comp] at hTauProp
    exact fun a b => GrowthBounds.real_le_E_of_le_E (this ▸ hTauProp γ₀ (this ▸ m'.2.1) a b)
  obtain ⟨γ, 𝔩, i, m, s, x, y⟩ := mv 𝔥 T₁ h₁ sz
  obtain ⟨q, v₀, s₀, liePrime, q0, hPredsBounded, u1, v1, v2, powAct, -, hLeMul3, hStepBound26, u4, hLastProp⟩ := ms 𝔩 _ R m (x.left_combined_of_linear_input l) s
  replace a2 := GrowthBounds.up (k := 33) a2
  obtain ⟨n, q', n1, hQPrimeLe, hSampleDeg, p, p1, p2⟩ := vanishing_on_admissible_of_sample_vanishing f fb.hB1 hTowerInput G l cn hLvSix ⟨GrowthBounds.le_E_of_le 33 hRLarge.1, GrowthBounds.le_E_of_le 33 hRLarge.2⟩
    (A.mono (GrowthBounds.le_E 33 R)) hFbGood q0 (hPredsBounded.trans a2) u1 (fun i j => (v1 i j).trans (by exact_mod_cast a2))
    (fun i j => (v2 i j).trans (by exact_mod_cast a2)) powAct (hLeMul3 x) (hMonoN hStepBound26 a2) (hMonoN u4 a2) (hMonoN hLastProp a2) x (hx γ i m)
  rw [GrowthBounds.E_comp] at n1 hSampleDeg p1
  choose p' hTMem hTProp using fun j => y.ge (x.mem_lie_domain_iff_admissible.2 (p1 j).1)
  rw [h.lie_domain_eq_of_admissible h₁] at hTMem y
  have hPure := (go g (M * (2 * q')) ⟨Nat.mul_pos lv.1 (by omega), hLvSix.2.mul_right _⟩).pure
  have hELe : GrowthBounds.E 95 (M * (2 * q')) ≤ GrowthBounds.E 146 R := (GrowthBounds.E_mono 95 (GrowthBounds.le_E_succ_of_Le (k := 50) hR (by
    have := GrowthBounds.le_E_of_le 50 A.le.1; have := GrowthBounds.up (k := 50) hSampleDeg; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))).trans_eq (GrowthBounds.E_comp 95 51 R)
  refine exists_rank_presentation_of_samples ThetaAndLieBounds.preliminary_hypotheses.hOneLe2 cut (fun j => mem_orbit_hull _ (hTMem j)) (fun k k1_2 P hP H => ?_) (fun j => IsBoundedRationalPoint.exists_integral_scaling_with_conjugate_bound f fb.hB1
    (hPure.1.1.mono hELe) (hPure.2.mono hELe) ?_) (GrowthBounds.le_E_succ_of_Le (k := 179) hR (by
      have := GrowthBounds.up (k := 179) n1; have := GrowthBounds.up (k := 179) hCardLeE; have := GrowthBounds.up (k := 179) e1; have := GrowthBounds.up (k := 179) (GrowthBounds.E_comp 9 146 R).le; have := GrowthBounds.up (k := 179) (GrowthBounds.E_comp 17 146 R).le; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  · rintro _ ⟨δ, hδ, T', h', rfl⟩
    obtain ⟨P', r1, r2⟩ := exists_homogeneous_transform_zero_iff hFbGood i hP
    obtain ⟨t, -, ht⟩ := ((hFbGood.mem δ).1 hδ).2 T' h'.1
    rw [ht, eval_smul_of_homogeneous2 hP, (r2 T' h'.1 (arithmeticAction_mem_of_terms G l i h'.1)).1 (p2 k (k1_2.trans e1) P' r1 (fun j => hTProp j ▸
      (r2 _ (hTMem j).1 (arithmeticAction_mem_of_terms G l i (hTMem j).1)).2 (H j)) _ (x.mem_lie_domain_iff_admissible.1 (y.le ⟨_, h', rfl⟩))), mul_zero]
  · have := (p1 j).2.act2 f l.hOptimalInput l.hSymmetricInput (fixes_low_inv l i)
    rw [← hTProp, arithmetic_action_inv_apply2 G l i (hTMem j).1] at this
    exact ⟨this.1, this.2.1.imp fun t a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 (GrowthBounds.E_mono_index (by norm_num) R))⟩,
      this.2.2⟩

end ZilberPink3.ProjectiveVarieties2
