/- Reading edition
Compares tower functions with the Ackermann function, bounds coordinate counts, combines
vanishing polynomials homogeneously, and bounds optimal subvarieties through rational
hulls and proportionality invariance.
-/

import P.SpecialSubvarieties.E.EffectiveMixedAndJacobiZilberPink
import P.MixedShimura.P.PureSiegelTransferCompatibility
import P.SpecialSubvarieties.H.HomogeneousSystemIntegralization
import P.SpecialSubvarieties.L.LinearCoordinateFamiliesAndScaling
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le tower_succ2 E_succ E_comp E_mono E_mono_index le_E le_E_of_le le_E_one_of_Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem tower_le_ack_four3 (k x : ℕ) : slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ2, pow_add]
    have h1 : 2 ^ slotDegree k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ slotDegree k x = z at h1 ⊢
    omega
theorem E_le_ack_five (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ]
    refine (tower_le_ack_four3 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem le_add_pow_of_le_add_mul_pow {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (hSizeBound8 : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast hSizeBound8
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have rho_inv_mul_rho : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have theta_mem_projective_cone : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ theta_mem_projective_cone (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ theta_mem_projective_cone (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (rho_inv_mul_rho.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ theta_mem_projective_cone (by omega)
theorem card_bounds_le_tower {x g r M δ n : ℕ} (boxFinset : ScaleAtLeast65536 x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.pairSub h2) (Le.pairSub h2)) Le.discriminant_estimates_le_bound
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.pairSub h3) (Le.add (j := 0) (Le.pairSub h1) (Le.pairSub h1))
  have cn : Le 4 x n := Le.of_le2 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.pairSub h4) Le.discriminant_estimates_le_bound) cn
  have hPowProductBound : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨le_E_one_of_Le boxFinset (Le.mono cn), le_E_one_of_Le boxFinset (Le.mono cp), le_E_one_of_Le boxFinset (Le.mono hPowProductBound)⟩
theorem twice_mul_add_twice_le_E_one {R c : ℕ} (hSpecial6 : ScaleAtLeast65536 c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.discriminant_estimates_le_bound (Le.mul (j := 1) (Le.add (j := 0) (Le.pairSub h) Le.discriminant_estimates_le_bound) (Le.pairSub le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.discriminant_estimates_le_bound (Le.pairSub h)
  exact le_E_one_of_Le hSpecial6 (Le.mono (Le.add c1 c2))
theorem exists_parameter_below_ackermann_bound {g r M δ n : ℕ} (bM : ScaleAtLeast65536 M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, ScaleAtLeast65536 R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ ackermannComplexityBound g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have boxFinset : ScaleAtLeast65536 x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := card_bounds_le_tower boxFinset (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := E_mono_index (by norm_num) x
  refine ⟨E 95 x, boxFinset.E 95, le_E 95 x, E_mono 95 (by omega), a.trans u, b.trans u, c.trans u,
    (twice_mul_add_twice_le_E_one ((boxFinset.E 95).E _) (le_E _ _)).trans ?_⟩
  rw [E_comp, E_comp]
  exact (E_le_ack_five _ _).trans (ack_le_ack le_rfl e)
theorem dim_optimal_eq_of_closed_eq {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed2 X 𝓕 = F.Closed2 X 𝓕') (SpecialSet2 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.Optimal2 X 𝓕 SpecialSet2 = F.Optimal2 X 𝓕' SpecialSet2 := by
  have a : F.Subvariety2 X 𝓕 = F.Subvariety2 X 𝓕' := by unfold F.Subvariety2; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains2; rw [a]
  exact ⟨b, by unfold F.Optimal2 F.sectionMassDefect; rw [a, b]⟩
theorem coordinates_eq_co_scaled {g r : ℕ} (M : ℕ) (T : CoordinateFamily (g + r)) : residue_partition_sum_mem M T = MixedShimura2.co M (MixedShimura2.ProjectiveTransfer.blockDilation (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), MixedShimura2.ProjectiveTransfer.blockScaleFactor g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [MixedShimura2.ProjectiveTransfer.blockScaleFactor]
  simp only [residue_partition_sum_mem, MixedShimura2.ProjectiveTransfer.blockDilation, this]
theorem card_coords_le (g r M : ℕ) : Fintype.card (MixedShimura2.PreservesUpper g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem exists_homogeneous_vanishing_union {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ GrowthBounds.CoordDual Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 hStep16 using fun W : 𝒲 => h W W.2
  choose k k1_2 k2 using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => k1_2 W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => k2 W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (hStep16 _ p b)

def LevelThreeSpecialSetSpec : Prop := ∀ g M, logT 6 g M → ∀ r 𝔲 (D : MixedShimura2.AsympMonotone g r M 𝔲),
  F.Spec (MixedShimura2.siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2)))
end ZilberPink3.ProjectiveTransfer
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix MvPolynomial ZilberPink3 ZilberPink3.ProjectiveTransfer
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le E_comp E_mono E_mono_index le_E le_E_of_le le_E_one_of_Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem rational_hull_bound (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (SubFamily (g + r))) {𝔥 : Lie (g + r)}
    {T : CoordinateFamily (g + r)} (a : IsAdmissibleExtension 𝔥 T) (z : SizeAtMost2 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    ComplexityAtMost2 Γ x (hull2 (mixedOrbitRel Γ) (blockDilation (M : ℚ) '' lieLocus 𝔥 T)) := by
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := exists_conjugate_lie2 G δ 𝔥
  obtain ⟨-, a1, hWidthBound, -⟩ := (eq_zero_of_posDef_adjoint_trace G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.exists_scaled_trace_projection (fixes_low_inv l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, hXSpec, -, -, hAtK⟩ := (l.faithfulEmb g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨localWitness, hLocalSpec, -⟩ := hAtK 𝔨 ((a1 a).left_combined_of_linear_input l)
  have a2 : IsAdmissibleExtension (bracket2 ((M : ℚ) • 1 : ReducedFourVertexData r ℚ) 𝔨) _ := ((l.hMatrixInput g r).2.2 _ x1).1.up
    (hXSpec.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).partner_le l s, t⟩)) localWitness.2.1
  refine ⟨γ, bracket2 ((M : ℚ) • 1 : ReducedFourVertexData r ℚ) 𝔨, e.gammaValid, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (scaled_lie_integral_span_bound l.hML2 l.faithfulEmb (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.hMatrixInput g r).2.2 _ x1).2.2.1 _ a2).2, ← hLocalSpec, ← hWidthBound, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := arithmeticAction_mem_of_terms G l p hy.1
    have := H.inv_dilation_arithmetic_action hM d e (H.rescale_properties (M : ℚ) m).1
    rw [block_dilation_cancel (inv_mul_cancel₀ n), arithmetic_action_inv_apply2 G l p hy.1] at this
    rw [← (H.rescale_properties (M : ℚ) m).2.2.2.1]
    exact (congrArg (blockDilation (M : ℚ)) this.symm).trans (block_dilation_cancel (mul_inv_cancel₀ n) _)
  · rintro B ⟨witness, Z, hZSpec, hEntryBound⟩
    exact ⟨witness, Z, hZSpec, fun i j => le_trans (by exact_mod_cast hEntryBound i j) hx⟩
  · have u : IsUnit (intToRat δ.1).det := ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing ((l.hOptimalInput g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [ParabolicLieAlgebraBounds.conj_inv_conj3 u]))
    rw [← ParabolicLieAlgebraBounds.conj_inv_conj3 u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (intToRat δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (intToRat δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, hZCondition, hImageEq⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [hImageEq, rat_matrix_inv]; rfl, hZCondition⟩

theorem optimal_subvarieties_count (z : LiftedFinitenessCount) {g r M : ℕ} (lv : logT 9 g M) (D : AsympMonotone g r M ⊥) (e : Fin D.n ≃ PreservesUpper g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {HeightAtMost2 : ℝ} (h0 : 0 ≤ HeightAtMost2)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (PreservesUpper g r M) K)} (k1_2 : Module.finrank ℚ K ≤ Dg)
    (k2 : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ HeightAtMost2 * Module.finrank ℚ K)
    {Z : Set (CoordinateFamily (g + r))} (eZ : Z = {T ∈ siegelBlockMatrices g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + HeightAtMost2 + 2) ^ ackermannComplexityBound g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + HeightAtMost2 + 2) ^ ackermannComplexityBound g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + HeightAtMost2 + 2) ^ ackermannComplexityBound g r M δ) ∧ {W | F.Optimal2 (siegelBlockMatrices g r) D.coordForm D.SpecialSet2 Z W}.Finite ∧
    {W | F.Optimal2 (siegelBlockMatrices g r) D.coordForm D.SpecialSet2 Z W}.ncard ≤ ω ∧ ∀ W, F.Optimal2 (siegelBlockMatrices g r) D.coordForm D.SpecialSet2 Z W →
      CoordinateRelationDegreeBound (co M) (F.dim (siegelBlockMatrices g r) D.coordForm W) ω W ∧ ∃ S, IsLeast {S | D.SpecialSet2 S ∧ W ⊆ S} S ∧ D.KernelTestBounds S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, hRPos, xR, f1, f2, hFactorialScaleBound, hConstraint, hx⟩ := exists_parameter_below_ackermann_bound (δ := δ) lv.large_level
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (card_coords_le g r M))
  have hSizeBound8 : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', rho_inv_mul_rho, hFamilyBound, hMul⟩ := exists_bounded_coefficient_presentation e 𝒢 (fun P h => (k2 P h).1) (R := R) (by omega) hFactorialScaleBound
  obtain ⟨ω, hOmegaSpec, hWidthBound, hOmegaBound, hOmegaWitness⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans hSizeBound8, bot_le⟩ μ (m1.trans hConstraint)
    𝒢' rho_inv_mul_rho (fun i => algebraMap K ℂ (a i)) Dg (μ * HeightAtMost2) ⟨K, inferInstance, a, k1_2, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [Special2.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (HeightAtMost2 * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := hFamilyBound i
      rw [p2]; exact (k2 P p1).2 m⟩
  have nn := le_add_pow_of_le_add_mul_pow (M := M) h0 hSizeBound8 (m1.trans hConstraint) (by omega) hOmegaSpec hx
  have hEvalEqZ : StepFiber (siegelBlockMatrices g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), hMul]
  rw [hEvalEqZ] at hWidthBound hOmegaBound hOmegaWitness
  refine ⟨ω, nn, hWidthBound, hOmegaBound, fun W o => ⟨fun c => ?_, (hOmegaWitness W o).2⟩⟩
  obtain ⟨P, theta_mem_projective_cone, y2, hPSpec⟩ := (hOmegaWitness W o).1 (e.symm ∘ c)
  refine ⟨P, theta_mem_projective_cone, y2, fun T t => ?_⟩
  convert hPSpec T t; ext i; simp [d2]
theorem homogeneous_vanishing_proportional {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : NonzeroScalarProportional x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [toFiltration_smul2 (h.map _), z, mul_zero]
theorem level_condition_of_dvd {g M : ℕ} (hM : 0 < M) (hd : level2 g ∣ M) : logT 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((E_le_ack_five _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end MixedShimura2.ProjectiveTransfer
