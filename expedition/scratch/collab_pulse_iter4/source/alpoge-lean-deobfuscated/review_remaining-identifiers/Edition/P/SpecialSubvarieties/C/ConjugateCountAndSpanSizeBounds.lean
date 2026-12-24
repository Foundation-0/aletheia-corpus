/- Reading edition
States and proves uniform bounds. These cover existence of bounded-degree data, Galois
conjugate counts of coordinate ratios at grid points, and integral spanning sizes of Lie
algebra sums, using denominator and relation-lattice estimates.
-/

import P.MixedShimura.E.ExplicitTowerPolynomialBounds
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.M.MonomialCompositionAndThetaModelAssembly
import P.MixedShimura.T.ThetaRatioQuadraticFactors
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace ZilberPink3
open Siegel2 MixedShimura2 NumberField
open GrowthBounds (ScaleAtLeast65536 E le_E)
open MixedShimura2.Special2 (ComplexSubfield IsPlaneNorm coordinateRatio)
def boundedModelExistence : Prop := ∀ g M c 𝒯, MixedShimura2.Good g M c 𝒯 → ∀ (r : ℕ) (𝔲 : MixedShimura2.Sub r) R, ScaleAtLeast65536 R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → SpannedByBounded 𝔲 R → ∃ D : AsympMonotone g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def conjugateCountBound : Prop := ForAllBoundedModels2 6 fun g r M 𝔲 D R => ∀ p ∈ siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, IsPlaneNorm M 𝔲 T ∧
  ∀ (k : ComplexSubfield) [NumberField k], Special2.seq2 M ∈ k → (∀ i, coordinateRatio (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (coordinateRatio (MixedShimura2.co M T) i)) ∧ (Special2.HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T))).ncard ≤ E 9 R
def sizeBoundSupClosure : Prop := ∀ (g r : ℕ) (𝔲 : MixedShimura2.Sub r) R, SpannedByBounded 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsParabolicInfinitesimal A) → SizeAtMost2 𝔩 N →
  SizeAtMost2 (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) (N + R)
theorem layeredSizeAtMost.hundred_le_lam {k g r M R : ℕ} (l : logT k g M) (h : layeredSizeAtMost g r M R) : ScaleAtLeast65536 R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.large_level.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (le_E 95 M).trans h.1⟩
end ZilberPink3

namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2
open GrowthBounds (E ScaleAtLeast65536 Le)
variable {g r : ℕ}
theorem size_at_most_of_integral_span {𝔩 : Lie (g + r)} {N : ℕ} (h : SpannedByBounded 𝔩.toSubmodule N) : SizeAtMost2 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show intToRat (1 : SubFamily (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem integral_span_lie_span (m1 : LieBlockAlgebraStatement) {𝔲 : Sub r} {X : ℕ} (h : SpannedByBounded 𝔲 X) : SpannedByBounded (modular_uniform_below_budget g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (modular_uniform_below_budget g 𝔲).toSubmodule | HasBoundedIntEntries X A}) h
    (lieBlockLinearMap2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, boundedInt_iff_entries.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = toSubmodule2 0 0 0 (intMatrixCast2 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (e3 g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [toSubmodule2, matrixBlock]; done) | exact ⟨B x y, b x y, by simp [toSubmodule2, matrixBlock]⟩
theorem mem_subgroup_of_small_generators {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : SpannedByBounded U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, intMatrixCast2 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * quadratic_schedule_bound (m × n) N) : ℕ)) → z ∈ H) (a) (ha : intMatrixCast2 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * quadratic_schedule_bound (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := exists_nearby_int_matrix_mem h ((baseChangeSubmodule ℝ U).smul_mem 2⁻¹ (to_real_mem_scalar_extension ha))
    generalize Fintype.card (m × n) * quadratic_schedule_bound (m × n) N = K at c dvd_of_hat_eq_zero
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (dvd_of_hat_eq_zero i j)
      rw [show ((2⁻¹ : ℝ) • realMatrix (intMatrixCast2 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [realMatrix]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z hOneLeZ2 fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((intCastLinear ℚ).map_sub a z) (U.sub_mem ha hOneLeZ2)) fun i j => (k i j).2)
def pairQuadraticForm (o : UpperIndex r) : ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ where
  toFun S := pairIndicator o ⬝ᵥ S *ᵥ pairIndicator o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem pair_form_property_one (o : UpperIndex r) : HasBoundedIntegerCoefficients 1 (pairQuadraticForm o) := boundedInt_iff_entries.2 fun i j => by
  have e : pairQuadraticForm o (single i j 1) = pairIndicator o i * pairIndicator o j := by
    change pairIndicator o ⬝ᵥ single i j 1 *ᵥ pairIndicator o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, pairIndicator o j = 0 ∨ pairIndicator o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [pairIndicator, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem card_pairs_le_sq (r : ℕ) : Fintype.card (Special2.weights5 r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem card_option_pairs_le (r : ℕ) : Fintype.card (UpperIndex r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (card_pairs_le_sq r) 1
theorem exists_bounded_relation_generators {𝔲 : Sub r} {R : ℕ} (hB : ScaleAtLeast65536 R) (hr : r ≤ R) (h : SpannedByBounded 𝔲 R) : ∃ (K : ℕ) (t : Set (UpperIndex r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.augmentedCoordinates 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (UpperIndex r → ℚ) → Matrix Unit (UpperIndex r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (UpperIndex r) ℚ) := ⨅ v ∈ C.augmentedCoordinates 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.augmentedCoordinates 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : DefiningMatrices U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.augmentedCoordinates 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, hWitness, rfl⟩
      refine boundedInt_iff_entries.2 fun i o => (hWitness.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, hWitness, rfl⟩
      exact (e v x).trans (hx v hWitness.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • pairQuadraticForm o) S = ∑ o, x () o * C.countable_algebraicClosure_rat S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • pairQuadraticForm o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((pair_form_property_one o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × UpperIndex r) * quadratic_schedule_bound (Unit × UpperIndex r) (quadratic_schedule_bound (Unit × UpperIndex r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.augmentedCoordinates 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × UpperIndex r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (card_option_pairs_le r).trans (GrowthBounds.le_E_one_of_Le hB (((Le.pairSub hr).mul (Le.pairSub hr)).add Le.discriminant_estimates_le_bound))
    have h2 := (dimension_bounds_of_tower hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact GrowthBounds.le_E_succ_of_Le hB (Le.mono (Le.mul Le.discriminant_estimates_le_bound (Le.mul (Le.pairSub h1) (((kernel_bound_explicit_poly _ _ h1).mono (j := 10)).val
      ((kernel_bound_explicit_poly _ _ h1).val (((Le.pairSub h2).mul (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (GrowthBounds.le_E 1 R)))).add Le.discriminant_estimates_le_bound))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((intCastLinear ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (UpperIndex r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => mem_subgroup_of_small_generators (boundedBasis_of_definingEquations q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => UpperIndex r → ℤ) ())) (fun z hOneLeZ2 dvd_of_hat_eq_zero => hH (a := z ()) ⟨(hU _).1 hOneLeZ2, fun o => by
        have := dvd_of_hat_eq_zero () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem den_pair_eval_le {𝔲 : Sub r} {R : ℕ} (hB : ScaleAtLeast65536 R) (hr : r ≤ R) (h : SpannedByBounded 𝔲 R) {s : Finset (Special2.weights5 r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => Special2.pairIndicatorQuadraticValue S.1 m.1) (e : 𝔲) (m : s) (h1 : Special2.pairIndicatorQuadraticValue e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → Special2.pairIndicatorQuadraticValue e.1 m'.1 = 0) (m' : Special2.weights5 r) : (Special2.pairIndicatorQuadraticValue e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (pairQuadraticForm (some a.1.1))
  have q : DefiningMatrices W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => pairQuadraticForm (some a.1.1), by rintro _ ⟨a, rfl⟩; exact pair_form_property_one _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := boundedBasis_of_definingEquations ((definingEquations_of_boundedBasis h).inf2 q)
  obtain ⟨x, x1, hxBounded, hCoordNeZero⟩ : ∃ x ∈ 𝔲 ⊓ W, HasBoundedIntEntries (quadratic_schedule_bound (Fin r × Fin r) (quadratic_schedule_bound (Fin r × Fin r) R + 1)) x ∧ pairQuadraticForm (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (pairQuadraticForm (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (pair_form_property_one (some m.1)).val hxBounded
  obtain ⟨w, -, hwSpec⟩ := (pair_form_property_one (some m')).val hxBounded
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change pairQuadraticForm (some a.1) x = pairQuadraticForm (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← dvd_of_hat_eq_zero, show pairQuadraticForm (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show pairQuadraticForm (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← dvd_of_hat_eq_zero] at hCoordNeZero
  have e2 : Special2.pairIndicatorQuadraticValue e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff hCoordNeZero, hwSpec, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (dimension_bounds_of_tower hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at hOneLeZ2
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 hCoordNeZero)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 hOneLeZ2).trans (GrowthBounds.le_E_succ_of_Le hB (Le.mono ((Le.pairSub h2).mul (Le.mul Le.discriminant_estimates_le_bound (((kernel_bound_explicit_poly _ _ h2).mono (j := 11)).val
      (((kernel_bound_explicit_poly _ _ h2).val (Le.pairSub (GrowthBounds.le_E 1 R))).add Le.discriminant_estimates_le_bound)))))))
theorem kernel_test_bounds_grid (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {M R : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (hB : ScaleAtLeast65536 R) (hg : g ≤ R) (hr : r ≤ R) :
    D.KernelTestBounds (siegelBlockMatrices g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.exists_full_lie_domain G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := inter_parabolic_bounded l.hML2 _ (dimension_bounds_of_tower hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, size_at_most_of_integral_span (generator_bound_mono this (GrowthBounds.up (GrowthBounds.le_E_succ_of_Le hB (pf.val Le.discriminant_estimates_le_bound).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => mem_orbit_hull _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l h) h'
end MixedShimura2.ParabolicLieAlgebraBounds

namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open GrowthBounds (Le)
theorem bounded_model_existence_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) (cl : uniformThetaSelfBound) : ZilberPink3.boundedModelExistence := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM hInput sp
  obtain ⟨K, t, hK', hK, hφ⟩ := ParabolicLieAlgebraBounds.exists_bounded_relation_generators hB hr sp
  classical
  have b := blockSumEmbedding g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := exists_full_lie_domain G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (PreservesUpper g r M →₀ ℕ) := {β | ∀ v ∈ augmentedCoordinates 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (UpperIndex r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [weight_one_eq_degree, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have hCardMulSuccPos : 0 < Fintype.card (UpperIndex r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have hCardMulLe : Fintype.card (UpperIndex r) * (K + 1) ≤ GrowthBounds.E 3 R := GrowthBounds.le_E_succ_of_Le hB (Le.mul (Le.of_le2 (ParabolicLieAlgebraBounds.card_option_pairs_le r)
    (((Le.pairSub (GrowthBounds.le_E_of_le 2 hr)).mul (Le.pairSub (GrowthBounds.le_E_of_le 2 hr))).add Le.discriminant_estimates_le_bound)) ((Le.pairSub hK').add Le.discriminant_estimates_le_bound))
  generalize Fintype.card (UpperIndex r) * (K + 1) = N at dA hCardMulSuccPos hCardMulLe
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ GrowthBounds.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : PreservesUpper g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (GrowthBounds.le_E_succ_of_Le hB (((Le.pairSub hCardMulLe).add Le.discriminant_estimates_le_bound).pow (Le.pairSub (GrowthBounds.up (ZilberPink3.R.card_paired_coord_index_le hB hg' hr hM)))))
  obtain ⟨α, hα, hAlphaCovers⟩ : ∃ α : Fin n → PreservesUpper g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', IsWeightCompatible 𝔲 (α i) (α i') := fun i i' => isWeightCompatible_iff_wt.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : UpperIndex r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => hAlphaCovers (toGeometricPoint3 c fun _ => K + 1) fun v _ => by rw [wt_apply, rowSchedule_lift]
  choose ι hι using fun c (k : PreservesUpper g r M) => hAlphaCovers (toGeometricPoint3 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [wt_apply, map_add, rowSchedule_lift, aggregate_exponents_single, up]
  choose pairing2 hp using fun c i => hAlphaCovers (toGeometricPoint3 c (rowSchedule (α i))) fun v h => by rw [← hα i v h, wt_apply, rowSchedule_lift, wt_apply]
  have hDegreeSmulEq : ∀ c β, β + degree β • α (i₀ c) = toGeometricPoint3 c (rowSchedule β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, aggregate_exponents_single, lift_pi_single]
      conv_lhs => rw [← up k.1]
      simp only [map_add, lift_pi_single, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (UpperIndex r → ℤ)), ∃ (m : ℕ) (d : UpperIndex r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ toGeometricPoint3 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (UpperIndex r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : UpperIndex r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ toGeometricPoint3 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := hAlphaCovers (toGeometricPoint3 c fun o => (K + 1 + a o).toNat) fun v hWitness => by
        rw [wt_apply, rowSchedule_lift, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v hWitness, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', hCoordRelation, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, hCoordRelation]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have hWeightedMonomialNeZero : ∀ {x : PreservesUpper g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, normExponent x (toGeometricPoint3 c d) ≠ 0 := fun h d => by
    rw [monomial_lift_eq_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ siegelBlockMatrices g r, ∀ s : Finset (PreservesUpper g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsWeightCompatible 𝔲 β β') →
      ∃ (γ : PreservesUpper g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : UpperIndex r → ℕ), ∀ o, rowSchedule β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (rowSchedule β₀), fun o => _ - rowSchedule β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (toGeometricPoint3 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (rowSchedule β o : ℤ) - rowSchedule β₀ o) ((hφ _).2 fun v hWitness => by
        have := isWeightCompatible_iff_wt.1 (hs β hβ β₀ hβ₀) v hWitness
        rw [wt_apply, wt_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : toGeometricPoint3 c (rowSchedule β) + toGeometricPoint3 c d₀ + m • α (i₀ c) = toGeometricPoint3 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + toGeometricPoint3 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = toGeometricPoint3 c (rowSchedule β) + toGeometricPoint3 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [hDegreeSmulEq]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨toGeometricPoint3 c d₀ + m • α (i₀ c), degree z₀, monomial_ne_zero_iff.1 (by
      rw [monomial_add3, weighted_monomial_nsmul, h₀]; exact mul_ne_zero (hWeightedMonomialNeZero hc _) (pow_ne_zero _ (hWeightedMonomialNeZero hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right hCardMulSuccPos ?_)
    rw [← degree_linearCombination dg, ← degree_linearCombination dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : UpperIndex r → LayeredIndex g M, ∀ i, (∀ x : PreservesUpper g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → normExponent x (α i) ≠ 0) → i ∈ V, hInput,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, hVRelation⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, hRhoCond, hρ⟩ => ?_, ?_⟩,
    fun π i => hAlphaCovers _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (GrowthBounds.up hCardMulLe)⟩
  · choose c hc using (b.off T hT).2
    exact hWeightedMonomialNeZero hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => normExponent (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 hVRelation i (hc i h)
    have hMonomialEqOfLinearEq : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → normExponent y z = normExponent y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right hCardMulSuccPos (by rw [← degree_linearCombination dg, ← degree_linearCombination dg, e])))) fun T _ => by
          rw [map_sub, eval_monomial_eq_mul, eval_monomial_eq_mul, monomial_comp_eq_linearCombination, monomial_comp_eq_linearCombination, e, sub_self]
      rwa [map_sub, eval_monomial_eq_mul, eval_monomial_eq_mul, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, hApprox43⟩ := hIdentityBlock (Set.range fun o i => (rowSchedule (α i) o : ℚ)) (fun i => y (pairing2 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ hWeightedMonomialNeZero h _) fun p q h => by
        have := hMonomialEqOfLinearEq (∑ i, Finsupp.single (pairing2 c i) (p i)) (∑ i, Finsupp.single (pairing2 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (toGeometricPoint3 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (rowSchedule (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [monomial_finset_sum, monomial_single] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have hYBaseNeZero : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ hWeightedMonomialNeZero h _
    have hCoordNonvanishing : ∀ k, (∀ x : PreservesUpper g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (ex_ne_zero _) (hc _ fun x a a' => by
      rw [hι, monomial_add3, monomial_single, pow_one]; exact mul_ne_zero (hWeightedMonomialNeZero a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      hCoordNonvanishing _ fun x a _ => a u h⟩, fun o => ⟨c o, hCoordNonvanishing _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, eval_bind]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change normExponent _ _ = 0
              rw [h₀, monomial_lift_eq_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := exists_mul_co_eq_smul (M := M) l b1 hT fun o => mul_ne_zero (ex_ne_zero (τ o))
              (hWeightedMonomialNeZero this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← toFiltration_smul2 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change normExponent _ _ = _; rw [hι, monomial_add3, monomial_single, pow_one])
        rw [map_mul, eval_X, eval_bind] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left hYBaseNeZero
    refine ⟨T, hT, projectively_equivalent_trans (proportional_homogeneous_monomials dg par) (projectively_equivalent_symm ⟨y (i₀ c) ^ N, pow_ne_zero _ hYBaseNeZero, funext fun i => ?_⟩)⟩
    have := hMonomialEqOfLinearEq (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (pairing2 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← hDegreeSmulEq, dg])
    simp only [monomial_add3, monomial_single, pow_one, monomial_mapDomain] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, hApprox43]
    refine (monomial_mul_pointwise _ _ _).trans ?_
    rw [monomial_exp_eq_exp_wt, wt_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', IsWeightCompatible 𝔲 β β' → normExponent (co M T') β * normExponent (co M T) β' = normExponent (co M T') β' * normExponent (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := pairSet (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, monomialMap α (co M T') (j i) = ρ ^ e * ∏ i, monomialMap α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (normExponent (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (isWeightCompatible_of_rowSchedule_eq (by simp))
    obtain ⟨w, hw, hApprox43⟩ := hIdentityBlock (augmentedCoordinates 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← monomial_lift_eq_prod]
        rw [div_eq_div_iff (hWeightedMonomialNeZero hc _) (hWeightedMonomialNeZero hc _)]
        exact cr _ _ (isWeightCompatible_iff_wt.2 fun v hWitness => by rw [wt_apply, wt_apply, rowSchedule_lift, rowSchedule_lift, h v hWitness])
    obtain ⟨a, S, m, e2⟩ := exists_rep_of_mem_span hw
    obtain ⟨m', e3⟩ := corner_shift_mem_and_coord l b1 hT (isSymm_of_mem_span2 hInput m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, ex_ne_zero a, funext fun k => by
      rw [e1, Pi.smul_apply, e3, hApprox43, e2, ex_add, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (generated_lie_orbit_eq_grid_translates l hInput hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine projectively_equivalent_trans ?_ (proportional_homogeneous_monomials dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (generated_lie_orbit_eq_grid_translates l hInput hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, ex_ne_zero (complexWeightForm (α (i₀ c)) S), funext fun i =>
      (monomial_translate_eq_exp_mul l b1 hT (isSymm_of_mem_span2 hInput m) (α i)).trans (by rw [gradingOf_eq_of_compatible (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end MixedShimura2.C

namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField
open GrowthBounds (Le)
variable {g r : ℕ}
theorem size_bound_sup_closure_holds (l : auxiliaryForms) : ZilberPink3.sizeBoundSupClosure := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : SubFamily (g + r), FixesLowVectors γ → ∀ A ∈ modular_uniform_below_budget g 𝔲, intToRat γ.1 * A * intToRat γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.hML2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.hOptimalInput g r).1 ℚ).1 _).1 ((l.hOptimalInput g r).2.2.1 γ hγ).1
    have := (((l.hOptimalInput g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [IsInfinitesimallySymplectic])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← rat_matrix_mul, mul_inv_cancel, show intToRat (1 : SubFamily (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [scaledBoxBudget]
  obtain ⟨γ₀, h0, hc⟩ := ParabolicLieAlgebraBounds.size_at_most_of_integral_span (ParabolicLieAlgebraBounds.integral_span_lie_span (g := g) l.hML2 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have hLieProp := le_normalizer_of_parabolic l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (modular_uniform_below_budget g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((modular_uniform_below_budget g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (hLieProp hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (hLieProp hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : modular_uniform_below_budget g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := modular_uniform_below_budget g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem exists_conjugate_count_bound (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯)
    {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {R : ℕ} (hB : GrowthBounds.ScaleAtLeast65536 R) (hr : r ≤ R) (sp : SpannedByBounded 𝔲 R) :
    ∃ n : ℕ, n ≤ GrowthBounds.E 3 R ∧ ∀ p ∈ siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, IsPlaneNorm M 𝔲 T ∧
      ∀ (k : ComplexSubfield) [NumberField k], Special2.seq2 M ∈ k → (∀ i, coordinateRatio (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (coordinateRatio (MixedShimura2.co M T) i)) ∧ (HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T))).ncard ≤ n := by
  classical
  have hu : depth4 𝔲 := D.symm
  have blockSumEmbedding := b.hMLeB2 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := exists_bijective_quadratic_eval hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ baseChangeSubmodule ℂ 𝔲, ∀ m', indexedQuadraticForm2 S (some m') = ∑ m : s, indexedQuadraticForm2 S (some m.1) * pairIndicatorQuadraticValue (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', pairIndicatorQuadraticValue (∑ m : s, pairIndicatorQuadraticValue A m.1 • e m).1 m' = ∑ m : s, pairIndicatorQuadraticValue A m.1 * pairIndicatorQuadraticValue (e m).1 m' := fun m' => by
        simp [pairIndicatorQuadraticValue, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, pairIndicatorQuadraticValue A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, pairIndicatorQuadraticValue (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [quadraticFactor_some_eq]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [indexedQuadraticForm2]
    | add x y _ _ a b => simp only [quadraticFactor_add, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [indexed_quadratic_form_smul, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × weights5 r, (pairIndicatorQuadraticValue (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : UpperIndex r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (GrowthBounds.E 2 R) (r * r) := (Le.pairSub (GrowthBounds.le_E_of_le 2 hr)).mul (Le.pairSub (GrowthBounds.le_E_of_le 2 hr))
  have hQLe : Le 4 (GrowthBounds.E 2 R) q := Le.of_le2 (Finset.prod_le_pow_card _ _ (GrowthBounds.E 2 R) fun x _ =>
    ParabolicLieAlgebraBounds.den_pair_eval_le hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.pairSub le_rfl).pow (Le.of_le2 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (ParabolicLieAlgebraBounds.card_pairs_le_sq r)) (ParabolicLieAlgebraBounds.card_pairs_le_sq r)) (r2.mul r2)))
  refine ⟨Ω.card, GrowthBounds.le_E_succ_of_Le hB (Le.of_le2 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (hQLe.pow (Le.of_le2 (ParabolicLieAlgebraBounds.card_option_pairs_le r) (r2.add Le.discriminant_estimates_le_bound)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (blockSumEmbedding.off p hp).2
  let t : s → ℂ := fun m => Complex.log (MixedShimura2.co M p (none, cc none) / MixedShimura2.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : CoordinateFamily r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ baseChangeSubmodule ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T = _ := fun T h => (((l.hMatrixInput g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have hTranslateMem : p + idempotent_combination_mul g S ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have hPiINeZero : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : MixedShimura2.co M (p + idempotent_combination_mul g S) (none, cc none) ≠ 0 := by
    rw [co_add_grid_corner l b.hB1 M hu hp hS, indexed_quadratic_form_none, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, MixedShimura2.co M (p + idempotent_combination_mul g S) (some m, cc (some m)) = MixedShimura2.co M (p + idempotent_combination_mul g S) (none, cc none) := fun m hm => by
    have : indexedQuadraticForm2 S (some m) = t ⟨m, hm⟩ := by
      have : indexedQuadraticForm2 S (some m) = ∑ a : s, t a * indexedQuadraticForm2 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, indexedQuadraticForm2, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, quadraticFactor_some_eq, show ∀ a : s, pairIndicatorQuadraticValue (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [co_add_grid_corner l b.hB1 M hu hp hS, co_add_grid_corner l b.hB1 M hu hp hS, indexed_quadratic_form_none, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ hPiINeZero,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, hTranslateMem, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := hTranslateMem.1
  generalize p + idempotent_combination_mul g S = T at n0 n1 hk hT ⊢
  have sub : HasBoundedDuplicationModel k (coordinateRatio (MixedShimura2.co M T)) ⊆ (fun ω : UpperIndex r → ℂ => coordinateRatio fun i : PreservesUpper g r M => MixedShimura2.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, hTTransform⟩ := b.hThetaSum g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (hσ _ (by rw [Siegel2.seq2, ex_eq_thetaRoot_pow_four hg.grading_rep.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' hTTransform.2.1).1 (proportional_of_coordinate_ratios_eq (D.discriminant_ne_zero_of_adjoint hT)
      ((ratios_eq_of_galois_translate (gradedTranslate_theta_of_co D hTTransform)).trans (funext fun i => hσ _ (hk i))))
    have e2 := ratios_eq_of_galois_translate hTTransform
    rw [e1, ratios_eq_of_proportional (((blockSumEmbedding.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (co_add_grid_corner l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (indexedQuadraticForm2 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [indexed_quadratic_form_none, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (indexedQuadraticForm2 S' (some m.1) * pairIndicatorQuadraticValue (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [coordinateRatio, n1 _ m.2, indexed_quadratic_form_none, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (pairIndicatorQuadraticValue (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × weights5 r => (pairIndicatorQuadraticValue (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : indexedQuadraticForm2 S' (some m.1) = 2 * n := mul_left_cancel₀ hPiINeZero (by linear_combination hn)
      have d : ((pairIndicatorQuadraticValue (e m).1 m' : ℚ) : ℂ) * (pairIndicatorQuadraticValue (e m).1 m').den = (pairIndicatorQuadraticValue (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (pairIndicatorQuadraticValue (e m).1 m')
      exact ⟨n * w * (pairIndicatorQuadraticValue (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * indexedQuadraticForm2 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (coordinateRatio (MixedShimura2.co M T) i) := (G.f.hFieldTower k.toSubfield (Siegel2.ValuationGaloisDescent.countable_of_algebraic2 _ fun a h => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem conjugate_count_bound_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) : ZilberPink3.conjugateCountBound := fun g M lv r 𝔲 D R hRInput p hp => by
  obtain ⟨hB, -, hr, -⟩ := hRInput.1.hundred_le_lam lv
  obtain ⟨n, n1, h⟩ := exists_conjugate_count_bound G l b (hgZero2 g M lv).good D hB hr hRInput.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (GrowthBounds.up n1)⟩⟩
end MixedShimura2.Special2
