/- Reading edition
Defines a linear parametrization of matrix triples, shows rational inputs give integral
scaled outputs, and proves bounded rational points are dense enough that homogeneous
polynomial vanishing extends to admissible sets.
-/

import P.SpecialSubvarieties.I.IntegralMatricesAndRationalPoints
import P.SpecialSubvarieties.S.SegmentVanishingForThetaZeroSets

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveVarieties2
open Matrix Complex MvPolynomial Filter Topology
open Siegel2 MixedShimura2 Siegel2.ThetaAndLieBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

def lam {a b c : ℕ} (A : Fin a → MatrixFamily g ℤ) (B : Fin b → IsPowerProductForm g r ℤ) (C : Fin c → ReducedFourVertexData r ℤ) (y : IsPowerProductForm g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • scaledBoxBudget y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, scaledBoxBudget, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, scaledBoxBudget, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → MatrixFamily g ℤ} {β : Fin k₁ → IsPowerProductForm g r ℤ} {μ : Fin k₂ → ReducedFourVertexData r ℤ} {y : IsPowerProductForm g r ℝ} {c : ReducedFourVertexData r ℝ}

theorem integral_of_scaled_lam {N q : ℕ} (hyIntegral4 : IsIntegerMatrix ((q : ℝ) • y)) (c1 : IsIntegerMatrix ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : IsIntegerMatrix ((N : ℝ) • (lam a β μ y x).1) ∧
      IsIntegerMatrix (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ IsIntegerMatrix (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := IsIntegerMatrix.sum2 (fun i => n (.inl i)) a
  have hOneLeZ2 := IsIntegerMatrix.sum2 (fun i => n (.inr (.inl i))) β
  have dvd_of_hat_eq_zero := IsIntegerMatrix.sum2 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • scaledBoxBudget y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at hOneLeZ2 e2
  rw [eq_sub_of_add_eq e2] at dvd_of_hat_eq_zero
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (hyIntegral4.smul (2 * N)).add (hOneLeZ2.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (dvd_of_hat_eq_zero.smul (2 * q))).add (hyIntegral4.scaledBoxBudget hOneLeZ2) using 1
    simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem exists_integral_symplectic_bound (h1 : coefficientNorm2) {N Y : ℕ} {X : ℝ} (hPos13 : (N : ℝ) ≠ 0) {u : MatrixFamily g ℝ} (z : IsIntegerMatrix ((N : ℝ) • u)) (x1 : IsStrictlyPositiveForm 1 u)
    (scaled_C_zero_add_beta_le_C_zero_aux : ∀ i j, |u i j| ≤ X) (mulVec_eq_zero_of_det_ne_zero : (Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : CoordinateFamily g}
    (h : CommutesWithRealPart u τ) : ∃ t : MatrixFamily g ℤ, IsInfinitesimallySymplectic t ∧ ThetaAndLieBounds.RationalSlTwoFrame ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change intMatrixToReal2 t = _ at ht
  refine ⟨t, inf_symplectic_cast_real_iff.1 ?_, ⟨trivial, fun B _ e => commute_of_commute h1 x1 h (smul_right_injective _ hPos13 ?_)⟩, ?_⟩
  · rw [ht, IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.toFamily2, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← toR_intCast2, ← toR_mul7, e, toR_mul7]
  · have b : ∀ i j, |intMatrixToReal2 t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (scaled_C_zero_add_beta_le_C_zero_aux i j) N.cast_nonneg
    have : |(intMatrixToReal2 t * intMatrixToReal2 t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => abs_mul_entry_le_card_mul b b i i).trans_eq (nsmul_eq_mul _ _))).trans mulVec_eq_zero_of_det_ne_zero
    rw [trace_sq_cast_real] at this
    exact_mod_cast this

theorem eval_zero_of_real_vanishing (b1 : hBOne) (P : MvPolynomial (PreservesUpper g r M) ℂ) (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (S : CoordinateFamily r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, point2 τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ siegelBlockMatrices g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (MixedShimura2.co M (point2 τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (MixedShimura2.co M (point2 τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have hAnalyticEval : AnalyticOnNhd ℂ (fun z : ℂ => eval (MixedShimura2.co M (point2 τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => analytic_at_eval_coordinates b1 P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [point2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := hAnalyticEval.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem exists_dense_rational_points (f : ThetaAndLieBounds.Frame) (b1 : hBOne) (hLevelProps : MixedCoordinateStatement) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} {L : MixedShimura2.Sub r}
    {N q Y R : ℕ} {X : ℝ} (hPos13 : (N : ℝ) ≠ 0) (hyIntegral4 : IsIntegerMatrix ((q : ℝ) • y)) (c1 : IsIntegerMatrix ((q : ℝ) • c))
    (d1 : ∀ T, MixedShimura2.IsAdmissibleExtension 𝔩 T → ∃ τ v s, s.IsSymm ∧ (Siegel2.IsAdmissibleExtension 𝔥 τ ∧ v ∈ baseChangeSubmodule ℝ B ∧ s ∈ baseChangeSubmodule ℂ L) ∧
      T = point2 τ (v + y) (s + local_rules (c + (2 : ℝ)⁻¹ • scaledBoxBudget y v)))
    (d2 : ∀ τ v s, s.IsSymm → Siegel2.IsAdmissibleExtension 𝔥 τ ∧ v ∈ baseChangeSubmodule ℝ B ∧ s ∈ baseChangeSubmodule ℂ L →
      MixedShimura2.IsAdmissibleExtension 𝔩 (point2 τ (v + y) (s + local_rules (c + (2 : ℝ)⁻¹ • scaledBoxBudget y v))))
    (a2 : ∀ Y, Y ∈ project2 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ baseChangeSubmodule ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (rho_inv_mul_rho : ∀ Y, Y ∈ baseChangeSubmodule ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (project2 : ∀ x : Fin k₂ → ℝ, local_rules (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (hSymm11 : ∀ S ∈ baseChangeSubmodule ℂ L, S.IsSymm)
    (rel : ∀ x τ, Siegel2.IsAdmissibleExtension 𝔥 τ → CommutesWithRealPart (lam a β μ y x).1 τ → ∃ T, T = point2 τ ((lam a β μ y x).2.1 + y)
      (local_rules (c + (lam a β μ y x).2.2)) ∧ MixedShimura2.IsAdmissibleExtension 𝔩 T ∧ IsTranslationBound ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : Siegel2.IsAdmissibleExtension 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → IsStrictlyPositiveForm 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (coordinateVector2 : ∀ e ≤ R, ∀ P : MvPolynomial (PreservesUpper g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ coordinateZeroLocus M P) → ∀ x ε, IsStrictlyPositiveForm ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ coordinateZeroLocus M P)
    (mulVec_eq_zero_of_det_ne_zero : (Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → CoordinateFamily (g + r),
      (∀ j, MixedShimura2.IsAdmissibleExtension 𝔩 (p j) ∧ IsBoundedRationalPoint (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (PreservesUpper g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (MixedShimura2.co M (p j)) P = 0) → ∀ T, MixedShimura2.IsAdmissibleExtension 𝔩 T → eval (MixedShimura2.co M T) P = 0 := by
  have hExistsT : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (MixedShimura2.IsAdmissibleExtension 𝔩 T ∧ IsBoundedRationalPoint (2 * N * q) Y T) ∧
      IsTranslationBound (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 scaled_C_zero_add_beta_le_C_zero_aux ⊢
    rw [Prod.fst_add, zero_add] at x1 scaled_C_zero_add_beta_le_C_zero_aux
    obtain ⟨z0, hOneLeZ2, dvd_of_hat_eq_zero⟩ := integral_of_scaled_lam (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) hyIntegral4 c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ hPos13]; push_cast; rfl)
    obtain ⟨τ, hTauSpec, hTauBound2⟩ := exists_commuting_point_in_orbit f.hOneLeL4 f.polyBounds f.hRangeBound9 f.hSizeBound43 f.hLarge5 f.hEnergy4 ((f.hFrameSpec2 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨hTauSpec.1, t1.2.1, sub_add_cancel (hcLe2 τ) (hcLe2 τ₁) ▸ add_mem hTauSpec.2 t1.2.2⟩ hTauBound2
    have hFirstLe5 := r2.2.1
    rw [Prod.fst_add, zero_add] at hFirstLe5
    exact ⟨T, ⟨r1, r2.1, exists_integral_symplectic_bound f.hOneLeL4 hPos13 z0 x1 scaled_C_zero_add_beta_le_C_zero_aux mulVec_eq_zero_of_det_ne_zero hFirstLe5, by rw [r2.2.2.1]; exact hOneLeZ2, _, r2.2.2.2, dvd_of_hat_eq_zero⟩, r2⟩
  choose p p1 p2 using hExistsT
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨scaled_C_zero_add_beta_le_C_zero_aux, rfl⟩ := (e2 _).1 h2
  obtain ⟨preimage, rfl⟩ := (rho_inv_mul_rho _).1 h3
  have hTauBound3 := positive_margin_of_entry_bound f.hOneLeL4 h1.1 (fun i j => J_mul_hodgeMetric τ ▸ (abs_J_mul_entry_le (abs_entry_le_trace_of_posSemidef ((f.hOneLeL4 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine eval_zero_of_real_vanishing b1 P _ _ _ _ (fun x => (d2 τ _ _ (hSymm11 _ ((rho_inv_mul_rho _).2 ⟨_, rfl⟩)) ⟨h1, h2, (rho_inv_mul_rho _).2 ⟨_, rfl⟩⟩).1) fun idx => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim scaled_C_zero_add_beta_le_C_zero_aux idx) := ⟨_, rfl⟩
  have hFstEq : (lam a β μ y x).1 = hcLe2 τ := hx ▸ e1
  obtain ⟨T, hTSpec, -, r2⟩ := rel x τ h1 (by rw [hFstEq]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, hEps⟩ : ∃ ε, IsStrictlyPositiveForm ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, hFstEq]; exact hTauBound3⟩
  have hShiftEq : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have hApprox := coordinateVector2 _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [hShiftEq] at hApprox
  obtain ⟨T', hFirstLe5, hTEq⟩ := hApprox hEps
  have hTransEq := (IsTranslationBound.eq f.hOneLeL4 hLevelProps hEps r2 hFirstLe5).trans hTSpec
  subst hTransEq hx
  refine Eq.trans (congrArg (fun S => eval (MixedShimura2.co M (point2 τ _ S)) P) ?_) hTEq
  rw [← project2, local_rules, local_rules, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem lam_fst {a b c : ℕ} (A : Fin a → MatrixFamily g ℤ) (B : Fin b → IsPowerProductForm g r ℤ) (C : Fin c → ReducedFourVertexData r ℤ) (y : IsPowerProductForm g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem nondeg_mono_eps {t : MatrixFamily g ℝ} {ε δ : ℝ} (h : IsStrictlyPositiveForm ε t) (h0 : 0 < δ) (e : δ ≤ ε) : IsStrictlyPositiveForm δ t := by
  simpa using IsStrictlyPositiveForm.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [IsInfinitesimallySymplectic]) (by simp) (by simpa using e)

variable (f : ThetaAndLieBounds.Frame) (b1 : hBOne) (hTowerInput : GrowthBounds.AnalyticCurveSelection) (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (cn : CountingToAnalyticCurve)
include f b1 hTowerInput G l cn

theorem mem_zeroSet_of_grid {R : ℕ} (lv : logT 6 g M) (hGrowth35 : layeredSizeAtMost g r M R) (A : GrowthBounds.Good g M R) {𝒯}
    (b : ThetaFamilyStructure g r M 𝒯) {P : MvPolynomial (PreservesUpper g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → IsStrictlyPositiveForm 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : GrowthBounds.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ coordinateZeroLocus M P) {y ε} (hy : IsStrictlyPositiveForm ε (w + Λ y).1) :
    w + Λ y ∈ coordinateZeroLocus M P := by
  classical
  have k := ResidueVector (Z := {x | w + Λ x ∈ coordinateZeroLocus M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 scaled_C_zero_add_beta_le_C_zero_aux H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact segment_subset_zero_locus_of_grid f b1 hTowerInput G l cn lv hGrowth35 A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using segment_in_zero_set_of_local f l.hSymmetricInput b1 hTowerInput (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (nondeg_mono_eps (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (nondeg_mono_eps hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem vanishing_on_admissible_of_sample_vanishing {R : ℕ} (lv : logT 6 g M) (hGrowth35 : layeredSizeAtMost g r M R) (A : GrowthBounds.Good g M R) {𝒯} (blockSumEmbedding : ThetaFamilyStructure g r M 𝒯)
    {𝔩 liePrime : Lie (g + r)} {q : ℕ} {v₀ : IsPowerProductForm g r ℤ} {s₀ : ReducedFourVertexData r ℤ} (q0 : 0 < q) (cartanForm_map_one : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (powAct : HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) liePrime 𝔩) (w : lowerRightBlock2 g r ∈ liePrime)
    (n0 : SpannedByBounded (baseBlockLieSubalgebra liePrime).toSubmodule R) (n1 : SpannedByBounded (weight_polynomial_matrix_bound liePrime) R) (neg_one_zpow_mul_self3 : SpannedByBounded (two_pow_mono liePrime) R) {T₁} (h : MixedShimura2.IsAdmissibleExtension 𝔩 T₁)
    (hx : ∀ i j, |hcLe2 (tau2 T₁) i j| ≤ R) : ∃ n q', n ≤ GrowthBounds.E 17 R ∧ 0 < q' ∧ q' ≤ GrowthBounds.E 17 R ∧ ∃ p : Fin n → CoordinateFamily (g + r),
      (∀ j, MixedShimura2.IsAdmissibleExtension 𝔩 (p j) ∧ IsBoundedRationalPoint q' (GrowthBounds.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (PreservesUpper g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (MixedShimura2.co M (p j)) P = 0) → ∀ T, MixedShimura2.IsAdmissibleExtension 𝔩 T → eval (MixedShimura2.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth A
  have hr := (Nat.le_add_left r g).trans hGrowth35.2
  have hLevelProps := l.hSymmetricInput
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨routeData, d1, d2⟩ := admissible_set_parametrization f l sc powAct w h
  have hOneLeQ : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have hScaledInt : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → IsIntegerMatrix ((q : ℝ) • realMatrix ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |realMatrix ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v hvBound => ⟨⟨v, by ext; simp [realMatrix, q0.ne']⟩, fun i j => by
    simpa [realMatrix] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hOneLeQ)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast hvBound i j)⟩
  obtain ⟨hyIntegral4, y2⟩ := hScaledInt v₀ hv₀
  obtain ⟨c1, c2⟩ := hScaledInt s₀ hs₀
  replace sc : (realMatrix _).IsSymm := sc.map _
  generalize realMatrix ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, realMatrix ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, hk0, a, a1, a2⟩ := exists_bounded_integer_spanning_family n0
  obtain ⟨k₁, hk1, β, e1, e2⟩ := exists_bounded_integer_spanning_family n1
  obtain ⟨k₂, hk2, μ, m1, rho_inv_mul_rho⟩ := exists_bounded_integer_spanning_family neg_one_zpow_mul_self3
  replace a2 : ∀ Y, Y ∈ project2 (baseBlockLieSubalgebra liePrime) ↔ _ := a2 ℝ
  have project2 : ∀ x : Fin k₂ → ℝ, local_rules (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [local_rules, Matrix.sum_apply]
  have hSymm11 : ∀ S ∈ baseChangeSubmodule ℂ (two_pow_mono liePrime), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (routeData S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, Siegel2.IsAdmissibleExtension (baseBlockLieSubalgebra liePrime) τ → CommutesWithRealPart (lam a β μ y x).1 τ → ∃ T, T = point2 τ ((lam a β μ y x).2.1 + y)
      (local_rules (c + (lam a β μ y x).2.2)) ∧ MixedShimura2.IsAdmissibleExtension 𝔩 T ∧ IsTranslationBound ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (rho_inv_mul_rho ℂ _).2 ⟨_, (project2 fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (hSymm11 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [local_rules, local_rules, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, hTagCapacity, hFirstCardLe, hCostLe, -⟩ := (hLevelProps g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (local_rules (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (hSymm11 _ m)) (IsSymm.smul
        ((l.hML2 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [hTagCapacity, Prod.fst_add, zero_add], hFirstCardLe.trans (add_comm _ _), hCostLe⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, Siegel2.IsAdmissibleExtension (baseBlockLieSubalgebra liePrime) τ ∧ ∀ i j, |hcLe2 τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : IsPowerProductForm g r ℝ) s, tau2 (point2 τ v s) = τ := fun v s => by ext; simp [tau2, point2]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at hk0 hk1 hk2
  have hRLe := le_refl R
  replace hk0 := hk0.trans (GrowthBounds.le_E_one_of_Le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  replace hk1 := hk1.trans (GrowthBounds.le_E_one_of_Le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  replace hk2 := hk2.trans (GrowthBounds.le_E_one_of_Le hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  have io := GrowthBounds.hMeetEstimate hR hκ
  have hTowerOne := GrowthBounds.le_E 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (SymplecticIndex g) * R + 1 ∧
      K = (1 + Fintype.card (SymplecticIndex g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have hJEntryLe : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → IsStrictlyPositiveForm 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ GrowthBounds.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ GrowthBounds.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ GrowthBounds.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := abs_sum_mul_le_card_mul (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have hBetaImg := abs_sum_mul_le_card_mul (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have hMuImg := abs_sum_mul_le_card_mul (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • hcLe2 τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((lam_fst a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have hKPos : 0 < K := by rw [K2]; positivity
    have hTauBound := positive_margin_of_entry_bound f.hOneLeL4 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 hBetaImg hMuImg K2
    refine ⟨e ▸ IsStrictlyPositiveForm.add (by simpa [K2, K0.ne'] using hTauBound.conv hTauBound hKPos.le le_rfl (by simpa using hKPos)) one_pos
      (symplectic_of_mem_realSpan t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by rw [K2, K1]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (hBetaImg i j))).trans (GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (hMuImg i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (abs_mul_entry_le_card_mul (abs_mul_entry_le_card_mul (A := transpose _) (fun i k => hBetaImg k i) hJEntryLe) y2 i j)
          (abs_mul_entry_le_card_mul (abs_mul_entry_le_card_mul (A := yᵀ) (fun i k => y2 k i) hJEntryLe) hBetaImg i j))) (abs_nonneg _))))))).trans
        (GrowthBounds.real_le_E_succ_of_abs_le (k := 1) hR (by repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))
  clear_value x₀
  clear K2 K1 K0 hξ hx hScaledInt
  obtain ⟨Q, hQLower, hQUpper⟩ : ∃ Q, GrowthBounds.E 14 (GrowthBounds.E 2 R) ≤ Q ∧ Q ≤ GrowthBounds.E 16 R := ⟨_, le_rfl, (GrowthBounds.E_comp 14 2 R).le⟩
  have hQSqPos : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono hQLower)).ne'
  have hTowerTwo := GrowthBounds.le_E 2 R
  have coordinateVector2 := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => mem_zeroSet_of_grid f b1 hTowerInput G l cn lv
    ⟨hGrowth35.1.trans hTowerTwo, hGrowth35.2.trans hTowerTwo⟩ (A.mono hTowerTwo) blockSumEmbedding hP (he.trans hTowerTwo) w₀ _ box hQLower h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ GrowthBounds.E 17 R := GrowthBounds.le_E_succ_of_Le (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := GrowthBounds.up (k := 16) hk0; have := GrowthBounds.up (k := 16) hk1; have := GrowthBounds.up (k := 16) hk2; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  have s2 : 2 * (Q * Q) * q ≤ GrowthBounds.E 17 R := GrowthBounds.le_E_succ_of_Le (k := 16) hR (by have := GrowthBounds.le_E_of_le 16 cartanForm_map_one; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  have mulVec_eq_zero_of_det_ne_zero : (Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * ((Q * Q : ℕ) * GrowthBounds.E 2 R * ((Q * Q : ℕ) * GrowthBounds.E 2 R))) : ℝ) ≤
    GrowthBounds.E 17 R := GrowthBounds.real_le_E_succ_of_abs_le (k := 16) hR (by have := GrowthBounds.up (k := 16) io; have := GrowthBounds.up (k := 16) (le_refl (GrowthBounds.E 2 R)); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos hQSqPos) q0, s2, exists_dense_rational_points f b1 hLevelProps (Nat.cast_ne_zero.2 hQSqPos.ne') hyIntegral4 c1 d1 d2 a2 (e2 ℝ)
    (rho_inv_mul_rho ℂ) project2 hSymm11 rel t1 hw box coordinateVector2 mulVec_eq_zero_of_det_ne_zero⟩

end ZilberPink3.ProjectiveVarieties2
