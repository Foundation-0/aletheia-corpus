/- Reading edition
Combines minimization on a fractional lattice with compatible changes along period matrix
transformations to obtain reduced theta evaluation points at nonzero even levels.
-/

import P.Periods.T.ThetaShiftCompatibleSymmetries
import P.Periods.T.ThetaNormBoundsAndSiegelReduction
import P.Periods.R.ReducedPeriodMatrixQuadraticBounds

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g}

theorem ThetaTransformation2.exists_identity_change : ∃ s : ThetaTransformation2 g M, s.IsBiTotal ∧ s.transformedJetRow = thetaJetEntry M := by
  let s : ThetaTransformation2 g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.transformedJetRow = thetaJetEntry M := by
    funext P r
    simp [ThetaTransformation2.transformedJetRow, s]
  have k (P) : s.AffineCompatible P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, HasBlockDeterminantShape.one2, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem ThetaTransformation2.exists_composite_change (r s : ThetaTransformation2 g M) :
    ∃ u : ThetaTransformation2 g M, ∀ P Q R, r.AffineCompatible P Q → s.AffineCompatible Q R → u.AffineCompatible P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.leftSurj.comp r.leftSurj, s.rightSurj.comp r.rightSurj,
    fun x => by rw [mul_pow, r.hPhasePow, s.hPhasePow, one_mul], fun χ h => s.rowSupportSize _ (r.rowSupportSize χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', hcPrimePos, hdPrimePos, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero hcPrimePos c0, mul_ne_zero hdPrimePos d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, ThetaTransformation2.transformedJetRow, h', ThetaTransformation2.transformedJetRow, ThetaTransformation2.transformedJetRow, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem ThetaTransformation2.IsBiTotal.exists_composite_change {r s : ThetaTransformation2 g M} (hr : r.IsBiTotal) (hs : s.IsBiTotal) :
    ∃ u : ThetaTransformation2 g M, u.IsBiTotal ∧ ∀ P Q R, r.AffineCompatible P Q → s.AffineCompatible Q R → u.AffineCompatible P R := by
  obtain ⟨u, hu⟩ := r.exists_composite_change s
  refine ⟨u, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, hDataZ, e'⟩ := hs.1 Y hY
    exact ⟨Z, hDataZ, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z hDataZ
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_fractional_grid_minimizer {K : ℕ} (h : RationalPairAbove K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, shiftedImaginaryQuadraticForm P (fun i => n i / M) ≤ shiftedImaginaryQuadraticForm P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | shiftedImaginaryQuadraticForm P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * shiftedImaginaryQuadraticForm P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [shiftedImaginaryQuadraticForm, mul_add] at h2
    have hXiAbs : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at hXiAbs
      exact hXiAbs.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : shiftedImaginaryQuadraticForm P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [shiftedImaginaryQuadraticForm, imaginaryQuadForm]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => shiftedImaginaryQuadraticForm P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : shiftedImaginaryQuadraticForm P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem quadratic_weight_translate (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    shiftedImaginaryQuadraticForm (Ω, z + remaining_condition Ω a) x = shiftedImaginaryQuadraticForm (Ω, z) (x + a.1) - shiftedImaginaryQuadraticForm (Ω, z) a.1 := by
  have e (i) : (remaining_condition Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← im_mulVec_complexify]; simp [remaining_condition, hcLe2]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [shiftedImaginaryQuadraticForm, imaginaryQuadForm, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem IsSiegelReduced3.exists_reduced_theta_point (h : IsSiegelReduced3 Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, IsReducedThetaPoint M (Ω, w) ∧ z = w + remaining_condition Ω (scaledShiftPoint M l) := by
  obtain ⟨n, hn⟩ := exists_fractional_grid_minimizer (P := (Ω, z)) h.four_point_height_bound hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ hcLe2 x) i).re
  refine ⟨(-n, fun i => M * m i), z + remaining_condition Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + remaining_condition Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ hcLe2 x) i).re - m i := by
      simp [remaining_condition, hcLe2]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [quadratic_weight_translate h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : scaledShiftPoint M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [scaledShiftPoint, localShiftPoint, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.siegelProof.exists_differential_equiv_rat
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem exists_jet_change_of_forward_steps (hM : M ≠ 0) (h₂ : Even M) (h : CellAssignment Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen ForwardStep Ω W) (z : Fin g → ℂ) :
    ∃ (s : ThetaTransformation2 g M) (w : Fin g → ℂ), s.IsBiTotal ∧ s.AffineCompatible (Ω, z) (W, w) := by
  have hSurj {Z : Matrix (Fin g) (Fin g) ℂ} (k : CellAssignment Z) (w) : ∃ a, remaining_condition Z a = w := by
    obtain ⟨E, hE⟩ := k.exists_differential_equiv_rat
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := ThetaTransformation2.exists_identity_change (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, HasBlockDeterminantShape.one2, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_correspondence
    obtain ⟨s, hs⟩ := T.exists_jet_change_of_forward_steps hM h₂
    have k (Z) (hDataZ : CellAssignment Z) (a) : s.AffineCompatible (Z, remaining_condition Z a) (f Z, remaining_condition (f Z) (T.map a)) :=
      (hf Z hDataZ).2.2.elim fun κ => hs _ _ κ a hDataZ (hf Z hDataZ).1
    have mod : s.IsBiTotal := by
      constructor
      · rintro ⟨Z, v⟩ hDataZ
        obtain ⟨a, rfl⟩ := hSurj (Z := Z) hDataZ v
        exact ⟨_, (hf Z hDataZ).1, k Z hDataZ a⟩
      · rintro ⟨Z, v⟩ hDataZ
        obtain ⟨a, rfl⟩ := hSurj (Z := Z) hDataZ v
        obtain ⟨Y, hY, rfl⟩ := (hf Z hDataZ).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.exists_composite_change mod
    obtain ⟨a, rfl⟩ := hSurj (siegel_of_reflTransGen c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (siegel_of_reflTransGen c h) a)⟩

theorem exists_reduced_theta_point (hM : M ≠ 0) (h₂ : Even M) (h : CellAssignment P.1) :
    ∃ (s : ThetaTransformation2 g M) (Q : ThetaEvaluationPoint g), s.IsBiTotal ∧ IsReducedThetaPoint M Q ∧ s.AffineCompatible P Q := by
  obtain ⟨W, hW, c⟩ := exists_reduced_reachable h
  obtain ⟨r, v, r₁, r₂⟩ := exists_jet_change_of_forward_steps hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.exists_reduced_theta_point hM v
  obtain ⟨s, hs⟩ := exists_shift_transformation (g := g) hM l
  have mod : s.IsBiTotal := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - remaining_condition X.1 (scaledShiftPoint M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + remaining_condition X.1 (scaledShiftPoint M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - remaining_condition X.1 (scaledShiftPoint M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.exists_composite_change mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.siegelProof)⟩

end PeriodLatticeRealization
