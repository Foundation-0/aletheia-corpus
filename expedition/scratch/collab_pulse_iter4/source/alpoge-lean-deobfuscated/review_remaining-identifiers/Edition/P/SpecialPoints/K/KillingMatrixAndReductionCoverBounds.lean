/- Reading edition
Bounds individual and summed Killing matrix entries, extracts estimates for finite
reduction covers and controls polynomial growth exponents and domain dimensions.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.B.BoundedKillingNormIntegralVectors

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds.B
open PureShimura2 Setup6 EffectiveBounds3 Matrix MvPolynomial
variable {D : Datum2} {R : ℕ}
theorem exists_killing_entry_bound (B : ScaleAtLeast65536 R) (h : Setup6.SizeAtMost2 D R) : ∃ s ≤ A 3 R, ∀ p : Fin D.n × Fin D.n, (killingMatrix2 D.L ℤ p.1 p.2).natAbs ≤ s := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  exact ⟨_, segmentProfile B (standardProductBasis h.1) (segmentProfile B (standardProductBasis h.1) (segmentProfile B (standardProductBasis le_rfl) (standardProductBasis le_rfl))), fun p => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le
    (s _ _ fun a => s _ (R * R) fun b => (abs_mul _ _).trans_le
      ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))⟩
theorem sum_abs_killing_entries_le (B : ScaleAtLeast65536 R) (h : Setup6.SizeAtMost2 D R) : ∑ i, ∑ j, (killingMatrix2 D.L ℤ i j).natAbs ≤ A 5 R := by
  obtain ⟨s, a, b⟩ := exists_killing_entry_bound B h
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ s fun j _ => b (i, j)).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact segmentProfile B (standardProductBasis h.1) (segmentProfile B (standardProductBasis h.1) a)
def reductionChartWitness (D : Datum2) (P : IntGL D.n) (c : ℝ) := rowSchedule fun h : PureShimura2.QuadraticProjectionBound ∧ 0 < c => LinearGroup.EffectiveHeightBounds4.exists_cell_projection_bound (D := D) h.1 P h.2
def reductionChartPairWitness (D : Datum2) (P P' : IntGL D.n) (c : ℝ) := rowSchedule fun h : LinearGroup.IntertwinerEntryBound ∧ 0 < c => h.1 D P P' c h.2
theorem reduce2 (h : boundedReductionFamily D R) : ∃ (c : ℝ) (PP : Finset (IntGL D.n)), (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ P ∈ PP, D.IntegralChangeOfBasis P c (act2 γ y)) ∧
    PP.card ≤ R ∧ (∀ P ∈ PP, reductionChartWitness D P c R) ∧ ∃ C : ℝ, ⌈C⌉₊ ≤ R ∧ ∀ P ∈ PP, ∀ P' ∈ PP, reductionChartPairWitness D P P' c C := by
  obtain ⟨c, PP, ⟨-, a⟩, b, h⟩ := h
  refine ⟨c, PP, a, b, fun P m U y N r o d => ?_, R, (Nat.ceil_natCast R).le, fun P m => (h P m).2⟩
  obtain ⟨v, b, h⟩ := (h P m).1 U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (R * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by norm_cast)
  refine ⟨LinearGroup.EffectiveHeightBounds4.le_of_basis_mem ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem exists_power_bound_le_value_at_two {f : ℕ → ℕ} (a : GeometricPointStabilizers.SpecialPointTorsion.PolynomiallyBounded f) : ∃ c ≤ f 2, ∀ T, f T ≤ (T + 2) ^ c :=
  (exists_shifted_power_bound_of_poly a).imp fun _ h => ⟨h.1, fun T => by exact_mod_cast h.2 T T T.cast_nonneg (by linarith)⟩
theorem sup2 {c : ℕ → ℕ} {n b : ℕ} (h : ∀ e ≤ n, c e ≤ b) : ∃ C ≤ b, ∀ e ≤ n, ∀ x, (x + 2) ^ c e ≤ (x + 2) ^ C :=
  ⟨b, le_rfl, fun e l x => Nat.pow_le_pow_right (by omega) (h e l)⟩
theorem half_period_rank_le_dimension (D : Datum2) : W.domainComplexDimension D ≤ D.n := show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem ackermannBound2 (D : Datum2) : GeometricPointStabilizers.charpolyDegreeSum D ≤ (D.n + 1) * D.n := by
  refine (Finset.sum_le_card_nsmul _ _ D.n fun j m => ?_).trans_eq (by simp)
  have l := Finset.mem_range.1 m
  have h := (charpoly.univ_coeff_isHomogeneous ℚ (Fin D.n) j (D.n - j) (by rw [Fintype.card_fin]; omega)).eval₂ (n := 1) C
    (fun p => PureShimura2.ad D.L (MvPolynomial (Fin D.n) ℚ) (fun i => X i) p.1 p.2) (isHomogeneous_C _) fun p => by
      rw [PureShimura2.ad, Matrix.sum_apply]
      exact .sum _ _ _ fun i _ => (isHomogeneous_X ℚ i).mul (n := 0) (by
        rw [Matrix.map_apply, ← map_intCast (C : ℚ →+* MvPolynomial (Fin D.n) ℚ)]; exact isHomogeneous_C _ _)
  rw [← coe_eval₂Hom, charpoly.univ_coeff_eval₂Hom] at h
  exact h.totalDegree_le.trans (by omega)
end PureShimuraBounds2.EffectiveStabilizerBounds.B
