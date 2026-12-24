/- Reading edition
Studies the reversed evaluation of a bivariate complex polynomial, proves its continuity,
and shows that if roots become unbounded near y0 then the leading coefficient vanishes at
y0.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

open Polynomial

private theorem continuous_reversed_eval (P : ℂ[X][X]) :
    Continuous fun p : ℂ × ℂ =>
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval p.1 * p.2 ^ (P.natDegree - k) :=
  continuous_finsetSum _ fun k _ =>
    ((P.coeff k).continuous.comp continuous_fst).mul (continuous_snd.pow _)

private theorem reversed_eval_at_zero (P : ℂ[X][X]) (y : ℂ) :
    ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * (0 : ℂ) ^ (P.natDegree - k) =
      P.leadingCoeff.eval y := by
  rw [Finset.sum_eq_single P.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
  · intro k hk hkNeDeg
    have hpos : 0 < P.natDegree - k := by
      have := Finset.mem_range.mp hk
      omega
    simp [zero_pow hpos.ne']
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem eval_map_eq_pow_mul_reversed (P : ℂ[X][X]) (y u : ℂ) (hu : u ≠ 0) :
    (P.map (evalRingHom y)).eval u = u ^ P.natDegree *
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k) := by
  rw [eval_map, eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coe_evalRingHom]
  calc (P.coeff k).eval y * u ^ k
      = (P.coeff k).eval y *
          (u ^ k * (u ^ (P.natDegree - k) * u⁻¹ ^ (P.natDegree - k))) := by
        rw [← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
    _ = u ^ P.natDegree * ((P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k)) := by
        rw [← mul_assoc (u ^ k), ← pow_add, Nat.add_sub_cancel' hk']
        ring

theorem leading_coeff_vanishes_of_unbounded_roots : UnboundedRootLeadingCoeffZeroSpec := by
  intro ι _ _ A y₀ h
  by_contra hNonzero
  set P := polyCharPoly A
  have hcont := (continuous_reversed_eval P).continuousAt (x := (y₀, (0 : ℂ)))
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hmem : ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k).eval y₀ * (0 : ℂ) ^ (P.natDegree - k) ∈ ({0}ᶜ : Set ℂ) := by
    rw [reversed_eval_at_zero]
    exact hNonzero
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont (hopen.mem_nhds hmem))
  obtain ⟨u, y, hu, hy, hRootEq⟩ := h δ hδ (2 / δ)
  have hTwoDivPos : 0 < 2 / δ := by positivity
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    linarith
  have hinv : ‖u⁻¹‖ < δ := by
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [norm_inv, inv_lt_comm₀ hpos hδ]
    have : δ⁻¹ < 2 / δ := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.mpr hδ]
    linarith
  have hd : dist (y, u⁻¹) (y₀, (0 : ℂ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    exact ⟨hy, hinv⟩
  have hne' := hball hd
  rw [eval_map_eq_pow_mul_reversed P y u hu0] at hRootEq
  exact hne' ((mul_eq_zero.mp hRootEq).resolve_left (pow_ne_zero _ hu0))

end ArithmeticCore.Roth2.Subspace2
