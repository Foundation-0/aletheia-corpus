/- Reading edition
Combines bounds for nonlinear compositions and affine transforms of nonsquare quadratic
norms to bound distinct values of absolute size at most N by C N/√log N.
-/

module

public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace SpecialFormValueBounds

theorem exists_pos_den_mul_val_eq_int (Q : BinaryPolynomial2) : ∃ D : ℕ, 0 < D ∧ ∀ z : ℤ × ℤ, ∃ m : ℤ, (D : ℚ) * val Q z = m := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, fun z => ⟨a.num, ?_⟩⟩
    simp only [val, ev, eval_C]
    rw [mul_comm]
    exact Rat.mul_den_eq_num a
  | add p q hp hq =>
    obtain ⟨denomP, hDenomPPos, hp⟩ := hp
    obtain ⟨LocalChartData, hDenomQPos, hq⟩ := hq
    refine ⟨denomP * LocalChartData, Nat.mul_pos hDenomPPos hDenomQPos, fun z => ?_⟩
    obtain ⟨mp, hmp⟩ := hp z
    obtain ⟨numerQ, hNumerQSpec⟩ := hq z
    refine ⟨LocalChartData * mp + denomP * numerQ, ?_⟩
    simp only [val, ev, map_add] at hmp hNumerQSpec ⊢
    push_cast
    linear_combination (LocalChartData : ℚ) * hmp + (denomP : ℚ) * hNumerQSpec
  | mul_X p n hp =>
    obtain ⟨D, hD, hp⟩ := hp
    refine ⟨D, hD, fun z => ?_⟩
    obtain ⟨m, hm⟩ := hp z
    refine ⟨m * ![z.1, z.2] n, ?_⟩
    simp only [val, ev, map_mul, eval_X] at hm ⊢
    fin_cases n <;> simp [← hm] <;> ring

theorem val_aeval_eq_eval_val (Q : BinaryPolynomial2) (P : ℚ[X]) (z : ℤ × ℤ) :
    val (Polynomial.aeval Q P) z = P.eval (val Q z) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℚ) ![(z.1 : ℚ), (z.2 : ℚ)]) Q P
  simp only [Polynomial.coe_aeval_eq_eval] at h
  simp only [val, ev]
  exact h.symm

theorem sqrt_log_scale_bounds (N : ℝ) (hN : 2 ≤ N) : 0 < Real.sqrt (Real.log N) ∧
    1 ≤ N / Real.sqrt (Real.log N) ∧ Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
  have hLogPos8 : 0 < Real.log N := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hLogPos8
  have hle : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : Real.sqrt (Real.log N) ≤ Real.sqrt N := Real.sqrt_le_sqrt hle
  have h2 : Real.sqrt N * Real.sqrt (Real.log N) ≤ N :=
    calc Real.sqrt N * Real.sqrt (Real.log N) ≤ Real.sqrt N * Real.sqrt N :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt (by linarith)
  have h3 : Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
    rw [le_div_iff₀ hs]
    exact h2
  have h4 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  exact ⟨hs, h4.trans h3, h3⟩

theorem rpow_inv_le_one_add_sqrt (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 2 ≤ k) :
    x ^ (1 / (k : ℝ)) ≤ 1 + Real.sqrt x := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by positivity : (0 : ℝ) ≤ 1 / k)
    linarith [Real.sqrt_nonneg x]
  · rw [Real.sqrt_eq_rpow]
    have : x ^ (1 / (k : ℝ)) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (one_div_le_one_div_of_le (by norm_num) hk')
    linarith

theorem eval_top_iterated_derivative (g : ℝ[X]) (t : ℝ) :
    (Polynomial.derivative^[g.natDegree] g).eval t = g.natDegree.factorial * g.leadingCoeff := by
  have h0 : (Polynomial.derivative^[g.natDegree] g).natDegree = 0 := by
    have := Polynomial.natDegree_iterate_derivative g g.natDegree
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rfl

theorem few_values_of_nonlinear_composition (hS : PolyDerivLowerCount) (P : ℚ[X]) (Q : BinaryPolynomial2) (hP : 2 ≤ P.natDegree) :
    sourceLandauFew (Polynomial.aeval Q P) := by
  classical
  obtain ⟨D, hD, hQ⟩ := exists_pos_den_mul_val_eq_int Q
  obtain ⟨C₀, hC₀⟩ := hS P.natDegree (by omega)
  set g : ℝ[X] := (P.map (algebraMap ℚ ℝ)).comp (Polynomial.C ((D : ℝ)⁻¹) * Polynomial.X) with hg
  have hDNeZero11 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hNatDegreeEq : g.natDegree = P.natDegree := by
    rw [hg, Polynomial.natDegree_comp, Polynomial.natDegree_map,
      Polynomial.natDegree_C_mul_X _ (inv_ne_zero hDNeZero11), mul_one]
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hNatDegreeEq
    omega
  set L : ℝ := |(P.natDegree.factorial : ℝ) * g.leadingCoeff| with hL
  have hLPos : 0 < L :=
    abs_pos.mpr (mul_ne_zero (by positivity) (Polynomial.leadingCoeff_ne_zero.mpr hg0))
  have hTopDerivativeEval : ∀ t, (Polynomial.derivative^[P.natDegree] g).eval t =
      P.natDegree.factorial * g.leadingCoeff := by
    intro t
    have := eval_top_iterated_derivative g t
    rwa [hNatDegreeEq] at this
  have hEvalInt : ∀ m : ℤ, g.eval (m : ℝ) = ((P.eval ((m : ℚ) / D) : ℚ) : ℝ) := by
    intro m
    rw [hg, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_map,
      show (D : ℝ)⁻¹ * (m : ℝ) = algebraMap ℚ ℝ ((m : ℚ) / D) by
        rw [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_inv_mul],
      Polynomial.eval₂_at_apply]
    rfl
  refine ⟨max C₀ 0 * (2 + 1 / Real.sqrt L), fun N hN T hT => ?_⟩
  have key : ∀ r ∈ T, ∃ m : ℤ, P.eval ((m : ℚ) / D) = r := by
    intro r hr
    obtain ⟨z, hz⟩ := (hT r hr).1
    obtain ⟨m, hm⟩ := hQ z
    refine ⟨m, ?_⟩
    rw [← hz, val_aeval_eq_eval_val, ← hm]
    congr 1
    field_simp
  choose! μ hμ using key
  have hinj : Set.InjOn μ T := fun r₁ h₁ r₂ h₂ h => by rw [← hμ r₁ h₁, ← hμ r₂ h₂, h]
  have hcard := Finset.card_image_of_injOn hinj
  set U := T.image μ
  set S : ℝ := ∑ n ∈ U, |(n : ℝ)|
  have hU := hC₀ g (-S) S L N U hLPos (by linarith) (fun t _ => by rw [hTopDerivativeEval]) (fun n hn => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle := Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [neg_abs_le ((μ r : ℤ) : ℝ)]
    · linarith [le_abs_self ((μ r : ℤ) : ℝ)]
    · rw [hEvalInt, hμ r hr]
      exact (hT r hr).2)
  obtain ⟨hs, h1, h3⟩ := sqrt_log_scale_bounds N hN
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLPos
  have hA : (N / L) ^ (1 / (P.natDegree : ℝ)) ≤ 1 + Real.sqrt N / Real.sqrt L := by
    rw [← Real.sqrt_div' N hLPos.le]
    exact rpow_inv_le_one_add_sqrt _ (div_nonneg (by linarith) hLPos.le) _ hP
  have hB : Real.sqrt N / Real.sqrt L ≤ (N / Real.sqrt (Real.log N)) / Real.sqrt L :=
    div_le_div_of_nonneg_right h3 hsL.le
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hpos : 0 ≤ 1 + (N / L) ^ (1 / (P.natDegree : ℝ)) :=
    add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg (by linarith) hLPos.le) _)
  calc (T.card : ℝ) = U.card := by exact_mod_cast hcard.symm
    _ ≤ C₀ * (1 + (N / L) ^ (1 / (P.natDegree : ℝ))) := hU
    _ ≤ max C₀ 0 * (1 + (N / L) ^ (1 / (P.natDegree : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C₀ 0 * (2 + Real.sqrt N / Real.sqrt L) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ max C₀ 0 * (2 + 1 / Real.sqrt L) * N / Real.sqrt (Real.log N) := by
        rw [mul_div_assoc, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        have : (2 + 1 / Real.sqrt L) * (N / Real.sqrt (Real.log N)) =
            2 * (N / Real.sqrt (Real.log N)) + (N / Real.sqrt (Real.log N)) / Real.sqrt L := by ring
        rw [this]
        linarith

theorem few_values_of_quadratic_norm (hI : QuadraticNormCharacterExists) (hInertEven : InertEvenCount) (u v : BinaryPolynomial2) (Δ : ℤ) (c e : ℚ)
    (hΔ : ¬ IsSquare Δ) : sourceLandauFew (C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e) := by
  classical
  have hQuadraticValEq : ∀ z, val (C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e) z =
      c * (val u z ^ 2 - Δ * val v z ^ 2) + e := by
    intro z
    simp [val, ev]
  by_cases hc : c = 0
  · refine ⟨1, fun N hN T hT => ?_⟩
    obtain ⟨_, h1, _⟩ := sqrt_log_scale_bounds N hN
    have : T.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      obtain ⟨z, hz⟩ := (hT a ha).1
      obtain ⟨w, hw⟩ := (hT b hb).1
      rw [← hz, ← hw, hQuadraticValEq, hQuadraticValEq, hc]
      ring
    calc (T.card : ℝ) ≤ 1 := by exact_mod_cast this
      _ ≤ 1 * N / Real.sqrt (Real.log N) := by rw [one_mul]; exact h1
  obtain ⟨denomU, hDenomUPos, hu⟩ := exists_pos_den_mul_val_eq_int u
  obtain ⟨denomV, hDenomVPos, hScaledVIntegral⟩ := exists_pos_den_mul_val_eq_int v
  obtain ⟨q, χ, hq, hχ, hnorm⟩ := hI Δ hΔ
  obtain ⟨C₀, hC₀⟩ := hInertEven q χ hq hχ
  have hDenomUCastNeZero : (denomU : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDenomUPos.ne'
  have hDenomVCastNeZero : (denomV : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDenomVPos.ne'
  set D : ℚ := (denomU : ℚ) * denomV with hD
  have hD0 : D ≠ 0 := mul_ne_zero hDenomUCastNeZero hDenomVCastNeZero
  set K : ℝ := max 1 ((1 + |(e : ℝ)|) * (D : ℝ) ^ 2 / |(c : ℝ)|) with hK
  refine ⟨2 + 2 * (max C₀ 0 * K), fun N hN T hT => ?_⟩
  have key : ∀ r ∈ T, ∃ n : ℤ, r = c * n / D ^ 2 + e ∧ (n ≠ 0 → IsInertEvenValuation χ n.natAbs) := by
    intro r hr
    obtain ⟨z, hz⟩ := (hT r hr).1
    obtain ⟨x, hx⟩ := hu z
    obtain ⟨y, hy⟩ := hScaledVIntegral z
    refine ⟨(denomV * x) ^ 2 - Δ * (denomU * y) ^ 2, ?_, fun h => hnorm _ _ h⟩
    rw [← hz, hQuadraticValEq]
    have hu' : val u z = denomV * x / D := by
      rw [hD, ← hx]
      field_simp
    have hv' : val v z = denomU * y / D := by
      rw [hD, ← hy]
      field_simp
    rw [hu', hv']
    push_cast
    field_simp
  choose! ν hν using key
  have hinj : Set.InjOn ν T := fun r₁ h₁ r₂ h₂ h => by rw [(hν r₁ h₁).1, (hν r₂ h₂).1, h]
  set U := T.image ν
  have hTU : T.card = U.card := (Finset.card_image_of_injOn hinj).symm
  set W := U.image Int.natAbs
  have hUW : U.card ≤ 2 * W.card := by
    have hsub : U ⊆ W.image (fun m : ℕ => (m : ℤ)) ∪ W.image (fun m : ℕ => -(m : ℤ)) := by
      intro n hn
      have hm : n.natAbs ∈ W := Finset.mem_image_of_mem _ hn
      rcases Int.natAbs_eq n with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hm, h.symm⟩)
    calc U.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (W.image fun m : ℕ => (m : ℤ)).card + (W.image fun m : ℕ => -(m : ℤ)).card :=
          Finset.card_union_le _ _
      _ ≤ W.card + W.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * W.card := by ring
  set W' := W.filter (· ≠ 0)
  have hWW' : W.card ≤ W'.card + 1 := by
    have hsub : W ⊆ insert 0 W' := by
      intro m hm
      by_cases h0 : m = 0
      · simp [h0]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, h0⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  obtain ⟨hs, h1, _⟩ := sqrt_log_scale_bounds N hN
  have hK1 : 1 ≤ K := le_max_left _ _
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hDNeZero11 : (D : ℝ) ≠ 0 := by exact_mod_cast hD0
  have hbound : ∀ m ∈ W', IsInertEvenValuation χ m ∧ (m : ℝ) ≤ K * N := by
    intro m hm
    obtain ⟨hMMemImage, hm0⟩ := Finset.mem_filter.mp hm
    obtain ⟨n, hNMemImage, rfl⟩ := Finset.mem_image.mp hMMemImage
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hNMemImage
    refine ⟨(hν r hr).2 (fun h => hm0 (by simp [h])), ?_⟩
    have hrR : (r : ℝ) = (c : ℝ) * (ν r : ℝ) / (D : ℝ) ^ 2 + e := by
      have := congrArg (fun x : ℚ => (x : ℝ)) (hν r hr).1
      push_cast at this
      exact this
    have hn : (ν r : ℝ) = ((r : ℝ) - e) * (D : ℝ) ^ 2 / c := by
      rw [hrR]
      field_simp
      ring
    have hrN := (hT r hr).2
    have hAbsSubELe : |(r : ℝ) - e| ≤ N * (1 + |(e : ℝ)|) := by
      have h' : |(r : ℝ) - e| ≤ N + |(e : ℝ)| := by
        rw [abs_le] at hrN ⊢
        constructor <;> linarith [le_abs_self (e : ℝ), neg_abs_le (e : ℝ)]
      nlinarith [abs_nonneg (e : ℝ)]
    rw [Nat.cast_natAbs, Int.cast_abs, hn, abs_div, abs_mul, abs_pow]
    calc |(r : ℝ) - e| * |(D : ℝ)| ^ 2 / |(c : ℝ)|
        ≤ (N * (1 + |(e : ℝ)|)) * |(D : ℝ)| ^ 2 / |(c : ℝ)| := by gcongr
      _ = ((1 + |(e : ℝ)|) * (D : ℝ) ^ 2 / |(c : ℝ)|) * N := by rw [sq_abs]; ring
      _ ≤ K * N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hKN : 2 ≤ K * N := by nlinarith
  have hScaledCardBound := hC₀ (K * N) hKN W' hbound
  have hSqrtLogLe : Real.sqrt (Real.log N) ≤ Real.sqrt (Real.log (K * N)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by nlinarith))
  have hKNNonneg2 : 0 ≤ K * N := by linarith
  have hW' : (W'.card : ℝ) ≤ max C₀ 0 * K * (N / Real.sqrt (Real.log N)) :=
    calc (W'.card : ℝ) ≤ C₀ * (K * N) / Real.sqrt (Real.log (K * N)) := hScaledCardBound
      _ ≤ max C₀ 0 * (K * N) / Real.sqrt (Real.log (K * N)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hKNNonneg2)
            (Real.sqrt_nonneg _)
      _ ≤ max C₀ 0 * (K * N) / Real.sqrt (Real.log N) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) hKNNonneg2) hs hSqrtLogLe
      _ = max C₀ 0 * K * (N / Real.sqrt (Real.log N)) := by ring
  have hCardTLe : (T.card : ℝ) ≤ 2 * ((W'.card : ℝ) + 1) := by
    have : T.card ≤ 2 * (W'.card + 1) := by omega
    exact_mod_cast this
  calc (T.card : ℝ) ≤ 2 * ((W'.card : ℝ) + 1) := hCardTLe
    _ ≤ 2 * (max C₀ 0 * K * (N / Real.sqrt (Real.log N)) + N / Real.sqrt (Real.log N)) := by
        linarith
    _ = (2 + 2 * (max C₀ 0 * K)) * N / Real.sqrt (Real.log N) := by ring

end SpecialFormValueBounds

theorem few_values_of_special_form : DegenerateSparseAssembly := by
  intro hS hI hInertEven f hf
  rcases hf with ⟨P, Q, hP, rfl⟩ | ⟨u, v, Δ, c, e, hΔ, rfl⟩
  · exact SpecialFormValueBounds.few_values_of_nonlinear_composition hS P Q hP
  · exact SpecialFormValueBounds.few_values_of_quadratic_norm hI hInertEven u v Δ c e hΔ

end ArithmeticCore.Deduction2.BinaryValues2
