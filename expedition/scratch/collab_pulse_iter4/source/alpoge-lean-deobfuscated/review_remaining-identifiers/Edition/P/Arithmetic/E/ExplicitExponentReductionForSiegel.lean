/- Reading edition
Derives the Siegel bound by combining uniform Witt vanishing with a model construction and
a conditional estimate for an S-integral coordinate. The proof tracks the places at
infinity through the change of coordinates.
-/

import P.Arithmetic.I.IntegralPointReductionStatements
import P.Arithmetic.U.UniformWittVanishingStatement
import P.Arithmetic.S.ShearedModelCoordinateHeightBounds
import P.Arithmetic.S.ShiftedNormDenominatorDegree
import P.Arithmetic.N.NormDenominatorToPolynomialData
import P.NumberFields.C.CurveInputHeightNonnegativity
import P.Arithmetic.C.ConditionalPlaneHeightConclusion

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Polynomial Module PlaneModel2
open NumberFields (fieldConstant2 one_le_field_constant2)
open D.TranscendenceBasisAlgSize (height_nonneg4)

theorem model_factor_le_delta_pow {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ hCompat8 (2 * δ * (14 * δ ^ 8)) N ^ g) :
    (30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2) ^ 18 * (B + 1) ≤ δ ^ (379 + 41 * g) := by
  have h1 : 30 * (2 * δ * (14 * δ ^ 8)) * N ^ 2 ≤ δ ^ 21 :=
    calc _ ≤ 30 * (2 * δ * (14 * δ ^ 8)) * δ ^ 2 := by gcongr
      _ = 840 * δ ^ 11 := by ring
      _ ≤ δ ^ 10 * δ ^ 11 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 10))
      _ = _ := by ring
  have h2 : hCompat8 (2 * δ * (14 * δ ^ 8)) N ≤ δ ^ 41 :=
    calc _ ≤ 300 * (2 * δ * (14 * δ ^ 8)) ^ 2 * δ ^ 5 := by unfold hCompat8; gcongr
      _ = 235200 * δ ^ 23 := by ring
      _ ≤ δ ^ 18 * δ ^ 23 := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hδ 18))
      _ = _ := by ring
  have h3 : B + 1 ≤ δ * (δ ^ 41) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left h2 g)
    have : 1 ≤ (δ ^ 41) ^ g := Nat.one_le_pow _ _ (by positivity)
    have := Nat.mul_le_mul_right ((δ ^ 41) ^ g) hδ
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h1 18) h3).trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
  congr 1
  omega

theorem height_exponent_le_two_pow {g g' : ℕ} (h : 14 + g = g') : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ g)) ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem height_le_four_mul_sq {c y U T h : ℝ} (hc : 1 ≤ c) (hy : 1 ≤ y) (hU : 0 ≤ U) (hT : T ≤ y * (c * U + 2 * U))
    (hh : h ≤ c * (U + T)) : h ≤ 4 * (c * c * y) * U := by
  have hULeCU : U ≤ c * U := le_mul_of_one_le_left hU hc
  have b1 : c * U ≤ y * (c * U) := le_mul_of_one_le_left (by linarith) hy
  have b2 : T ≤ y * (3 * (c * U)) := hT.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have first_index_card_le_two_pow_T := hh.trans (mul_le_mul_of_nonneg_left (show U + T ≤ 4 * (y * (c * U)) by linarith) (by linarith))
  linarith

open EffectiveDiophantineBounds.sIntegralBoundFromModelEstimates in
theorem height_le_pow_mul_sum {x H f τ m β B κ l g T Y h Λ : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hf : 1 ≤ f) (hτ : f ≤ τ)
    (hm : 0 ≤ m) (hβ : 1 ≤ β) (hB : 0 ≤ B) (hb : β * (B + 1) ≤ x ^ e) (he : 2 + (5 * 200 + 5 * 200 + e) ≤ e')
    (hκ : κ ≤ x) (hl : l ≤ 2 * x ^ 4) (hSizeNonneg2 : 0 ≤ T) (hLambdaDef5 : Λ = (x + 2) ^ 22 * (H + f))
    (hg : g ≤ (14 * x ^ 8 + x + 2) ^ 14 * ((x + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hY : Y ≤ (2 * x ^ 3 + 1) * ((2 * x ^ 3 + 1) * (Λ + 2 + 2 * x ^ 3 * T)) + 1) (hh : h ≤ Y + Λ + 3 + T + κ)
    (hT : T ≤ Λ + 1 ∨ T ≤ β * (B + 1) * (g + l + f + m) + B * τ) : h ≤ x ^ e' * (H + m + τ) := by
  have h1 : 1 ≤ x := le_trans one_le_two hx
  have h0 : 0 ≤ x := le_trans zero_le_one h1
  have hHfNonneg : 0 ≤ H + f - 1 := by linarith only [hH, hf]
  have h4 : 4 ≤ x ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 2)
  have hX : 15 * x ≤ x ^ 5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hx 4)) h0
  have hLambdaNonneg : 0 ≤ Λ := by rw [hLambdaDef5]; positivity
  have hΛ : Λ ≤ (x ^ 5) ^ 20 * (H + f - 1 + 1) := by
    rw [hLambdaDef5, sub_add_cancel, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (show x + 2 ≤ x ^ 2 by nlinarith only [hx]) 22).trans ?_) (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by norm_num)
  have hn3 : 2 * x ^ 3 + 1 ≤ (x ^ 5) ^ 3 := by
    have a1 := pow_le_pow_left₀ (by positivity) hX 3
    have a2 : 1 ≤ x ^ 3 := one_le_pow₀ h1
    rw [mul_pow] at a1
    linarith only [a1, a2]
  have hfin : 4 * ((x ^ 5) ^ 200 * (x ^ 5) ^ 200 * x ^ e) ≤ x ^ e' := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 he)
    rw [pow_add, pow_add, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hy : 1 ≤ x ^ e := one_le_pow₀ h1
  have hX1 : 1 ≤ x ^ 5 := one_le_pow₀ h1
  have hp := coordinate_height_le_pow_two_hundred (κ := κ) (h := h) (by linarith only [hX, hx]) (by positivity) hn3 (by linarith only [hX, hκ, hx])
    hSizeNonneg2 hHfNonneg hLambdaNonneg hΛ (by linarith only [hh, hY])
  have hS := model_cost_le_pow_two_hundred hx hX hHfNonneg hLambdaNonneg hΛ hg hl
  replace hΛ := hΛ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (show 20 ≤ 200 by norm_num))
    (by linarith only [hHfNonneg]))
  have hc : 1 ≤ (x ^ 5) ^ 200 := one_le_pow₀ hX1
  clear hg hY hn3 hLambdaDef5 hl hX hX1 hh
  generalize (x ^ 5) ^ 200 = c at hp hS hΛ hc hfin
  generalize x ^ e = y at hb hy hfin
  have hU : 0 ≤ H + m + τ := by linarith
  have hcU : c * (1 + (H + f - 1)) ≤ c * (H + m + τ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcUNonneg : 0 ≤ c * (H + m + τ) := mul_nonneg (by linarith) hU
  refine (height_le_four_mul_sq (T := T) hc hy hU ?_ (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))).trans
    (mul_le_mul_of_nonneg_right hfin hU)
  rcases hT with hT | hT
  · exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hy)
  · have b1 : B ≤ y := le_trans (by nlinarith only [hβ, hB]) hb
    have b2 := (mul_le_mul_of_nonneg_left (show g + l + f + m ≤ c * (H + m + τ) + (H + m + τ) by linarith)
      (show 0 ≤ β * (B + 1) by positivity)).trans (mul_le_mul_of_nonneg_right hb (by linarith))
    have first_index_card_le_two_pow_T := mul_le_mul b1 (show τ ≤ H + m + τ by linarith) (by linarith) (by linarith)
    linarith

open EffectiveDiophantineBounds.sIntegralBoundFromModelEstimates in
theorem siegel_of_witt_and_model_estimates (hC : uniformWittVanishing) (hSM : boundedShearedPlaneModel) (hW : SIntegralPointHeightBound) : sourceSiegel := by
  intro δ g n K _ _ i G H S hHomogMonic hCurveModel hgn hH P hP hint j
  classical
  obtain ⟨hirr, Ω, _, _, x, y, hx, hxy, hGNonneg, hGenusAux, hRestSpec⟩ := hCurveModel
  obtain ⟨M, C, κ, a₀, hκ, ha₀, hLambdaAux, hCAux, hgen, -, hPeriod⟩ := hSM δ K i G H Ω x y hHomogMonic hH ⟨hirr, hx, hxy, hGNonneg⟩
  have hPoleCount : {v : FunctionFieldPlace Ω | 1 < v.1 C.t}.encard = n := by
    rw [← hRestSpec]
    refine congrArg _ (Set.ext fun v => ?_)
    have hKappaLeOne : v.1 (κ : Ω) ≤ 1 := natCast_mem v.1.integer κ
    have hmul : v.1 y ≤ 1 → v.1 (κ * y) ≤ 1 := fun h => by rw [map_mul]; exact mul_le_one' hKappaLeOne h
    simp only [Set.mem_setOf_eq, ← not_le, ← not_and_or, not_iff_not]
    refine ⟨fun h => ?_, fun h => hCAux ▸ v.1.map_sub_le h.1 (hmul h.2)⟩
    have h1 := place_root_le_one_of_monic i v M.monic hgen.1 h
    rw [map_mul, v.2.2 _ ((map_ne_zero i).2 (by exact_mod_cast ha₀)), one_mul] at h1
    refine ⟨?_, h1⟩
    rw [show x = C.t + κ * y by rw [hCAux]; ring]
    exact v.1.map_add_le h (hmul h1)
  obtain ⟨A, hAs, hASpec⟩ := (adapted_generator_reduction finite_place_bounds_and_integrality local_derivative_estimate (pole_clearing_from_local_derivative local_derivative_estimate) ramified_place_uniformizer_representation iterated_derivative_numerator_bound)
    K δ _ M i Ω C _ hgen
  set f : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hf
  have hfinj : Function.Injective f := i.injective.comp RingOfIntegers.coe_injective
  have hMapNeZero : M.Δ.map f ≠ 0 := (Polynomial.map_ne_zero_iff hfinj).2 M.ne_zero
  have hRamifiedRoot : ∀ v b e, C.Over v b e → 2 ≤ e → b ∈ (M.Δ.map f).roots.toFinset := by
    intro v b e hOver he
    have h0 := (ramified_place_uniformizer_representation K δ _ M i Ω C _ v b e hgen hOver he).1
    simp only [value2, eval₂_C, coe_eval₂RingHom] at h0
    rw [Multiset.mem_toFinset, mem_roots hMapNeZero, IsRoot.def, eval_map]
    exact h0
  have hDeltaDeg : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
  have hRootsCard : (M.Δ.map f).roots.toFinset.card ≤ 2 * δ ^ 3 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le (f := f)).trans hDeltaDeg))
  obtain ⟨hDegree, l, hl, hnorm⟩ := shifted_norm_denominator_bound Ω C g n _ _ hGenusAux hPoleCount hgn hASpec hRamifiedRoot
  have hDegLeDelta : C.coveringDegree ≤ δ := hgen.2.2 ▸ M.degree
  have hδ2 : 2 ≤ δ := hDegree.trans hDegLeDelta
  have hl' : l ≤ 2 * δ ^ 4 := hl.trans ((Nat.mul_le_mul hRootsCard hDegLeDelta).trans_eq (by ring))
  have hnm : 2 * δ ^ 5 + 1 ≤ 14 * δ ^ 8 := by
    have h1 : δ ^ 5 ≤ δ ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨G', correlationForm, hCorrBound, hCorrSpec, hCoeffBound15⟩ := bounded_integral_generator_equation K δ (14 * δ ^ 8) (2 * δ ^ 5 + 1) _ _ M i Ω C _ A hgen hAs hnm hASpec.1
  obtain ⟨hDenomBound, hNumBound, hCoprime, hat⟩ := data_from_norm_denominator_bound K i Ω C _ _ l G' (Nat.one_le_iff_ne_zero.2 (by positivity)) hDegree correlationForm
    hASpec.2.1 hCorrSpec hnorm
  have hRootSize := height_le_of_monic_model_root M.monic M.sized.1 (hPeriod P hP)
  have hCoordHeightLe := coordinate_height_le ha₀ hLambdaAux κ P j
  have hCoeffBound15 := hCoeffBound15 _ _ (hPeriod P hP)
  have ht₀ : ∀ v ∉ S, v.valuation K (P 0 - κ * P 1) ≤ 1 := fun v hvNotMem => by
    refine (v.valuation K).map_sub_le (hint v hvNotMem 0) ?_
    rw [map_mul]
    exact mul_le_one' (natCast_mem (v.valuation K).integer κ) (hint v hvNotMem 1)
  obtain ⟨B, hB, hBSpec⟩ := hC (hCompat8 (2 * δ * (14 * δ ^ 8)) C.coveringDegree) (by
    have : 0 < (2 * δ * (14 * δ ^ 8)) ^ 2 * C.coveringDegree ^ 5 := by positivity
    rw [hCompat8, mul_assoc]
    omega)
  have hfe : 1 ≤ fieldConstant2 K := one_le_field_constant2
  have hft := field_constant_le_source_constant K
  have hT := fun s (hs : G'.eval₂ (MvPolynomial.eval ![1, P 0 - κ * P 1]) s = 0) =>
    hW _ _ l B K _ S s _ _ (mul_nonneg (Nat.cast_nonneg B) (by linarith)) (hBSpec K) hDenomBound hNumBound
      ((hat _ _).symm.trans hs) ht₀
  have hb : base_proof (2 * δ * (14 * δ ^ 8)) C.coveringDegree 1 ^ 18 * ((B : ℝ) + 1) ≤ (δ : ℝ) ^ (379 + 41 * 2 ^ 406) := by
    have := (Nat.cast_le (α := ℝ)).2 (model_factor_le_delta_pow hδ2 hDegLeDelta hB)
    generalize 379 + 41 * 2 ^ 406 = e at this ⊢
    generalize 2 * δ * (14 * δ ^ 8) = a at this ⊢
    simpa [base_proof] using this
  have hb1 : 1 ≤ base_proof (2 * δ * (14 * δ ^ 8)) C.coveringDegree 1 ^ 18 := one_le_pow₀ (by
    have : 1 ≤ 30 * (2 * δ * (14 * δ ^ 8)) * C.coveringDegree ^ 2 * 1 := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold base_proof
    exact_mod_cast this)
  have he : 2 + (5 * 200 + 5 * 200 + (379 + 41 * 2 ^ 406)) ≤ 2 ^ 420 := height_exponent_le_two_pow rfl
  clear hB
  generalize 379 + 41 * 2 ^ 406 = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  generalize base_proof (2 * δ * (14 * δ ^ 8)) C.coveringDegree 1 ^ 18 = β at hb hb1 hT
  push_cast at hCorrBound hRootSize
  refine height_le_pow_mul_sum (by exact_mod_cast hδ2) ((height_nonneg4 _).trans (hH 0)) hfe hft
    (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hb1 (Nat.cast_nonneg B)
    hb he (Nat.cast_le.2 hκ) ?_ (height_nonneg4 _) rfl (hCoprime.trans hCorrBound) hRootSize hCoordHeightLe
    (hCoeffBound15.imp_right fun ⟨s, hs⟩ => hT s hs)
  exact (Real.log_le_sub_one_of_pos (Nat.cast_add_one_pos l)).trans
    ((add_sub_cancel_right _ _).trans_le (by exact_mod_cast hl'))

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
