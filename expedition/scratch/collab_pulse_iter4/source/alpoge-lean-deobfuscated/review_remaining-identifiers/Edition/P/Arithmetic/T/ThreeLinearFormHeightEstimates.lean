/- Reading edition
Selects maximal finite orders and minimal infinite absolute values among three linear
forms to bound their combined contribution using height and logarithmic radical.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.Arithmetic.N.NumberFieldOrderAndHeightIdentities
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.One
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain
open ArithmeticCore.Flat.ExplicitAbc.LocalPlaceBounds (total_nonneg min_prime_multiplicity_le_add prime_multiplicity_neg sum_multiplicity_mass_eq_log_absNorm sum_order_mass_eq_log_abs_norm log_abs_norm_eq_sum_mult_mul_log
  infinite_place_le_house10 infinite_place_add_le2 infinite_place_sub_le3)

namespace LocalPlaceBounds
variable {F : Type} [Field F] [NumberField F]

def maxOrderIndex (o : Fin 3 → ℕ) : Fin 3 :=
  if o 1 ≤ o 0 then (if o 2 ≤ o 0 then 0 else 2) else (if o 2 ≤ o 1 then 1 else 2)

def minValueIndex (V : Fin 3 → ℝ) : Fin 3 :=
  if V 0 ≤ V 1 then (if V 0 ≤ V 2 then 0 else 2) else (if V 1 ≤ V 2 then 1 else 2)

theorem max_order_index_spec (o : Fin 3 → ℕ) : o (maxOrderIndex o) = max (o 0) (max (o 1) (o 2)) := by
  unfold maxOrderIndex
  split_ifs <;> omega

theorem joined_rays_zero {R : Type} [CommRing R] (a b : R) : joinedRays 0 a b = b := by simp [joinedRays, periodSlopes]

theorem linear_form_one_eq_sub {R : Type} [CommRing R] (a b : R) : joinedRays 1 a b = b - a := by simp [joinedRays, periodSlopes]

theorem joined_rays_two {R : Type} [CommRing R] (a b : R) : joinedRays 2 a b = b + a := by simp [joinedRays, periodSlopes]

theorem prime_multiplicity_mul (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeMultiplicity2 v (x * y) = primeMultiplicity2 v x + primeMultiplicity2 v y := by
  unfold primeMultiplicity2
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  rw [Ideal.span_singleton_mul_span_singleton]
  exact FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top)
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy)

theorem coe_ring_of_integers_two : ((2 : 𝓞 F) : F) = 2 := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat]

theorem place_two (w : InfinitePlace F) : w (2 : F) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

theorem three_log_le_of_product_bound {P A B θ : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B) (h1 : P ≤ 2 * Real.exp θ)
    (h2 : P * P ≤ 8 * (A * B)) : 3 * Real.log P ≤ Real.log A + Real.log B + θ + 4 := by
  have e1 : Real.log (2 * Real.exp θ) = Real.log 2 + θ := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos θ).ne', Real.log_exp]
  have e2 : Real.log (8 * (A * B)) = 3 * Real.log 2 + (Real.log A + Real.log B) := by
    rw [Real.log_mul (by norm_num) (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLogSq : Real.log (P * P) = 2 * Real.log P := by rw [Real.log_mul hP.ne' hP.ne']; ring
  have l1 := Real.log_le_log hP h1
  have routing_lower_bound := Real.log_le_log (mul_pos hP hP) h2
  have h := Real.log_two_lt_d9
  rw [e1] at l1
  rw [e2, hLogSq] at routing_lower_bound
  linarith

theorem mul_self_le_eight_mul_of_bounds {P A B : ℝ} (hP : 0 ≤ P) (hA : P ≤ 3 * A) (hB : P ≤ 2 * B) : P * P ≤ 8 * (A * B) := by
  have hANonneg : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h := mul_le_mul hA hB hP (by linarith)
  have e : 3 * A * (2 * B) = 6 * (A * B) := by ring
  nlinarith [mul_nonneg hANonneg hB0]

theorem three_form_log_bounds (V : Fin 3 → ℝ) (θ : ℝ) (hV : ∀ i, 0 < V i) (h0 : 2 * V 0 ≤ V 1 + V 2)
    (h1 : V 1 ≤ 2 * V 0 + V 2) (h2 : V 2 ≤ 2 * V 0 + V 1) (hθ : ∀ i, V i ≤ Real.exp θ) :
    3 * Real.log (max (V 1) (2 * V 0)) ≤
      Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (minValueIndex V))) + 4 ∧
    Real.log (V 0) + Real.log (V 1) + Real.log (V 2) + (θ - Real.log (V (minValueIndex V))) ≤ 3 * θ := by
  have hl : ∀ i, Real.log (V i) ≤ θ := fun i => (Real.log_le_iff_le_exp (hV i)).2 (hθ i)
  have hP : 0 < max (V 1) (2 * V 0) := lt_max_of_lt_left (hV 1)
  have e0 := hθ 0
  have e1 := hθ 1
  have hE := Real.exp_pos θ
  have hPe : max (V 1) (2 * V 0) ≤ 2 * Real.exp θ := max_le (by linarith) (by linarith)
  have l0 := hl 0
  have l1 := hl 1
  have routing_lower_bound := hl 2
  have p0 := hV 0
  have p1 := hV 1
  have p2 := hV 2
  unfold minValueIndex
  split_ifs with c1 c2 hCond20 <;> (try push_neg at *) <;>
    first
    | (have k := three_log_le_of_product_bound hP p2 p1 hPe (mul_self_le_eight_mul_of_bounds hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := three_log_le_of_product_bound hP p0 p1 hPe (mul_self_le_eight_mul_of_bounds hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)
    | (have k := three_log_le_of_product_bound hP p2 p0 hPe (mul_self_le_eight_mul_of_bounds hP.le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith)))
       constructor <;> linarith)

end LocalPlaceBounds

open LocalPlaceBounds in
theorem number_field_order_height_formulas : LocalPlaceBounds := by
  classical
  intro F _ _ x Δ θ a b hB
  obtain ⟨hx2, hl⟩ := hB.eq
  have hb : b ≠ 0 := by simpa [joined_rays_zero] using hl 0
  have hp : b - a ≠ 0 := by simpa [linear_form_one_eq_sub] using hl 1
  have hc : b + a ≠ 0 := by simpa [joined_rays_two] using hl 2
  have h2 : (2 : 𝓞 F) ≠ 0 := two_ne_zero
  have hq : (2 * b : 𝓞 F) ≠ 0 := mul_ne_zero h2 hb
  have hTwoBNeZero : ((2 * b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hq
  have hx : x = ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
    rw [eq_div_iff hTwoBNeZero, ← hx2]
    push_cast [coe_ring_of_integers_two]
    ring
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hz : 2 * b * (b - a) * (b + a) ≠ 0 := mul_ne_zero (mul_ne_zero hq hp) hc
  have hI : Ideal.span {2 * b * (b - a) * (b + a)} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨T, hSupport⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      ∀ v, v ∈ T ↔ 2 * b * (b - a) * (b + a) ∈ v.asIdeal :=
    ⟨(Ideal.finite_factors hI).toFinset, fun v => by
      rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
  have hTwoSupport : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∈ v.asIdeal → v ∈ T := fun v h =>
    (hSupport v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)))
  have hTwoBSupport : ∀ v : HeightOneSpectrum (𝓞 F), 2 * b ∈ v.asIdeal → v ∈ T := fun v h =>
    (hSupport v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hBSupport : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ T := fun v h =>
    hTwoBSupport v (Ideal.mul_mem_left _ _ h)
  have hSubSupport : ∀ v : HeightOneSpectrum (𝓞 F), b - a ∈ v.asIdeal → v ∈ T := fun v h =>
    (hSupport v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hAddSupport : ∀ v : HeightOneSpectrum (𝓞 F), b + a ∈ v.asIdeal → v ∈ T := fun v h =>
    (hSupport v).2 (Ideal.mul_mem_left _ _ h)
  have hUnitCrit : ∀ z : 𝓞 F, z ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ T) →
      ∑ v ∈ T, (primeMultiplicity2 v z : ℝ) * mass2 v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) :=
    fun z hz hSupp => (sum_order_mass_eq_log_abs_norm hz T hSupp).trans (log_abs_norm_eq_sum_mult_mul_log hz)
  have hBSum2 := hUnitCrit b hb hBSupport
  have hSubSum := hUnitCrit (b - a) hp hSubSupport
  have hAddSum := hUnitCrit (b + a) hc hAddSupport
  have hTwoSum : ∑ v ∈ T, (primeMultiplicity2 v (2 : 𝓞 F) : ℝ) * mass2 v = d * Real.log 2 := by
    rw [hUnitCrit 2 h2 hTwoSupport, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [coe_ring_of_integers_two, place_two]
  have hwq : ∀ w : InfinitePlace F, w ((2 * b : 𝓞 F) : F) = 2 * w ((b : 𝓞 F) : F) := fun w => by
    rw [show ((2 * b : 𝓞 F) : F) = 2 * ((b : 𝓞 F) : F) by push_cast [coe_ring_of_integers_two]; ring, map_mul, place_two]
  have hpos : ∀ (w : InfinitePlace F) (z : 𝓞 F), z ≠ 0 → 0 < w (z : F) := fun w z hz =>
    w.pos_iff.mpr (by exact_mod_cast hz)
  have HH : d * StatementData.ht (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) +
      Real.log (Ideal.absNorm (Ideal.span {b - a, 2 * b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F))) := by
    have hFData := ArithmeticCore.F.height_norm_formula F (b - a) (2 * b) hq
    unfold ArithmeticCore.F.logNorm2 at hFData
    rw [log_abs_norm_eq_sum_mult_mul_log hq] at hFData
    rw [hFData, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : max 1 (w (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F))) =
        max (w ((b - a : 𝓞 F) : F)) (w ((2 * b : 𝓞 F) : F)) / w ((2 * b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpos w _ hq).le, div_self (hpos w _ hq).ne', max_comm]
    rw [← mul_add, e, Real.log_div (lt_max_of_lt_right (hpos w _ hq)).ne' (hpos w _ hq).ne', hwq]
    ring
  have hSpanNeBot : Ideal.span {b - a, 2 * b} ≠ ⊥ := by
    intro h
    have hm : 2 * b ∈ Ideal.span {b - a, 2 * b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hq hm
  have hFinite := sum_multiplicity_mass_eq_log_absNorm hSpanNeBot T
    (fun v hWitness => hTwoBSupport v ((Ideal.dvd_iff_le.mp hWitness) (Ideal.subset_span (by simp))))
  have hMultMin : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {b - a, 2 * b}) = min (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (2 * b)) := by
    intro v
    have h1 : Ideal.span {b - a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h3 : Ideal.span {2 * b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h3]
    rfl
  simp only [hMultMin] at hFinite
  have hvx : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = v.intValuation (b - a) / v.intValuation (2 * b) ∧
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) =
        v.intValuation (b + a) / v.intValuation (2 * b) := by
    intro v
    have e : ((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1 = ((-(b + a) : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) := by
      rw [div_sub_one hTwoBNeZero]
      congr 1
      push_cast [coe_ring_of_integers_two]
      ring
    rw [e, map_div₀, map_div₀]
    refine ⟨?_, ?_⟩ <;>
      simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
  have hValNe : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ T := by
    intro v hWitness
    by_contra hVZero
    have h := mt (hSupport v).2 hVZero
    have h3 : b + a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h1 : b - a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h0 : 2 * b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h0 h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    rw [e1, e2, h0, h1, h3, div_one] at hWitness
    simp at hWitness
  have hunit : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) = 1 →
      v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) = 1 →
      primeMultiplicity2 v (b - a) = primeMultiplicity2 v (2 * b) ∧ primeMultiplicity2 v (b + a) = primeMultiplicity2 v (2 * b) := by
    intro v h1 h3
    obtain ⟨e1, e2⟩ := hvx v
    have hqv : v.intValuation (2 * b) ≠ 0 := v.intValuation_ne_zero _ hq
    rw [e1, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hp,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h1
    rw [e2, div_eq_one_iff_eq hqv, v.intValuation_eq_exp_neg_multiplicity hc,
      v.intValuation_eq_exp_neg_multiplicity hq, WithZero.exp_inj] at h3
    unfold primeMultiplicity2
    omega
  have hValMax : ∀ v : HeightOneSpectrum (𝓞 F),
      primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) = max (primeMultiplicity2 v b) (max (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (b + a))) ∧
      primeMultiplicity2 v (2 * b) = primeMultiplicity2 v 2 + primeMultiplicity2 v b ∧
      min (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (b + a)) ≤ primeMultiplicity2 v (2 * b) ∧
      min (primeMultiplicity2 v (2 * b)) (primeMultiplicity2 v (b - a)) ≤ primeMultiplicity2 v (b + a) ∧
      min (primeMultiplicity2 v (2 * b)) (primeMultiplicity2 v (b + a)) ≤ primeMultiplicity2 v (b - a) := by
    intro v
    refine ⟨?_, prime_multiplicity_mul v h2 hb, ?_, ?_, ?_⟩
    · have h := max_order_index_spec (fun i => primeMultiplicity2 v (joinedRays i a b))
      simp only [joined_rays_zero, linear_form_one_eq_sub, joined_rays_two] at h
      exact h
    · have h := min_prime_multiplicity_le_add v hp hc (by rw [show b - a + (b + a) = 2 * b by ring]; exact hq)
      rwa [show b - a + (b + a) = 2 * b by ring] at h
    · have h := min_prime_multiplicity_le_add v hq (neg_ne_zero.mpr hp) (by rw [show 2 * b + -(b - a) = b + a by ring]; exact hc)
      rwa [prime_multiplicity_neg, show 2 * b + -(b - a) = b + a by ring] at h
    · have h := min_prime_multiplicity_le_add v hq (neg_ne_zero.mpr hc) (by rw [show 2 * b + -(b + a) = b - a by ring]; exact hp)
      rwa [prime_multiplicity_neg, show 2 * b + -(b + a) = b - a by ring] at h
  set S := T.filter (fun v => v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
    v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F) - 1) ≠ 1) with hSDef11
  refine ⟨S, fun v => maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b),
    fun w => minValueIndex fun i => w ((joinedRays i a b : 𝓞 F) : F), ?_⟩
  dsimp only
  have hprime : ∀ v ∈ T,
      (primeMultiplicity2 v b : ℝ) * mass2 v + (primeMultiplicity2 v (b - a) : ℝ) * mass2 v + (primeMultiplicity2 v (b + a) : ℝ) * mass2 v ≤
        (if v ∈ S then (primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) : ℝ) * mass2 v else 0) +
        3 * (((min (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (2 * b)) : ℕ) : ℝ) * mass2 v) + (primeMultiplicity2 v (2 : 𝓞 F) : ℝ) * mass2 v ∧
      (if v ∈ S then (primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) : ℝ) * mass2 v else 0) ≤
        (primeMultiplicity2 v b : ℝ) * mass2 v + (primeMultiplicity2 v (b - a) : ℝ) * mass2 v + (primeMultiplicity2 v (b + a) : ℝ) * mass2 v := by
    intro v hWitness
    obtain ⟨hM, hu, u1, hU1, hU2⟩ := hValMax v
    have hm := total_nonneg v
    by_cases hvMem16 : v ∈ S
    · rw [if_pos hvMem16]
      have n1 : primeMultiplicity2 v b + primeMultiplicity2 v (b - a) + primeMultiplicity2 v (b + a) ≤
          primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) +
            3 * min (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (2 * b)) + primeMultiplicity2 v (2 : 𝓞 F) := by
        rw [hM]; omega
      have hValLe : primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) ≤
          primeMultiplicity2 v b + primeMultiplicity2 v (b - a) + primeMultiplicity2 v (b + a) := by
        rw [hM]; omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      have r2 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hValLe) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1 r2
      constructor <;> linarith
    · rw [if_neg hvMem16]
      rw [hSDef11, Finset.mem_filter, not_and, not_or, not_not, not_not] at hvMem16
      obtain ⟨e1, e2⟩ := hvMem16 hWitness
      obtain ⟨f1, f2⟩ := hunit v e1 e2
      have n1 : primeMultiplicity2 v b + primeMultiplicity2 v (b - a) + primeMultiplicity2 v (b + a) ≤
          3 * min (primeMultiplicity2 v (b - a)) (primeMultiplicity2 v (2 * b)) + primeMultiplicity2 v (2 : 𝓞 F) := by
        omega
      have r1 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 n1) hm
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r1
      have hBMassNonneg : (0 : ℝ) ≤ (primeMultiplicity2 v b : ℝ) * mass2 v := mul_nonneg (Nat.cast_nonneg _) hm
      have hDiffMassNonneg : (0 : ℝ) ≤ (primeMultiplicity2 v (b - a) : ℝ) * mass2 v := mul_nonneg (Nat.cast_nonneg _) hm
      have hSumMassNonneg : (0 : ℝ) ≤ (primeMultiplicity2 v (b + a) : ℝ) * mass2 v := mul_nonneg (Nat.cast_nonneg _) hm
      constructor <;> linarith
  have hSumEq : ∑ v ∈ T, (if v ∈ S then (primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) : ℝ) * mass2 v
      else 0) = ∑ v ∈ S, (primeMultiplicity2 v (joinedRays (maxOrderIndex fun i => primeMultiplicity2 v (joinedRays i a b)) a b) : ℝ) * mass2 v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp (hSDef11 ▸ h)).1, h⟩⟩
  have K1 := Finset.sum_le_sum fun v hWitness => (hprime v hWitness).1
  have K2 := Finset.sum_le_sum fun v hWitness => (hprime v hWitness).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at K1 K2
  rw [hSumEq] at K1 K2
  have hInfBound : ∀ w : InfinitePlace F,
      3 * ((w.mult : ℝ) * Real.log (max (w ((b - a : 𝓞 F) : F)) (2 * w ((b : 𝓞 F) : F)))) ≤
        (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((joinedRays (minValueIndex fun i => w ((joinedRays i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) +
        4 * (w.mult : ℝ) ∧
      (w.mult : ℝ) * Real.log (w ((b : 𝓞 F) : F)) + (w.mult : ℝ) * Real.log (w ((b - a : 𝓞 F) : F)) +
        (w.mult : ℝ) * Real.log (w ((b + a : 𝓞 F) : F)) +
        (w.mult : ℝ) * (θ - Real.log (w ((joinedRays (minValueIndex fun i => w ((joinedRays i a b : 𝓞 F) : F)) a b : 𝓞 F) : F))) ≤
        3 * θ * (w.mult : ℝ) := by
    intro w
    have t0 : w ((2 * b : 𝓞 F) : F) ≤ w ((b - a : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((2 * b : 𝓞 F) : F) = ((b - a : 𝓞 F) : F) + ((b + a : 𝓞 F) : F) by push_cast [coe_ring_of_integers_two]; ring]
      exact infinite_place_add_le2 w _ _
    have t1 : w ((b - a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b + a : 𝓞 F) : F) := by
      rw [show ((b - a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b + a : 𝓞 F) : F) by push_cast [coe_ring_of_integers_two]; ring]
      exact infinite_place_sub_le3 w _ _
    have t2 : w ((b + a : 𝓞 F) : F) ≤ w ((2 * b : 𝓞 F) : F) + w ((b - a : 𝓞 F) : F) := by
      rw [show ((b + a : 𝓞 F) : F) = ((2 * b : 𝓞 F) : F) - ((b - a : 𝓞 F) : F) by push_cast [coe_ring_of_integers_two]; ring]
      exact infinite_place_sub_le3 w _ _
    rw [hwq] at t0 t1 t2
    have hV : ∀ i, 0 < (fun i => w ((joinedRays i a b : 𝓞 F) : F)) i := fun i => hpos w _ (hl i)
    have hθ : ∀ i, (fun i => w ((joinedRays i a b : 𝓞 F) : F)) i ≤ Real.exp θ := fun i =>
      ((infinite_place_le_house10 w _).trans (le_max_right 1 _)).trans
        ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).1 (hB.le.2 i))
    have s0 : 2 * (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 0 ≤
        (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 1 + (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 2 := by
      simp only [joined_rays_zero, linear_form_one_eq_sub, joined_rays_two]; exact t0
    have s1 : (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 1 ≤
        2 * (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 0 + (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 2 := by
      simp only [joined_rays_zero, linear_form_one_eq_sub, joined_rays_two]; exact t1
    have s2 : (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 2 ≤
        2 * (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 0 + (fun i => w ((joinedRays i a b : 𝓞 F) : F)) 1 := by
      simp only [joined_rays_zero, linear_form_one_eq_sub, joined_rays_two]; exact t2
    obtain ⟨hLower, hUpper⟩ := three_form_log_bounds (fun i => w ((joinedRays i a b : 𝓞 F) : F)) θ hV s0 s1 s2 hθ
    simp only [joined_rays_zero, linear_form_one_eq_sub, joined_rays_two] at hLower hUpper
    have m1 := mul_le_mul_of_nonneg_left hLower (hmn w)
    have hScaled := mul_le_mul_of_nonneg_left hUpper (hmn w)
    constructor <;> linarith
  have L1 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hInfBound w).1
  have L2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => (hInfBound w).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at L1 L2
  rw [hsum] at L1 L2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Real.log_two_lt_d9
    have hdPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
    have h' : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left (by linarith) hdPos.le
    linarith
  · linarith
  · have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}.Finite :=
      T.finite_toSet.subset fun v hWitness => hValNe v hWitness
    have hHeightEq : d * StatementData.logarithmicRadical2 (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((((b - a : 𝓞 F) : F) / ((2 * b : 𝓞 F) : F)) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      have hdNeZero : d ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      unfold StatementData.logarithmicRadical2
      rw [← hd, mul_comm, div_mul_cancel₀ _ hdNeZero]
      rfl
    rw [hHeightEq, finsum_mem_eq_finite_toFinset_sum _ hfin]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => ?_) (fun v _ _ => total_nonneg v)
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp (hSDef11 ▸ hWitness)).2
  · have hΔ : Δ ≠ 0 := hB.mem.2.2.1
    have hDeltaNeBot : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨U, memU⟩ : ∃ U : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, v ∈ U ↔ Δ ∈ v.asIdeal :=
      ⟨(Ideal.finite_factors hDeltaNeBot).toFinset, fun v => by
        rw [Set.Finite.mem_toFinset]; exact Ideal.dvd_span_singleton⟩
    calc ∑ v ∈ S, (primeMultiplicity2 v Δ : ℝ) * mass2 v ≤ ∑ v ∈ S ∪ U, (primeMultiplicity2 v Δ : ℝ) * mass2 v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (total_nonneg v))
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (Δ : F)) :=
          (sum_order_mass_eq_log_abs_norm hΔ _ (fun v h => Finset.mem_union_right _ ((memU v).2 h))).trans (log_abs_norm_eq_sum_mult_mul_log hΔ)
      _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * logHouse Δ :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
            (Real.log_le_log (hpos w Δ hΔ) ((infinite_place_le_house10 w _).trans (le_max_right 1 _))) (hmn w)
      _ = d * logHouse Δ := by rw [← Finset.sum_mul, hsum]

end ArithmeticCore.Flat.One
