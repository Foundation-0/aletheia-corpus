/- Reading edition
Proves log-house subadditivity, valuation additivity over products, renaming invariance of
node polynomials, numeric bounds on tower parameters, and a linear inequality assembling
height and valuation estimates for triples a, b, a+b.
-/

import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.NumberFields.L.LogHouseProductAndNormBoundsPart2

open scoped BigOperators
open Classical
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace PeriodCoverReduction
variable {F : Type} [Field F] [NumberField F]

section DistanceBounds
variable {r : ℕ}

theorem constant_jet_of_mem_different_radical (h2 : ZeroDifferentialGivesConstantTwoJet) (hloc : LocalPowerCriterionForZeroDifferential) {x : 𝓞 F} (hx : x ∈ differentTimesRadical F) : HasConstantTaylorJet 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have hNormNeZero : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ hNormNeZero), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ hNormNeZero), sub_zero]; exact Ideal.le_of_dvd he hx

theorem log_house_one2 : logHouse (1 : 𝓞 F) = 0 := by
  simp [logHouse, house_eq_sup']

theorem log_house_mul_le3 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := (CoordDual.log_house_product_and_norm_bounds F x y).1

theorem log_house_pow_le10 (x : 𝓞 F) (n : ℕ) : logHouse (x ^ n) ≤ n * logHouse x := by
  induction n with
  | zero => simp [log_house_one2]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [log_house_mul_le3 (x ^ n) x]

theorem logHouse_prod_le_sum2 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : logHouse (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHouse (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [log_house_one2]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [log_house_mul_le3 (g i) (∏ i ∈ s, g i)]

theorem order_mul11 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeMultiplicity2 v (x * y) = primeMultiplicity2 v x + primeMultiplicity2 v y := by
  unfold primeMultiplicity2
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem order_one7 (v : HeightOneSpectrum (𝓞 F)) : primeMultiplicity2 v (1 : 𝓞 F) = 0 := by
  unfold primeMultiplicity2; rw [Ideal.span_singleton_one]
  have hNotUnitIdeal : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hNotUnitIdeal (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem order_pow5 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : primeMultiplicity2 v (x ^ n) = n * primeMultiplicity2 v x := by
  induction n with
  | zero => simp [order_one7]
  | succ n ih => rw [pow_succ, order_mul11 v (pow_ne_zero _ hx) hx, ih]; ring

theorem order_prod2 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    primeMultiplicity2 v (∏ i ∈ s, g i) = ∑ i ∈ s, primeMultiplicity2 v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [order_one7]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, order_mul11 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem mem_ideal_pow_of_le_order (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ primeMultiplicity2 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem e_ne_zero2 (f : RelationIndex3 r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [RelationIndex3.e]

def reindexConstraint (f : RelationIndex3 r) : Constraint r → Constraint r := Sum.map id fun x => (f, x.2)

theorem rename_initialNodeLabel (f : RelationIndex3 r) (i : Fin 5) : rename (reindexConstraint f) (f.constraintVariable i) = f.constraintVariable i := by
  simp [RelationIndex3.constraintVariable, reindexConstraint]

theorem rename_toPaired (f : RelationIndex3 r) : rename (reindexConstraint f) f.selectedLinearForm = f.selectedLinearForm := by
  unfold RelationIndex3.selectedLinearForm; generalize f.tripleIndex = j; fin_cases j <;> simp [reindexConstraint]

theorem rename_snd (f : RelationIndex3 r) : rename (reindexConstraint f) f.snd = f.snd := by
  unfold RelationIndex3.snd; generalize f.tripleIndex = j; fin_cases j <;> simp [reindexConstraint]

theorem rename_scaleParameter (f : RelationIndex3 r) : rename (reindexConstraint f) f.scaleParameter = f.scaleParameter := by
  unfold RelationIndex3.scaleParameter; split_ifs <;> simp [rename_initialNodeLabel]

theorem rename_top (f : RelationIndex3 r) : rename (reindexConstraint f) f.top = f.top := by
  unfold RelationIndex3.top; split_ifs <;> simp [rename_initialNodeLabel, rename_toPaired, rename_snd]

theorem rename_relationPoly (f : RelationIndex3 r) : rename (reindexConstraint f) f.constraintPolynomial = f.constraintPolynomial := by
  simp [RelationIndex3.constraintPolynomial, rename_initialNodeLabel, rename_top, rename_scaleParameter, rename_snd]

theorem rename_tripleForm2 (f : RelationIndex3 r) (s : Fin 6) : rename (reindexConstraint f) (f.tripleForm s) = f.tripleForm s := by
  fin_cases s <;> simp [RelationIndex3.tripleForm, rename_initialNodeLabel, rename_top, rename_toPaired, rename_snd]

theorem rename_lead (f : RelationIndex3 r) : rename (reindexConstraint f) f.lead = f.lead := by
  simp [RelationIndex3.lead, rename_initialNodeLabel, rename_top, rename_scaleParameter]


theorem power_pos2 (r : ℕ) (hr : 1 ≤ r) : 0 < power2 r := by unfold power2; omega

theorem fifty_mul_power_mul_factor_le_cutoff (r : ℕ) (hr : 1 ≤ r) : 50 * power2 r * degreeBound14 r ≤ representationSize r := by
  unfold representationSize
  have h1 : 50 ≤ power2 r * degreeBound14 r := by
    unfold power2 degreeBound14; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * power2 r * degreeBound14 r = 50 * (power2 r * degreeBound14 r) := by ring
    _ ≤ (power2 r * degreeBound14 r + 1) ^ 2 := by nlinarith
    _ ≤ (power2 r * degreeBound14 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem power_mul_factor_add_one_le_cutoff (r : ℕ) (hr : 1 ≤ r) : power2 r * degreeBound14 r + 1 ≤ representationSize r := by
  unfold representationSize; exact Nat.le_self_pow (by norm_num) _

theorem linear_bound_le_cutoff (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ representationSize r := by
  have := power_mul_factor_add_one_le_cutoff r hr
  have hDegBoundGe : 8 ≤ degreeBound14 r := by unfold degreeBound14; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold power2 at this; nlinarith

theorem combined_span_mono (r : ℕ) (hr : 1 ≤ r) : 3 * power2 r * degreeBound14 r + 12 ≤ representationSize r := by
  unfold representationSize
  have h1 : 50 ≤ power2 r * degreeBound14 r := by
    unfold power2 degreeBound14; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * power2 r * degreeBound14 r + 12 = 3 * (power2 r * degreeBound14 r) + 12 := by ring
    _ ≤ (power2 r * degreeBound14 r + 1) ^ 2 := by nlinarith
    _ ≤ (power2 r * degreeBound14 r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem exponent_lt_cutoff (r : ℕ) (hr : 1 ≤ r) (f : RelationIndex3 r) : f.e < representationSize r := by
  have hD : r ^ 2 ≤ power2 r * degreeBound14 r := by
    unfold power2 degreeBound14; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := power_mul_factor_add_one_le_cutoff r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [RelationIndex3.e, Sum.elim_inl]; exact i.isLt
    · simp only [RelationIndex3.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end DistanceBounds

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => primeMultiplicity2 v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem order_le_order_top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    primeMultiplicity2 v (![a, b, a + b] i) ≤ primeMultiplicity2 v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => primeMultiplicity2 v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem low_le (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def orderExcess (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  primeMultiplicity2 v (![a, b, a + b] (top a b v)) - primeMultiplicity2 v (![b, a, a] (top a b v))

theorem swapped_entry_mem_triple (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem valuation_top_eq_add_excess (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    primeMultiplicity2 v (![a, b, a + b] (top a b v)) = primeMultiplicity2 v (![b, a, a] (top a b v)) + orderExcess a b v := by
  obtain ⟨i, hi⟩ := swapped_entry_mem_triple a b v (top a b v)
  have := order_le_order_top a b v i
  rw [← hi] at this
  unfold orderExcess
  omega

def primeDivisors (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem mem_primeDivisors (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ primeDivisors a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [primeDivisors, Ideal.dvd_span_singleton]


theorem abc_height_linear_combination (r d ht θ logarithmicRadical2 tailTerm2 smTerm lowerTerm SL nTerm3 radicalTerm deltaTerm P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (hRSqLe : 40 * r ^ 2 ≤ ht) (hineq : logarithmicRadical2 + (1 + 2 / r) * tailTerm2 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ smTerm) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * radicalTerm + (r + 2) * deltaTerm + smTerm) (hBelowFind : radicalTerm ≤ d * logarithmicRadical2) (hδ : deltaTerm ≤ d * tailTerm2)
    (hX : d * (θ - ht - 4) ≤ lowerTerm) (hM : d * (3 * ht - 8) ≤ smTerm + P) (hN : nTerm3 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * smTerm + (250000 * r - 1 / 2) * lowerTerm - (100000 * r + 3) * SL -
      6 * nTerm3 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have hLinearLe : r * logarithmicRadical2 + (r + 2) * tailTerm2 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (logarithmicRadical2 + (1 + 2 / r) * tailTerm2) = r * logarithmicRadical2 + (r + 2) * tailTerm2 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + smTerm := by
    have h1 : r * radicalTerm ≤ r * (d * logarithmicRadical2) := mul_le_mul_of_nonneg_left hBelowFind hr0.le
    have h2 : (r + 2) * deltaTerm ≤ (r + 2) * (d * tailTerm2) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * logarithmicRadical2 + (r + 2) * tailTerm2) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left hLinearLe hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have hHtNonneg : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * smTerm + (250000 * r - 1 / 2) * lowerTerm -
      (100000 * r + 3) * SL - 6 * nTerm3 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have hScaledHtLe : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (smTerm + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have hThetaLe : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * lowerTerm :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have hSLLe : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + smTerm) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have hNLe : 6 * r * (nTerm3 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have hScaledNonneg : 0 ≤ (3 * r - 3) * smTerm := mul_nonneg (by linarith) hSM
  have hPNonneg : 0 ≤ 6 * r * P := by positivity
  have hThetaHtLe : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have hR2HtLe : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have hR2LeR3 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have hSumNonneg : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at hScaledHtLe hThetaLe hSLLe hNLe hScaledNonneg hPNonneg hThetaHtLe hR2HtLe hR2LeR3 hSumNonneg ⊢
  linarith

end PeriodCoverReduction
end ArithmeticCore.Flat.ExplicitAbc
