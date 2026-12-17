/- Reading edition
Combines finite and infinite place constructions to define admissible exponent sets and
bound local thresholds relative to evaluations of the leading polynomial.
-/

import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.Arithmetic.E.ExplicitAbcValuationLemmas

open scoped BigOperators
open Classical
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace PeriodCoverReduction
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : AuxiliaryPlaceSumBound) (hr : 2 ≤ r)

def weightLevelSet (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : RelationIndex3 r :=
  (hcc r (orderExcess a b v) (differentOrder v) (top a b v) hr).choose

def chosenScale (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (orderExcess a b v) (differentOrder v) (top a b v) hr).choose_spec.choose

theorem chosen_scale_spec (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (weightLevelSet hcc hr a b v).tripleIndex = top a b v ∧ AdmissibleScale (weightLevelSet hcc hr a b v) (orderExcess a b v) (differentOrder v) (chosenScale hcc hr a b v) ∧
      r * transferCost (weightLevelSet hcc hr a b v) (orderExcess a b v) (differentOrder v) (chosenScale hcc hr a b v) ≤
        r * min (orderExcess a b v) 1 + (r + 2) * differentOrder v + orderExcess a b v :=
  (hcc r (orderExcess a b v) (differentOrder v) (top a b v) hr).choose_spec.choose_spec

def chosenTransferCost (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  transferCost (weightLevelSet hcc hr a b v) (orderExcess a b v) (differentOrder v) (chosenScale hcc hr a b v)

def Good (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : RelationIndex3 r) (t : Fin 5 → 𝓞 F) : Prop :=
  AdmissibleTriple f θ a b t ∧
  (∀ v ∈ S, weightLevelSet hcc hr a b v = f →
    f.OrderConditions (finiteOrders f a b t v) (finiteOrders f a b t v 0 + finiteOrders f a b t v 1 - chosenTransferCost hcc hr a b v) ∧
    ∑ s, finiteOrders f a b t v s ≤ 6 * primeMultiplicity2 v (a * b * (a + b)) + 3 * chosenTransferCost hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.OrderConditions (infiniteOrders f θ a b t v)
      (infiniteOrders f θ a b t v 0 + infiniteOrders f θ a b t v 1 - (infiniteOrders f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, infiniteOrders f θ a b t v s ≤ 3 * infiniteOrders f θ a b t v 0 + 20 * r

theorem exists_growth_function2 (hfin : FinitePlaceTripleExistence) (hinf : InfinitePlaceTripleExistence) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : BoundedIntegralRepresentation x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : RelationIndex3 r) : ∃ t, Good hcc hr θ a b S f t := by
  rcases f with idx | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl idx) (S.filter fun v => weightLevelSet hcc hr a b v = .inl idx) (orderExcess a b)
      (chosenScale hcc hr a b) hb (by simp) (by
        intro v hWitness
        obtain ⟨hWitness, hc⟩ := Finset.mem_filter.1 hWitness
        obtain ⟨hfr, hFrac, -⟩ := chosen_scale_spec hcc hr a b v
        rw [hc] at hfr hFrac
        refine ⟨(hS v).1 hWitness, ?_, hFrac⟩
        rw [hfr]
        exact valuation_top_eq_add_excess a b v)
    refine ⟨t, hF, fun v hWitness hc => ?_, fun v h => absurd h (by simp)⟩
    unfold chosenTransferCost
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨hWitness, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (chosen_scale_spec hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (low_le a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : AuxiliaryPlaceSumBound) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : RelationIndex3 r → Fin 5 → 𝓞 F)

def trivialAbelianVariety : Constraint r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem aeval_eq_local_of_rename_fixed (f : RelationIndex3 r) {g : MvPolynomial (Constraint r) ℤ} (hg : rename (reindexConstraint f) g = g) :
    aeval (trivialAbelianVariety a b t) g = aeval (localAssignment a b (t f)) g := by
  have : localAssignment a b (t f) = trivialAbelianVariety a b t ∘ reindexConstraint f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem aeval_shift_factor_ne_zero {f : RelationIndex3 r} (hF : AdmissibleTriple f θ a b (t f)) : aeval (localAssignment a b (t f)) f.scaleParameter ≠ 0 := by
  unfold RelationIndex3.scaleParameter
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [RelationIndex3.constraintPolynomial, RelationIndex3.scaleParameter, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (e_ne_zero2 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem aeval_lead_ne_zero {f : RelationIndex3 r} (hF : AdmissibleTriple f θ a b (t f)) : aeval (trivialAbelianVariety a b t) f.lead ≠ 0 := by
  rw [aeval_eq_local_of_rename_fixed a b t f (rename_lead f)]
  simp only [RelationIndex3.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aeval_shift_factor_ne_zero θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem log_house_aeval_lead_le {f : RelationIndex3 r} (hF : AdmissibleTriple f θ a b (t f)) (hθ : 0 ≤ θ) :
    logHouse (aeval (trivialAbelianVariety a b t) f.lead) ≤ f.leadWeight * θ := by
  rw [aeval_eq_local_of_rename_fixed a b t f (rename_lead f)]
  simp only [RelationIndex3.lead, map_mul, map_pow]
  have hu : logHouse (aeval (localAssignment a b (t f)) f.scaleParameter) ≤ (if f.shift then 7 else 0) * θ := by
    unfold RelationIndex3.scaleParameter
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.lossWeight 3 = 7 := by rcases f with f | f <;> rfl
      simpa [RelationIndex3.constraintVariable, localAssignment, h7] using this
    · simp [log_house_one2]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := log_house_mul_le3 (aeval (localAssignment a b (t f)) f.scaleParameter ^ 2 * aeval (localAssignment a b (t f)) (f.constraintVariable 2) ^ f.e)
    (aeval (localAssignment a b (t f)) f.top ^ (f.e - 1))
  have h2 := log_house_mul_le3 (aeval (localAssignment a b (t f)) f.scaleParameter ^ 2) (aeval (localAssignment a b (t f)) (f.constraintVariable 2) ^ f.e)
  have h3 := log_house_pow_le10 (aeval (localAssignment a b (t f)) f.scaleParameter) 2
  have h4 := log_house_pow_le10 (aeval (localAssignment a b (t f)) (f.constraintVariable 2)) f.e
  have h5 := log_house_pow_le10 (aeval (localAssignment a b (t f)) f.top) (f.e - 1)
  have hTop18 : f.tripleForm 5 = f.constraintVariable 2 := rfl
  have e2 : f.tripleForm 2 = f.top := rfl
  have hSpecEq : f.formWeight 5 = f.lossWeight 2 := rfl
  rw [hTop18, hSpecEq] at hn
  rw [e2] at hL
  have hTotalEq : (f.leadWeight : ℝ) = (if f.shift then 14 else 0) + f.e * f.lossWeight 2 + ((f.e - 1 : ℕ) : ℝ) * f.formWeight 2 := by
    unfold RelationIndex3.leadWeight; split_ifs <;> push_cast <;> ring
  rw [hTotalEq]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * logHouse (aeval (localAssignment a b (t f)) (f.constraintVariable 2)) ≤ f.e * (f.lossWeight 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * logHouse (aeval (localAssignment a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.formWeight 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev IndexSet : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def placeOrders (f : RelationIndex3 r) : IndexSet F → Fin 6 → ℝ := Sum.elim (finiteOrders f a b (t f)) (infiniteOrders f θ a b (t f))

def adjustedPlaceThreshold (f : RelationIndex3 r) : IndexSet F → ℝ
  | .inl v => placeOrders θ a b t f (.inl v) 0 + placeOrders θ a b t f (.inl v) 1 - chosenTransferCost hcc hr a b v
  | .inr v => placeOrders θ a b t f (.inr v) 0 + placeOrders θ a b t f (.inr v) 1 - (placeOrders θ a b t f (.inr v) 0 / r + 6 * r)

def IsSelectedPlace (f : RelationIndex3 r) : IndexSet F → Prop
  | .inl v => v ∈ S ∧ weightLevelSet hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def placeThreshold (f : RelationIndex3 r) (w : IndexSet F) : ℝ :=
  power2 r * (f.leadOrder (placeOrders θ a b t f w) + adjustedPlaceThreshold hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * power2 r)) * placeOrders θ a b t f w 1) - ∑ s, placeOrders θ a b t f w s

def use (f : RelationIndex3 r) : Finset (Fin 6 → Fin (power2 r * degreeBound14 r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, IsSelectedPlace hcc hr a b S f w → placeThreshold hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * placeOrders θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈placeThreshold hcc hr θ a b t (weightLevelSet hcc hr a b v) (.inl v)⌉₊

def infinitePlaceDefect (v : InfinitePlace F) : ℝ :=
  placeThreshold hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    power2 r * RelationIndex3.leadOrder (Sum.inr (low a b v) : RelationIndex3 r) (placeOrders θ a b t (.inr (low a b v)) (.inr v))

theorem aeval_first_eq_triple_entry (f : RelationIndex3 r) : aeval (localAssignment a b (t f)) f.selectedLinearForm = ![a, b, a + b] f.tripleIndex := by
  unfold RelationIndex3.selectedLinearForm; generalize f.tripleIndex = j; fin_cases j <;> simp [localAssignment]

theorem aeval_snd_eq_companion_entry (f : RelationIndex3 r) : aeval (localAssignment a b (t f)) f.snd = ![b, a, a] f.tripleIndex := by
  unfold RelationIndex3.snd; generalize f.tripleIndex = j; fin_cases j <;> simp [localAssignment]

theorem order_aeval_shift_factor_eq_zero {f : RelationIndex3 r} (hF : AdmissibleTriple f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.OrderConditions (finiteOrders f a b (t f) v) G) : primeMultiplicity2 v (aeval (localAssignment a b (t f)) f.scaleParameter) = 0 := by
  have hu := aeval_shift_factor_ne_zero θ a b t hF
  unfold RelationIndex3.scaleParameter at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have hFormNe : ∀ s, aeval (localAssignment a b (t f)) (f.tripleForm s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [RelationIndex3.constraintPolynomial, RelationIndex3.scaleParameter, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (localAssignment a b (t f)) (f.constraintVariable 2) ≠ 0 := hFormNe 5
    have h2 : aeval (localAssignment a b (t f)) f.top ≠ 0 := hFormNe 2
    have h3 : aeval (localAssignment a b (t f)) (f.constraintVariable 0) ≠ 0 := hFormNe 3
    have h4 : aeval (localAssignment a b (t f)) (f.constraintVariable 1) ≠ 0 := hFormNe 4
    have h1 : aeval (localAssignment a b (t f)) f.snd ≠ 0 := hFormNe 1
    have := congrArg (primeMultiplicity2 v) hrel
    rw [order_pow5 v (mul_ne_zero h5 h2), order_mul11 v h5 h2,
      order_mul11 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), order_pow5 v h3,
      order_pow5 v (mul_ne_zero h4 (mul_ne_zero hu h1)), order_mul11 v h4 (mul_ne_zero hu h1), order_mul11 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * primeMultiplicity2 v (aeval (localAssignment a b (t f)) (f.constraintVariable 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [finiteOrders] at hr
      have hTop18 : f.tripleForm 5 = f.constraintVariable 2 := rfl
      have e2 : f.tripleForm 2 = f.top := rfl
      have hThirdForm : f.tripleForm 3 = f.constraintVariable 0 := rfl
      have hFourthForm : f.tripleForm 4 = f.constraintVariable 1 := rfl
      have e1 : f.tripleForm 1 = f.snd := rfl
      rw [hTop18, e2, hThirdForm, hFourthForm, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast e_ne_zero2 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [order_one7]

theorem order_aeval_lead_pow {f : RelationIndex3 r} (hF : AdmissibleTriple f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.OrderConditions (finiteOrders f a b (t f) v) G) :
    (primeMultiplicity2 v (aeval (trivialAbelianVariety a b t) (f.lead ^ power2 r)) : ℝ) = power2 r * f.leadOrder (finiteOrders f a b (t f) v) := by
  have hu := aeval_shift_factor_ne_zero θ a b t hF
  have h5 : aeval (localAssignment a b (t f)) (f.constraintVariable 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (localAssignment a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, aeval_eq_local_of_rename_fixed a b t f (rename_lead f)]
  simp only [RelationIndex3.lead, map_mul, map_pow]
  rw [order_pow5 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    order_mul11 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    order_mul11 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), order_pow5 v hu, order_pow5 v h5, order_pow5 v h2,
    order_aeval_shift_factor_eq_zero θ a b t hF v hG]
  simp only [RelationIndex3.leadOrder, finiteOrders]
  have hTop18 : f.tripleForm 5 = f.constraintVariable 2 := rfl
  have e2 : f.tripleForm 2 = f.top := rfl
  rw [hTop18, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (e_ne_zero2 f))]
  ring

theorem finite_threshold_excess_lower_bound (ht : ∀ f, Good hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hWitness : v ∈ S) :
    power2 r * orderExcess a b v + (5 * power2 r / 2 - 1 / 2) * primeMultiplicity2 v (![b, a, a] (top a b v)) -
      (power2 r + 3) * chosenTransferCost hcc hr a b v - 6 * primeMultiplicity2 v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - primeMultiplicity2 v (aeval (trivialAbelianVariety a b t) ((weightLevelSet hcc hr a b v).lead ^ power2 r)) := by
  have hfr := (chosen_scale_spec hcc hr a b v).1
  have hCeilLe : placeThreshold hcc hr θ a b t (weightLevelSet hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : weightLevelSet hcc hr a b v = f at hfr hCeilLe ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hWitness hf
  rw [order_aeval_lead_pow θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < power2 r := by exact_mod_cast power_pos2 r (by omega)
  have h0 : finiteOrders f a b (t f) v 0 = primeMultiplicity2 v (![b, a, a] (top a b v)) + orderExcess a b v := by
    show (primeMultiplicity2 v (aeval (localAssignment a b (t f)) f.selectedLinearForm) : ℝ) = _
    rw [aeval_first_eq_triple_entry, hfr, valuation_top_eq_add_excess]; push_cast; ring
  have h1 : finiteOrders f a b (t f) v 1 = primeMultiplicity2 v (![b, a, a] (top a b v)) := by
    show (primeMultiplicity2 v (aeval (localAssignment a b (t f)) f.snd) : ℝ) = _
    rw [aeval_snd_eq_companion_entry, hfr]
  have hg : adjustedPlaceThreshold hcc hr θ a b t f (.inl v) = finiteOrders f a b (t f) v 0 + finiteOrders f a b (t f) v 1 -
      chosenTransferCost hcc hr a b v := rfl
  have hn : placeThreshold hcc hr θ a b t f (.inl v) = power2 r * (f.leadOrder (finiteOrders f a b (t f) v) +
      adjustedPlaceThreshold hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * power2 r)) * finiteOrders f a b (t f) v 1) -
      ∑ s, finiteOrders f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at hCeilLe
  have e : (power2 r : ℝ) * (1 / (2 * power2 r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, hCeilLe]

theorem exponent_le_sq_of_one_le (hr1 : 1 ≤ r) (f : RelationIndex3 r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [RelationIndex3.e, Sum.elim_inl]; exact i.isLt
  · simp only [RelationIndex3.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem one_le_order_of_mem_prime (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (hWitness : x ∈ v.asIdeal) : 1 ≤ primeMultiplicity2 v x := by
  unfold primeMultiplicity2
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact hWitness

theorem up_le_mul_order_add_weight (ht : ∀ f, Good hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hWitness : v ∈ S)
    (hN : 1 ≤ primeMultiplicity2 v (a * b * (a + b))) (hex : orderExcess a b v ≤ primeMultiplicity2 v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * power2 r * (r ^ 2 + 2) * ((primeMultiplicity2 v (a * b * (a + b)) : ℝ) + differentOrder v) := by
  have hN1 : (1 : ℝ) ≤ primeMultiplicity2 v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (chosenTransferCost hcc hr a b v : ℝ) ≤ 3 * primeMultiplicity2 v (a * b * (a + b)) + 2 * differentOrder v := by
    have h1 : (r : ℝ) * chosenTransferCost hcc hr a b v ≤ r * ((min (orderExcess a b v) 1 : ℕ) : ℝ) + (r + 2) * differentOrder v + orderExcess a b v := by
      exact_mod_cast (chosen_scale_spec hcc hr a b v).2.2
    have hMinLe : ((min (orderExcess a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (orderExcess a b v : ℝ) ≤ primeMultiplicity2 v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ differentOrder v := by positivity
    have hMinLe8 : (r : ℝ) * ((min (orderExcess a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have hOrderLe10 : (r + 2 : ℝ) * differentOrder v ≤ 2 * r * differentOrder v := by nlinarith
    have hExcessLe2 : (orderExcess a b v : ℝ) ≤ r * primeMultiplicity2 v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (chosen_scale_spec hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (placeThreshold hcc hr θ a b t (weightLevelSet hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (placeThreshold hcc hr θ a b t (weightLevelSet hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (placeThreshold hcc hr θ a b t (weightLevelSet hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, weightLevelSet hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hWitness hf
  have hn : placeThreshold hcc hr θ a b t f (.inl v) = power2 r * (f.leadOrder (finiteOrders f a b (t f) v) +
      (finiteOrders f a b (t f) v 0 + finiteOrders f a b (t f) v 1 - chosenTransferCost hcc hr a b v) +
      (1 / 2 - 1 / (2 * power2 r)) * finiteOrders f a b (t f) v 1) - ∑ s, finiteOrders f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ power2 r := by
    have h1 : 1 ≤ r := by omega
    have := power_pos2 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast exponent_le_sq_of_one_le h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (e_ne_zero2 f)
  have hSumSix := Fin.sum_univ_six (finiteOrders f a b (t f) v)
  have hNonneg : (0 : ℝ) ≤ chosenTransferCost hcc hr a b v := by positivity
  have hlo : f.leadOrder (finiteOrders f a b (t f) v) ≤ r ^ 2 * ∑ s, finiteOrders f a b (t f) v s := by
    unfold RelationIndex3.leadOrder
    rw [hSumSix]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * power2 r) := by positivity
  have hSumEq : f.leadOrder (finiteOrders f a b (t f) v) +
      (finiteOrders f a b (t f) v 0 + finiteOrders f a b (t f) v 1 - chosenTransferCost hcc hr a b v) +
      (1 / 2 - 1 / (2 * power2 r)) * finiteOrders f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, finiteOrders f a b (t f) v s := by
    rw [hSumSix] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hSumLe : ∑ s, finiteOrders f a b (t f) v s ≤ 15 * primeMultiplicity2 v (a * b * (a + b)) + 6 * differentOrder v := by
    linarith
  have hSumNonneg23 : 0 ≤ ∑ s, finiteOrders f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ power2 r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ differentOrder v := by positivity
  have hMinLe8 : (power2 r : ℝ) * (f.leadOrder (finiteOrders f a b (t f) v) +
      (finiteOrders f a b (t f) v 0 + finiteOrders f a b (t f) v 1 - chosenTransferCost hcc hr a b v) +
      (1 / 2 - 1 / (2 * power2 r)) * finiteOrders f a b (t f) v 1) ≤ power2 r * ((r ^ 2 + 2) * ∑ s, finiteOrders f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left hSumEq (by linarith)
  have hOrderLe10 : (power2 r : ℝ) * ((r ^ 2 + 2) * ∑ s, finiteOrders f a b (t f) v s) ≤
      power2 r * (r ^ 2 + 2) * (15 * primeMultiplicity2 v (a * b * (a + b)) + 6 * differentOrder v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hSumLe (by linarith)
  have hExcessLe2 : (1 : ℝ) ≤ power2 r * (r ^ 2 + 2) * primeMultiplicity2 v (a * b * (a + b)) := by nlinarith
  have hProdNonneg : (0 : ℝ) ≤ power2 r * (r ^ 2 + 2) * differentOrder v := by positivity
  have hmax : max (power2 r * (f.leadOrder (finiteOrders f a b (t f) v) +
      (finiteOrders f a b (t f) v 0 + finiteOrders f a b (t f) v 1 - chosenTransferCost hcc hr a b v) +
      (1 / 2 - 1 / (2 * power2 r)) * finiteOrders f a b (t f) v 1) - ∑ s, finiteOrders f a b (t f) v s) 0 ≤
      power2 r * (r ^ 2 + 2) * (15 * primeMultiplicity2 v (a * b * (a + b)) + 6 * differentOrder v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ power2 r * (r ^ 2 + 2) * (15 * primeMultiplicity2 v (a * b * (a + b)) + 6 * differentOrder v) + 1 := by
    linarith
  linarith

theorem infinite_threshold_excess_lower_bound (ht : ∀ f, Good hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ infinitePlaceDefect hcc hr θ a b t v := by
  unfold infinitePlaceDefect
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (power2 r : ℝ) = 100000 * r := by unfold power2; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.selectedLinearForm (Sum.inr j : RelationIndex3 r)) : 𝓞 F) : F)) = _
    rw [aeval_first_eq_triple_entry]; simp [RelationIndex3.tripleIndex]
  have hlo : RelationIndex3.leadOrder (Sum.inr j : RelationIndex3 r) (placeOrders θ a b t (.inr j) (.inr v)) = placeOrders θ a b t (.inr j) (.inr v) 5 := by
    simp [RelationIndex3.leadOrder, RelationIndex3.e]
  unfold placeThreshold
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ power2 r * (infiniteOrders _ θ a b (t (.inr j)) v 5 +
    (infiniteOrders _ θ a b (t (.inr j)) v 0 + infiniteOrders _ θ a b (t (.inr j)) v 1 -
      (infiniteOrders _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * power2 r)) * infiniteOrders _ θ a b (t (.inr j)) v 1) -
    ∑ s, infiniteOrders _ θ a b (t (.inr j)) v s - power2 r * infiniteOrders _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have hOneNonneg := hG.nonneg 1
  have hZeroNonneg := hG.nonneg 0
  have hPowNe : (power2 r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have hrNe : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (power2 r : ℝ) * (1 / (2 * power2 r)) = 1 / 2 := by field_simp
  have e2 : (power2 r : ℝ) * (infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 0 / r) =
      100000 * infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have hTermNonneg : 0 ≤ (power2 r : ℝ) * infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at hTermNonneg e e2 ⊢
  nlinarith [e, e2, hsum, hTermNonneg, hOneNonneg, hZeroNonneg]

theorem low_log_deficit_nonneg (ht : ∀ f, Good hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.selectedLinearForm (Sum.inr j : RelationIndex3 r)) : 𝓞 F) : F)) = _
    rw [aeval_first_eq_triple_entry]; simp [RelationIndex3.tripleIndex]
  rw [h0] at hG; exact hG

theorem abs_infinite_threshold_excess_le (ht : ∀ f, Good hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |infinitePlaceDefect hcc hr θ a b t v| ≤ (8 * power2 r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * power2 r + 20) * r := by
  unfold infinitePlaceDefect
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (localAssignment a b (t (.inr j))) (RelationIndex3.selectedLinearForm (Sum.inr j : RelationIndex3 r)) : 𝓞 F) : F)) = _
    rw [aeval_first_eq_triple_entry]; simp [RelationIndex3.tripleIndex]
  have hlo : RelationIndex3.leadOrder (Sum.inr j : RelationIndex3 r) (placeOrders θ a b t (.inr j) (.inr v)) = placeOrders θ a b t (.inr j) (.inr v) 5 := by
    simp [RelationIndex3.leadOrder, RelationIndex3.e]
  unfold placeThreshold
  rw [hlo]
  show |power2 r * (infiniteOrders _ θ a b (t (.inr j)) v 5 +
    (infiniteOrders _ θ a b (t (.inr j)) v 0 + infiniteOrders _ θ a b (t (.inr j)) v 1 -
      (infiniteOrders _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * power2 r)) * infiniteOrders _ θ a b (t (.inr j)) v 1) -
    ∑ s, infiniteOrders _ θ a b (t (.inr j)) v s - power2 r * infiniteOrders _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have hSumSix := Fin.sum_univ_six (infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ power2 r := by
    have h1 : 1 ≤ r := by omega
    have := power_pos2 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := infiniteOrders (Sum.inr j : RelationIndex3 r) θ a b (t (.inr j)) v with hoEq
  have e2 : (power2 r : ℝ) * ((1 / 2 - 1 / (2 * power2 r)) * o 1) = power2 r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (power2 r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have hO1Le : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [hSumSix] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (power2 r : ℝ) * o 1 ≤ power2 r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left hO1Le (by linarith)
  have hOOneNonneg : 0 ≤ (power2 r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have hDivNonneg : 0 ≤ (power2 r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have hOZeroNonneg : 0 ≤ (power2 r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have hRNonneg : 0 ≤ (power2 r : ℝ) * r := by nlinarith
  have hSumNonneg23 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, hOOneNonneg, hDivNonneg, hOZeroNonneg, hRNonneg, hsum, hSumNonneg23, ho 0, ho 1]

theorem order_conditions_at_selected_place (ht : ∀ f, Good hcc hr θ a b S f (t f)) (f : RelationIndex3 r) (w : IndexSet F) (hw : IsSelectedPlace hcc hr a b S f w) :
    f.OrderConditions (placeOrders θ a b t f w) (adjustedPlaceThreshold hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end PeriodCoverReduction

end ArithmeticCore.Flat.ExplicitAbc
