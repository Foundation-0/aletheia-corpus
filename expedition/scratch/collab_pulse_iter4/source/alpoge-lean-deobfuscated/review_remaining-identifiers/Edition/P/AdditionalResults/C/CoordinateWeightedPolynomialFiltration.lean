/- Reading edition
Defines polynomial spaces with coordinate weights two and three, proves multiplicative
closure with additive bounds, and converts total degree bounds into weighted bounds.
-/

import Mathlib
import P.AdditionalResults.D.DirectionalTaylorCoefficientsAndSeparation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.TaylorSeries2 CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

noncomputable section

def periodConicMonomial (a b : Fin 4 → ℕ) : ArithmeticCompatibleForms := ∏ i, periodVariable i ^ a i * conicParam i ^ b i

def exponentsWithinWeightBound (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def SampleDomain (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ ArithmeticCompatibleForms :=
  Submodule.span ℂ {q | ∃ a b, exponentsWithinWeightBound J K a b ∧ q = periodConicMonomial a b}

theorem shear_add2 (a b a' b' : Fin 4 → ℕ) : periodConicMonomial (a + a') (b + b') = periodConicMonomial a b * periodConicMonomial a' b' := by
  rw [periodConicMonomial, periodConicMonomial, periodConicMonomial, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem shear_zero4 : periodConicMonomial 0 0 = 1 := by
  simp [periodConicMonomial]

theorem coordinate_monomial_single (i : Fin 4) (a b : ℕ) :
    periodConicMonomial (Pi.single i a) (Pi.single i b) = periodVariable i ^ a * conicParam i ^ b := by
  rw [periodConicMonomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem monomial_mem2 {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : exponentsWithinWeightBound J K a b) :
    periodConicMonomial a b ∈ SampleDomain J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem weighted_span_mono (J : Finset (Fin 4)) : Monotone (SampleDomain J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem mul_mem_weighted_span (J : Finset (Fin 4)) (K K' : ℕ) (x y : ArithmeticCompatibleForms) (hx : x ∈ SampleDomain J K) (hy : y ∈ SampleDomain J K') :
    x * y ∈ SampleDomain J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [SampleDomain, SampleDomain, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨hAMem, hBMem⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (shear_add2 a b a' b').symm⟩
  · simp [(hAMem i hi).1, (hAMem i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := hBMem i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem one_mem_weighted_span_zero (J : Finset (Fin 4)) : (1 : ArithmeticCompatibleForms) ∈ SampleDomain J 0 := by
  rw [← shear_zero4]
  exact monomial_mem2 ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem constant_mem_weighted_span (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ SampleDomain J K := by
  have : MvPolynomial.C c = c • (1 : ArithmeticCompatibleForms) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (weighted_span_mono J (Nat.zero_le K) (one_mem_weighted_span_zero J))

theorem x_mem_weighted_span_two (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : periodVariable i ∈ SampleDomain J 2 := by
  have := coordinate_monomial_single i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine monomial_mem2 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem y_mem_weighted_span_three (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : conicParam i ∈ SampleDomain J 3 := by
  have := coordinate_monomial_single i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine monomial_mem2 ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem pow_mem_weighted_span (J : Finset (Fin 4)) (K : ℕ) (x : ArithmeticCompatibleForms) (hx : x ∈ SampleDomain J K) :
    ∀ n : ℕ, x ^ n ∈ SampleDomain J (K * n)
  | 0 => by simpa using one_mem_weighted_span_zero J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact mul_mem_weighted_span J _ _ _ _ (pow_mem_weighted_span J K x hx n) hx

theorem prod_mem_weighted_span {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → ArithmeticCompatibleForms) (hf : ∀ j ∈ s, f j ∈ SampleDomain J K) : ∏ j ∈ s, f j ∈ SampleDomain J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weighted_span_zero J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact mul_mem_weighted_span J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem mem_of_castAdd_mem (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ terms J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem mem_of_natAdd_mem (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ terms J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem monomial_eq_coordinate_monomial (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      periodConicMonomial (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, periodConicMonomial, Finset.prod_mul_distrib]
  rfl

theorem mem_weighted_span_of_total_degree (J : Finset (Fin 4)) (d : ℕ) (b : ArithmeticCompatibleForms)
    (hb : b ∈ MvPolynomial.supported ℂ (terms J)) (hd : b.totalDegree ≤ d) : b ∈ SampleDomain J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v hVMemSupport => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq_coordinate_monomial]
  have hSupportSubset : ∀ k, v k ≠ 0 → k ∈ terms J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, hVMemSupport, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree hVMemSupport
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have hCastAddNeNatAdd : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair hCastAddNeNatAdd]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine monomial_mem2 ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (mem_of_castAdd_mem J i (hSupportSubset _ h))
  · by_contra h
    exact hi (mem_of_natAdd_mem J i (hSupportSubset _ h))
  · have := hsum i
    simp only
    omega

end

end CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation
