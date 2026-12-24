/- Reading edition
Reduces monomials modulo cubic curve relations, bounds the dimension of their image span,
and counts multi-indices in boxes of bounded weight.
-/

import Mathlib
import P.AdditionalResults.S.SimultaneousTaylorApproximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.TaylorSeries2 CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

noncomputable section

def reducedCoordinateMonomial (i : Fin 4) (k : ℕ) : ArithmeticCompatibleForms :=
  if k % 2 = 0 then periodVariable i ^ (k / 2) else periodVariable i ^ ((k - 3) / 2) * conicParam i

def reduce2 (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : ArithmeticCompatibleForms := ∏ i : ↥J, reducedCoordinateMonomial i (n i)

theorem monomial_eq_reduced_of_y_exp_le_one (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : exponentsWithinWeightBound J K a b)
    (hb : ∀ i, b i ≤ 1) :
    periodConicMonomial a b = reduce2 J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [periodConicMonomial, reduce2, Finset.prod_coe_sort J (fun i => reducedCoordinateMonomial i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [reducedCoordinateMonomial]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [reducedCoordinateMonomial]

theorem coordinate_cubic_nat_degree_lt_four {l : ℂ} (Λ : PeriodData l) (i : Fin 4) : (Λ.toPoint2 i).natDegree < 4 := by
  have := shifted_cubic_degree_le_three (Λ.matrixBlock i) (legendreA2Coeff l)
  rw [PeriodData.toPoint2]
  omega

theorem reduce {l : ℂ} (Λ : PeriodData l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : ArithmeticCompatibleForms →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i))) = 0) :
    ∀ a b, exponentsWithinWeightBound J K a b → Ψ (periodConicMonomial a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → exponentsWithinWeightBound J K a b →
      Ψ (periodConicMonomial a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [monomial_eq_reduced_of_y_exp_le_one J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have hiMem : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have hbEq : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [hbEq]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have hDegEq : periodConicMonomial a b = periodConicMonomial a b' * conicParam i ^ 2 := by
          rw [hbEq, show a = a + 0 by simp, shear_add2, ← Pi.single_zero i, coordinate_monomial_single]
          simp
        have hPsiMem : ∀ k : ℕ, k ≤ 3 → Ψ (periodConicMonomial (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ hiMem)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have hPsi := hΨ (periodConicMonomial a b') i hiMem
        rw [mul_sub, map_sub, sub_eq_zero] at hPsi
        rw [hDegEq, hPsi, Polynomial.aeval_eq_sum_range' (coordinate_cubic_nat_degree_lt_four Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have hkLeThree : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : periodConicMonomial a b' * periodVariable i ^ k = periodConicMonomial (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, shear_add2, ← Pi.single_zero i, coordinate_monomial_single]
          simp
        rw [this]
        exact hPsiMem k hkLeThree
  intro a b h
  exact main _ a b rfl h

theorem finrank_reduced_span_le (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : ArithmeticCompatibleForms →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (reduce2 J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def weightedBoxSide (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def boxMultiIndex {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem box_multi_index_apply {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    boxMultiIndex a ν j = ν j := rfl

theorem box_multi_index_injective {m : ℕ} (a : Fin m → ℕ) : Function.Injective (boxMultiIndex a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← box_multi_index_apply, ← box_multi_index_apply, h])

theorem box_multi_index_weight_lt (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (weightedBoxSide σ T' k j)) :
    Finsupp.weight (wt σ T') (boxMultiIndex (weightedBoxSide σ T' k) ν) < 4 * k * T' := by
  rw [weight_eq_sum5]
  have hWeightLe : ∀ j : Fin m, boxMultiIndex (weightedBoxSide σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [box_multi_index_apply]
    have hν := (ν j).isLt
    unfold weightedBoxSide at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hWeightLe j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hOneLeKT : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem weighted_box_card (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (weightedBoxSide σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation
