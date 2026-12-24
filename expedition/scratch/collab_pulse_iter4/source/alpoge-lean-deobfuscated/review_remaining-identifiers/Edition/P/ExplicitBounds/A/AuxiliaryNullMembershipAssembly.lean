/- Reading edition
Identifies the recursive stage costs, proves nonnegativity of variable weights, and
combines four auxiliary hypotheses to establish Frobenius monomial membership in the null
space.
-/

import P.ExplicitBounds.W.WittAuxiliaryReductionStatements
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem frobenius_lift_X_mem_weight_at_most_of_le (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) ∈ weightAtMost p (fun _ : σ => m + 1) K ω b := by
  have e : wittFrobeniusSubstitution p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [wittFrobeniusSubstitution, aeval_X, ← X_pow_eq_monomial]
    simp only [wittVariables, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine mem_weightAtMost_iff.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (SevenSlotEmbedding.multiIndexWeight_single (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem one_mem_weight_at_most_zero3 : (1 : CoordPolynomial K fun _ : σ => m + 1) ∈ weightAtMost p
    (fun _ : σ => m + 1) K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [indexWeight]

private theorem pow_mem_weight_at_most2 {Q : CoordPolynomial K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ weightAtMost p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_weight_at_most_zero3
  | succ n ih =>
    rw [pow_succ]
    have h := mul_mem_weightAtMost ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prod_mem_weight_at_most4 {ι : Type} (s : Finset ι) (f : ι → CoordPolynomial K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ weightAtMost p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_weight_at_most_zero3
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem lift_prod_X_pow_mul_mem_weight_at_most {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      weightAtMost p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prod_mem_weight_at_most4 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_mem_weightAtMost (pow_mem_weight_at_most2 (frobenius_lift_X_mem_weight_at_most_of_le _ le_rfl) T)
          (pow_mem_weight_at_most2 (frobenius_lift_X_mem_weight_at_most_of_le _ le_rfl) κ)
  exact mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 h x hx).trans hb

section ParameterSection
variable (N q d t u : ℕ)

theorem recursive_cost_eq_stageCost : ∀ j, levelExponent2 d (stageIncrement N q d t) (stageExponent3 N q d t u) j = stageCost2 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [levelExponent2, stageCost2, recursive_cost_eq_stageCost (j + 1)]
    rfl

theorem one_le_relation_degree_bound : 1 ≤ complexityBound N q d t u := by
  unfold complexityBound
  exact Nat.one_le_pow _ _ (by omega)

private theorem kappa11_lower_bounds (hd : 1 ≤ d) :
    N * (importedKappa9 N q t + importedKappa8 N q) ≤ importedKappa11 N q d t ∧ d * N ≤ importedKappa11 N q d t ∧
        1 ≤ importedKappa9 N q t + importedKappa8 N q := by
  have hs : 1 ≤ importedKappa8 N q := by unfold importedKappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (importedKappa9 N q t + importedKappa8 N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (importedKappa9 N q t + importedKappa8 N q)) =
        2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := by ring
    unfold importedKappa11
    omega
  unfold importedKappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (importedKappa9 N q t + importedKappa8 N q) h1
  omega

theorem variableWeight_nonneg (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : PresentationVariable N q d) :
    0 ≤ variableWeight N q d t c h' x := by
  obtain ⟨hA, hDNLeKappa, hls⟩ := kappa11_lower_bounds N q d t hd
  have hA' : (N : ℝ) * (importedKappa9 N q t + importedKappa8 N q) ≤ importedKappa11 N q d t := by exact_mod_cast hA
  have hDNLeKappaReal : (d : ℝ) * N ≤ importedKappa11 N q d t := by exact_mod_cast hDNLeKappa
  have hOneLeKappaSum : (1 : ℝ) ≤ importedKappa9 N q t + importedKappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNNonneg : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * weightDenominator N q d t) := by positivity
  have hl : (0 : ℝ) ≤ importedKappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ importedKappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [variableWeight]; norm_num
  · simp only [variableWeight]; positivity
  · simp only [variableWeight]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * importedKappa11 N q d t := by nlinarith
    linarith
  · simp only [variableWeight]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (importedKappa9 N q t : ℝ) * ∑ i, c ρ i ≤ importedKappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [variableWeight]; positivity
  · simp only [variableWeight]; positivity
  · simp only [variableWeight]; positivity
  · fin_cases k <;> simp [variableWeight] <;> positivity

end ParameterSection

theorem frobenius_lift_mem_relation_space_of_sum (hR : LiftedRelationMembership) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (PresentationVariable.seventhSingleton, i) * X (PresentationVariable.a,
                i) + X (PresentationVariable.eighthSingleton, i) * X (PresentationVariable.fifthSingleton,
                i) - C (M₀ : PrimeCoordinates.PrimeFieldClosure p)) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
        (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) := by
  have h := hR N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (one_le_relation_degree_bound N q d t u)
  have hx : auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X PresentationVariable.seventhSingleton * X PresentationVariable.a + X PresentationVariable.eighthSingleton *
          X PresentationVariable.fifthSingleton - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem auxiliary_null_membership_of_bounds : ProductClosureAssembly := by
  intro hS hC hSumMul hR N q d t u hN hd p _ hp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c h' hc hh
  obtain ⟨h, δ, hDelta, hF⟩ := hS N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMExtra hMAux c
      h' hc hh
  obtain ⟨kappa, hk⟩ := hSumMul N q d t u hN hd
  have hwa : variableWeight N q d t c h' PresentationVariable.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : variableWeight N q d t c h' PresentationVariable.fifthSingleton = (1 + 1 / (4 * d)) * h' := rfl
  have hWeightKappa : variableWeight N q d t c h' PresentationVariable.energy =
      (2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t := rfl
  have hWeightG : variableWeight N q d t c h' PresentationVariable.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (PresentationVariable N q d) (PresentationEquation N q d) d (wittOrder N q t) (complexityBound N q d t u)
    (halfWeightBudget N q d t u) (stageIncrement N q d t) (d * (initialExponent N q d t + stageIncrement N q d t))
    (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t +
        1)) distinguishedVariable (variableWeight N q d t c h')
        (nullWeightThreshold N q d t u h')
    (nullExponent N q d t u) (stageExponent3 N q d t u) PresentationVariable.a PresentationVariable.fifthSingleton
        PresentationVariable.seventhSingleton PresentationVariable.eighthSingleton M₀ (liftedEnergyGProduct p N q d t)
    (d * (initialExponent N q d t * ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t +
        2 * importedKappa11 N q d t) +
      stageIncrement N q d t * N)) h δ hd (by simp [PresentationVariable.a, PresentationVariable.fifthSingleton,
          PresentationVariable.one2]) hMExtra
    (variableWeight_nonneg N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, recursive_cost_eq_stageCost]
      exact le_rfl)
    (by rw [recursive_cost_eq_stageCost]; exact kappa) hk
    (fun i => frobenius_lift_mem_relation_space_of_sum hR p N q d t u R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hDelta
    (lift_prod_X_pow_mul_mem_weight_at_most _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (lift_prod_X_pow_mul_mem_weight_at_most _ _ _ _ _ (by
      simp only [hWeightKappa, hWeightG, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
