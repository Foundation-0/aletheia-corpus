import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

namespace RamificationBound

open MvPolynomial IsogenyEstimate.G

noncomputable def expo (z N : ℕ) (α : Fin z → Fin (N + 1)) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0)

theorem boxExponentMonomial_apply (z N : ℕ) (α : Fin z → Fin (N + 1)) (i : Fin 10) :
    expo z N α i = if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0 := by
  simp [expo]

theorem boxExponentMonomial_injective (z N : ℕ) (hz : z ≤ 10) : Function.Injective (expo z N) := by
  intro α α' h
  funext i
  have := DFunLike.congr_fun h ⟨i.val, by omega⟩
  rw [boxExponentMonomial_apply, boxExponentMonomial_apply] at this
  simp only [i.2, dite_true] at this
  exact Fin.ext this

theorem expo_sum_le_ten_mul (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    ((expo z N α).sum fun _ e => e) ≤ 10 * N := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin 10, expo z N α i ≤ ∑ _i : Fin 10, N := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [boxExponentMonomial_apply]
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (α ⟨i.val, h⟩).2
        · exact Nat.zero_le _
    _ = 10 * N := by simp

theorem expo_support_subset_sVars (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    (expo z N α).support ⊆ sVars z := by
  intro i hi
  rw [Finsupp.mem_support_iff, boxExponentMonomial_apply] at hi
  simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  exact hi (dif_neg h)

theorem mvNorm_pow_bound {σ : Type} (f : MvPolynomial σ ℤ) (β n : ℕ) (hf : mvNorm f ≤ 2 ^ β) :
    mvNorm (f ^ n) ≤ 2 ^ (β * n) :=
  le_trans (PolynomialNormAndLatticeGenerators.mvNorm_pow_le f n)
    (le_trans (Nat.pow_le_pow_left hf n) (by rw [← pow_mul]))

theorem kRel_ge (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 2 ≤ kRel δ := by
  unfold kRel rho
  have h1 : δ ^ 2 ≤ δ ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc δ ^ 2 ≤ δ ^ 10 := h1
    _ ≤ 11 ^ 10 * δ ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)

theorem d0_le (δ γ : ℕ) (hδ : 1024 ≤ δ) : 11 * (kRel δ * γ) ≤ δ ^ 14 * γ := by
  unfold kRel rho
  have h4 : 11 ^ 11 ≤ δ ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
  have : 11 * (11 ^ 10 * δ ^ 10 * γ) = 11 ^ 11 * δ ^ 10 * γ := by ring
  rw [this, show δ ^ 14 = δ ^ 4 * δ ^ 10 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)

theorem count_lt (z δ γ P : ℕ) (hz : z ≤ 10) (hP : P ≤ δ ^ 10) :
    1 * P * (11 * (kRel δ * γ) + 0 * 1 + 1) ^ z < (kRel δ * γ + 1) ^ z * (kRel δ + 1) := by
  have h1 : (11 * (kRel δ * γ) + 0 * 1 + 1) ^ z ≤ 11 ^ 10 * (kRel δ * γ + 1) ^ z := by
    calc (11 * (kRel δ * γ) + 0 * 1 + 1) ^ z ≤ (11 * (kRel δ * γ + 1)) ^ z :=
          Nat.pow_le_pow_left (by omega) z
      _ = 11 ^ z * (kRel δ * γ + 1) ^ z := mul_pow _ _ _
      _ ≤ 11 ^ 10 * (kRel δ * γ + 1) ^ z :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hz)
  have hk : kRel δ = 11 ^ 10 * δ ^ 10 := by unfold kRel rho; rfl
  have hpos : 0 < (kRel δ * γ + 1) ^ z := by positivity
  calc 1 * P * (11 * (kRel δ * γ) + 0 * 1 + 1) ^ z
        ≤ δ ^ 10 * (11 ^ 10 * (kRel δ * γ + 1) ^ z) := by
          rw [one_mul]; exact Nat.mul_le_mul hP h1
    _ = kRel δ * (kRel δ * γ + 1) ^ z := by rw [hk]; ring
    _ < (kRel δ * γ + 1) ^ z * (kRel δ + 1) := by nlinarith

end RamificationBound

open MvPolynomial IsogenyEstimate.G RamificationBound in
theorem E5a_of_E4b (h4 : E4b) : E5a := by
  classical
  intro z δ γ β m u v hz hδ hγ hβ htri hdu hdv hnu hnv
  set k := kRel δ with hk
  let I := (Fin z → Fin (k * γ + 1)) × Fin (k + 1)
  let Ψ : I → MvPolynomial (Fin 10) ℤ := fun ι =>
    monomial (expo z (k * γ) ι.1) (1 : ℤ) * u ^ (k - ι.2.val) * v ^ ι.2.val
  have hdeg : ∀ ι, (Ψ ι).totalDegree ≤ 11 * (k * γ) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc (Ψ ι).totalDegree ≤ (monomial (expo z (k * γ) ι.1) (1 : ℤ)).totalDegree +
          (k - ι.2.val) * u.totalDegree + ι.2.val * v.totalDegree := by
          refine le_trans (totalDegree_mul _ _) (add_le_add (le_trans (totalDegree_mul _ _)
            (add_le_add le_rfl (totalDegree_pow _ _))) (totalDegree_pow _ _))
      _ ≤ 10 * (k * γ) + (k - ι.2.val) * γ + ι.2.val * γ := by
          gcongr
          exact le_trans (totalDegree_monomial_le _ _) (expo_sum_le_ten_mul _ _ _)
      _ = 10 * (k * γ) + (k - ι.2.val + ι.2.val) * γ := by ring
      _ = 11 * (k * γ) := by rw [Nat.sub_add_cancel hi]; ring
  have hnorm : ∀ ι, mvNorm (Ψ ι) ≤ 2 ^ (β * k) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc mvNorm (Ψ ι) ≤ mvNorm (monomial (expo z (k * γ) ι.1) (1 : ℤ)) *
          mvNorm (u ^ (k - ι.2.val)) * mvNorm (v ^ ι.2.val) :=
          le_trans (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _)
            (Nat.mul_le_mul_right _ (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _))
      _ ≤ 1 * 2 ^ (β * (k - ι.2.val)) * 2 ^ (β * ι.2.val) := by
          gcongr
          · rw [PolynomialNormAndLatticeGenerators.mvNorm_monomial]; rfl
          · exact mvNorm_pow_bound _ _ _ hnu
          · exact mvNorm_pow_bound _ _ _ hnv
      _ = 2 ^ (β * k) := by
          rw [one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  have hmne : ∀ j : Fin 10, z ≤ j.val → m j ≠ 0 := by
    intro j hj h0
    have := (htri j hj).1.1.2
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact this rfl
  have hRel : ∀ j : Fin 10, z ≤ j.val →
      ∑ i ∈ (Polynomial.C (m j)).support, mvNorm ((Polynomial.C (m j)).coeff i) ≤ 2 ^ (β * k) := by
    intro j hj
    rw [Polynomial.support_C (hmne j hj), Finset.sum_singleton, Polynomial.coeff_C_zero]
    refine le_trans (htri j hj).2.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (kRel_ge δ hδ) (Nat.le_mul_of_pos_left _ hβ)
  have hP : ∏ j ∈ upSet (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree ≤ δ ^ 10 := by
    calc ∏ j ∈ upSet (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree
          ≤ δ ^ (upSet (n := 10) z).card := by
          refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
          rw [Polynomial.coeff_C_zero]
          exact (htri j (Finset.mem_filter.mp hj).2).2.1
      _ ≤ δ ^ 10 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard : Fintype.card I = (k * γ + 1) ^ z * (k + 1) := by
    simp [I, Fintype.card_prod]
  obtain ⟨w, hw0, hwb, A, hMeanInnerSubDegree, -, hrel⟩ := h4 10 z 1 0 (11 * (k * γ)) (β * k)
    (fun j => Polynomial.C (m j)) I Ψ
    (fun j hj => by rw [Polynomial.coeff_C_zero]; exact (htri j hj).1)
    (fun j _ i hi => by
      rw [Polynomial.coeff_C, if_neg (by omega)]; simp)
    hdeg hnorm hRel
    (by rw [hcard]; exact count_lt z δ γ _ hz hP)
  have hNu : Fintype.card I + 10 * 1 * (11 * (k * γ) + 0 * 1 + 1) ^ 10 ≤ NuRel z δ γ := by
    unfold NuRel
    rw [hcard, ← hk]
    have := d0_le δ γ hδ
    rw [← hk] at this
    gcongr
    omega
  have hB : ∀ ι, |w ι| ≤ (RelationCoeffBound z δ γ β : ℤ) := by
    intro ι
    refine le_trans (hwb ι) ?_
    unfold RelationCoeffBound
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← hk]
    gcongr
  let b : Fin (k + 1) → MvPolynomial (Fin 10) ℤ := fun i =>
    ∑ α : Fin z → Fin (k * γ + 1), monomial (expo z (k * γ) α) (w (α, i))
  have hcoeff : ∀ i α, (b i).coeff (expo z (k * γ) α) = w (α, i) := by
    intro i α
    simp only [b, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ hne
      rw [if_neg]
      exact fun h => hne (boxExponentMonomial_injective z (k * γ) hz h)
    · simp
  refine ⟨b, ?_, ?_, ?_⟩
  · obtain ⟨ι, hι⟩ := Function.ne_iff.mp hw0
    refine ⟨ι.2, fun h0 => hι ?_⟩
    have := hcoeff ι.2 ι.1
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    rfl
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun α _ => ?_)
      by_cases hc : w (α, i) = 0
      · rw [hc, monomial_zero]; simp
      · rw [vars_monomial hc]; exact expo_support_subset_sVars _ _ _
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) (le_trans (expo_sum_le_ten_mul _ _ _) ?_)
      have := d0_le δ γ hδ
      rw [← hk] at this
      omega
    · intro mon
      by_cases hex : ∃ α, expo z (k * γ) α = mon
      · obtain ⟨α, rfl⟩ := hex
        rw [hcoeff]; exact hB _
      · have hex := not_exists.mp hex
        have : (b i).coeff mon = 0 := by
          simp only [b, coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun α _ => if_neg (hex α)
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  · refine ⟨fun j => (A j).coeff 0, fun j => ?_, ?_⟩
    · show ((A j).coeff 0).totalDegree ≤ _
      have := hMeanInnerSubDegree j 0
      have h2 := d0_le δ γ hδ
      rw [← hk] at h2
      omega
    · have h0 := hrel 0 (by norm_num)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      simp only [Polynomial.coeff_mul_C] at h0
      rw [← sub_eq_zero, ← h0]
      congr 1
      simp only [b, Ψ, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

end IsogenyEstimate.E
