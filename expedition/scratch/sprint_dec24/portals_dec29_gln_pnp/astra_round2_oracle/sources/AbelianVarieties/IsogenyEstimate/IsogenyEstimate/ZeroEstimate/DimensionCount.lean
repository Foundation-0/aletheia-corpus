import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount

open MvPowerSeries IsogenyEstimate.TranscendenceArgument IsogenyEstimate.TranscendenceArgument.Z IsogenyEstimate.TranscendenceArgument.CommutingDerivationTaylor IsogenyEstimate.TranscendenceArgument.MinimalPrimeChain

noncomputable section

def reducedMonomial (i : Fin 4) (k : ℕ) : Pol :=
  if k % 2 = 0 then xv i ^ (k / 2) else xv i ^ ((k - 3) / 2) * yv i

def red (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : Pol := ∏ i : ↥J, reducedMonomial i (n i)

theorem mon_eq_red (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : okw J K a b)
    (hb : ∀ i, b i ≤ 1) :
    mon a b = red J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [mon, red, Finset.prod_coe_sort J (fun i => reducedMonomial i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [reducedMonomial]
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
    simp [reducedMonomial]

theorem natDegree_fc_lt_four {l : ℂ} (Λ : Lat l) (i : Fin 4) : (Λ.fc i).natDegree < 4 := by
  have := latticeCubic_natDegree_le (Λ.blk i) (a2 l)
  rw [Lat.fc]
  omega

theorem reduce {l : ℂ} (Λ : Lat l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : Pol →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i))) = 0) :
    ∀ a b, okw J K a b → Ψ (mon a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (red J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → okw J K a b →
      Ψ (mon a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (red J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [mon_eq_red J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have hiJ : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have hbb : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [hbb]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have hmon : mon a b = mon a b' * yv i ^ 2 := by
          rw [hbb, show a = a + 0 by simp, mon_add, ← Pi.single_zero i, mon_single]
          simp
        have hmk : ∀ k : ℕ, k ≤ 3 → Ψ (mon (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (red J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ hiJ)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have hcurve := hΨ (mon a b') i hiJ
        rw [mul_sub, map_sub, sub_eq_zero] at hcurve
        rw [hmon, hcurve, Polynomial.aeval_eq_sum_range' (natDegree_fc_lt_four Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have hk3 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : mon a b' * xv i ^ k = mon (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, mon_add, ← Pi.single_zero i, mon_single]
          simp
        rw [this]
        exact hmk k hk3
  intro a b h
  exact main _ a b rfl h

theorem finrank_red_le (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : Pol →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (red J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (red J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def bxa (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def boxMu {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem boxMu_apply {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    boxMu a ν j = ν j := rfl

theorem boxMu_inj {m : ℕ} (a : Fin m → ℕ) : Function.Injective (boxMu a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← boxMu_apply, ← boxMu_apply, h])

theorem box_weight (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (bxa σ T' k j)) :
    Finsupp.weight (wt σ T') (boxMu (bxa σ T' k) ν) < 4 * k * T' := by
  rw [weight_eq]
  have hterm : ∀ j : Fin m, boxMu (bxa σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [boxMu_apply]
    have hν := (ν j).isLt
    unfold bxa at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => hterm j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hkT : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem box_card (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (bxa σ T' k j)) = k ^ m * T' ^ σ := by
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

end IsogenyEstimate.TranscendenceArgument.ZeroEstimateCount
