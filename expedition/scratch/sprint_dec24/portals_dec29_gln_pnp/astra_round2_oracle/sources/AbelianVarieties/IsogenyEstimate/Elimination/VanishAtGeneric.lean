import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.Elimination.RelationAtGenericPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

namespace RamificationBound

open MvPolynomial IsogenyEstimate.G

theorem card_support_le (p : MvPolynomial (Fin 10) ℤ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 10 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun d : Fin 10 →₀ ℕ => fun i : Fin 10 => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
    (s := p.support) (t := Finset.univ) (fun _ _ => by simp) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using h
  · intro d hd d' hd' hdd
    ext i
    have := congrFun hdd i
    simp only [Fin.mk.injEq] at this
    have h1 : d i ≤ D :=
      le_trans (PolynomialNormAndLatticeGenerators.apply_le_sum d i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd)) hp)
    have h2 : d' i ≤ D :=
      le_trans (PolynomialNormAndLatticeGenerators.apply_le_sum d' i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd')) hp)
    omega

theorem mvNorm_le_card (p : MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : ∀ mon, |p.coeff mon| ≤ (B : ℤ)) :
    mvNorm p ≤ p.support.card * B := by
  unfold mvNorm
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  have := hB d
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem mul_pow_le' (δ n c : ℕ) (hc : c ≤ δ) : c * δ ^ n ≤ δ ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

theorem pow_mono' (δ : ℕ) (hδ : 1 ≤ δ) {a b : ℕ} (h : a ≤ b) : δ ^ a ≤ δ ^ b :=
  Nat.pow_le_pow_right hδ h

theorem relativeCoboundaries_exp_le (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 * 3 + 1) * 10 + NuRel z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * kRel δ) + NuRel z δ 3) ≤
      δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have p1 : ∀ n, 1 ≤ δ ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hk : kRel δ ≤ δ ^ 14 := by
    unfold kRel rho
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h15 : 4 * δ ^ 14 ≤ δ ^ 15 := mul_pow_le' δ 14 4 (by omega)
  have hA2 : kRel δ * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have hA3 : (kRel δ * 3 + 1) ^ z ≤ δ ^ 150 :=
    calc (kRel δ * 3 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left hA2 z
      _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (p1 15) hz
      _ = δ ^ 150 := by rw [← pow_mul]
  have hA4 : kRel δ + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have hA5 : (kRel δ * 3 + 1) ^ z * (kRel δ + 1) ≤ δ ^ 165 :=
    calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul hA3 hA4
      _ = δ ^ 165 := by rw [← pow_add]
  have hA6 : δ ^ 14 * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have hA7 : 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ δ ^ 151 :=
    calc 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ 10 * (δ ^ 15) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA6 10)
      _ = 10 * δ ^ 150 := by rw [← pow_mul]
      _ ≤ δ ^ 151 := mul_pow_le' δ 150 10 (by omega)
  have hNu : NuRel z δ 3 ≤ δ ^ 166 := by
    unfold NuRel
    have a := pow_mono' δ h1 (show 151 ≤ 165 by norm_num)
    have b : 2 * δ ^ 165 ≤ δ ^ 166 := mul_pow_le' δ 165 2 (by omega)
    omega
  have hβ3 : δ ^ 2 * 3 + 3 ≤ δ ^ 3 := by
    have := p1 2
    have : 6 * δ ^ 2 ≤ δ ^ 3 := mul_pow_le' δ 2 6 (by omega)
    omega
  have hβk : (δ ^ 2 * 3 + 3) * kRel δ ≤ δ ^ 17 :=
    calc _ ≤ δ ^ 3 * δ ^ 14 := Nat.mul_le_mul hβ3 hk
      _ = δ ^ 17 := by rw [← pow_add]
  have hS : 2 * ((δ ^ 2 * 3 + 3) * kRel δ) + NuRel z δ 3 ≤ δ ^ 167 := by
    have a := pow_mono' δ h1 (show 17 ≤ 166 by norm_num)
    have b : 3 * δ ^ 166 ≤ δ ^ 167 := mul_pow_le' δ 166 3 (by omega)
    omega
  have hE : NuRel z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * kRel δ) + NuRel z δ 3) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul hNu hS
      _ = δ ^ 333 := by rw [← pow_add]
  have hD : (δ ^ 14 * 3 + 1) * 10 ≤ δ ^ 16 := by
    have : 10 * δ ^ 15 ≤ δ ^ 16 := mul_pow_le' δ 15 10 (by omega)
    have := hA6
    nlinarith
  have a := pow_mono' δ h1 (show 16 ≤ 333 by norm_num)
  have b : 2 * δ ^ 333 ≤ δ ^ 334 := mul_pow_le' δ 333 2 (by omega)
  have c := pow_mono' δ h1 (show 334 ≤ 20000 by norm_num)
  omega

theorem r0_eq : r0 ℤ = C 2 * (X 0 * X 0 * X 1) + (C (-2) * (X 0 * X 1) + C (-1)) := by
  unfold r0 VariableL VariableA
  simp only [map_neg, map_ofNat, map_one]
  ring

theorem mvNorm_X' {σ : Type} (i : σ) : mvNorm (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, PolynomialNormAndLatticeGenerators.mvNorm_monomial]; rfl

theorem r0_norm : mvNorm (r0 ℤ) ≤ 5 := by
  rw [r0_eq]
  have hX : ∀ i : Fin 5, mvNorm (X i : MvPolynomial (Fin 5) ℤ) ≤ 1 := fun i => (mvNorm_X' i).le
  have m1 : mvNorm (X 0 * X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
    refine le_trans (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _) ?_
    refine le_trans (Nat.mul_le_mul (le_trans (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _)
      (Nat.mul_le_mul (hX 0) (hX 0))) (hX 1)) (by norm_num)
  have m2 : mvNorm (X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 :=
    le_trans (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _) (le_trans (Nat.mul_le_mul (hX 0) (hX 1)) (by norm_num))
  refine le_trans (PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _) ?_
  refine le_trans (Nat.add_le_add (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _) (PolynomialNormAndLatticeGenerators.mvNorm_add_le _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (le_of_eq (PolynomialNormAndLatticeGenerators.mvNorm_C _)) m1)
    (Nat.add_le_add (PolynomialNormAndLatticeGenerators.mvNorm_mul_le _ _) (le_of_eq (PolynomialNormAndLatticeGenerators.mvNorm_C _)))) ?_
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul (le_of_eq (PolynomialNormAndLatticeGenerators.mvNorm_C _)) m2) _) _) ?_
  norm_num

theorem r0_deg : (r0 ℤ).totalDegree ≤ 3 := by
  rw [r0_eq]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans (totalDegree_add _ _) (max_le ?_ ?_)))
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_X]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_X]
  · simp

end RamificationBound

open MvPolynomial IsogenyEstimate.G RamificationBound in
theorem E5d_of_E5b (h5 : E5b) : E5d := by
  classical
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hst hgeneric Kf _ _ η hgen
  obtain ⟨hz, hlp, hx, htri, hm⟩ := hst
  have hdesc : ∀ G : MvPolynomial (Fin 10) ℤ, aeval η G = 0 → aeval ξ G = 0 := fun G h => by
    have := hgen.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G) (by rwa [aeval_map_algebraMap])
    rwa [aeval_map_algebraMap] at this
  have hyξ : (fun i : Fin 5 => aeval ξ (lam (Fin.castAdd 5 i))) = y := by
    funext i; rw [hx]; exact Fin.append_left y q i
  have hqξ : (fun i : Fin 5 => aeval ξ (lam (Fin.natAdd 5 i))) = q := by
    funext i; rw [hx]; exact Fin.append_right y q i
  have key : ∀ V : MvPolynomial (Fin 10) ℤ, V.totalDegree ≤ 3 → mvNorm V ≤ 2 ^ (δ ^ 2 * 3 + 3) →
      aeval ξ V = 0 → aeval η V = 0 := by
    intro V hdV hnV hξV
    by_contra hηV
    obtain ⟨b, hb0, hb, hsum⟩ := h5 F Kf z δ 3 (δ ^ 2 * 3 + 3) ξ m η V hz hδ (by norm_num)
      (by omega) htri hgen hdV hnV hηV
    have h1 : aeval η (∑ i : Fin (kRel δ + 1), b i * V ^ (i : ℕ)) = 0 := by
      rw [map_sum]; simpa only [map_mul, map_pow] using hsum
    have h2 := hdesc _ h1
    rw [map_sum, Fin.sum_univ_succ] at h2
    simp only [map_mul, map_pow, hξV, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h2
    refine hgeneric (b 0) hb0 (hb 0).1 ⟨?_, ?_⟩ h2
    · unfold Theta
      exact le_trans (hb 0).2.1 (le_trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (show 14 ≤ 19999 by norm_num)))
        (by rw [mul_comm]; exact mul_pow_le' δ 19999 3 (by omega)))
    · have hc := card_support_le (b 0) (δ ^ 14 * 3) (hb 0).2.1
      have hn := mvNorm_le_card (b 0) _ (hb 0).2.2
      have he := relativeCoboundaries_exp_le z δ hz hδ
      unfold RelationCoeffBound at hn
      unfold Theta
      have hpow : (δ ^ 14 * 3 + 1) ^ 10 ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 10
      calc mvNorm (b 0) ≤ (δ ^ 14 * 3 + 1) ^ 10 * 2 ^ (NuRel z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * kRel δ) + NuRel z δ 3)) :=
            le_trans hn (Nat.mul_le_mul_right _ hc)
        _ ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) * 2 ^ (NuRel z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * kRel δ) + NuRel z δ 3)) := Nat.mul_le_mul_right _ hpow
        _ ≤ 2 ^ (δ ^ 20000) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he
  have hbound : ∀ P : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, ∃ j, P i = lam j) →
      (bind₁ P (r0 ℤ)).totalDegree ≤ 3 ∧ mvNorm (bind₁ P (r0 ℤ)) ≤ 2 ^ (δ ^ 2 * 3 + 3) := by
    intro P hP
    have hdeg : ∀ i, (P i).totalDegree ≤ 1 := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (hlp.1 j).1.totalDegree_le
    have hnrm : ∀ i, mvNorm (P i) ≤ 2 ^ (δ ^ 2) := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (hlp.1 j).2
    obtain ⟨hs1, hs2⟩ := G4subst_holds (Fin 5) (Fin 10) (r0 ℤ) P
    refine ⟨le_trans (hs2 hdeg) r0_deg, le_trans (hs1 _ Nat.one_le_two_pow hnrm) ?_⟩
    calc mvNorm (r0 ℤ) * (2 ^ (δ ^ 2)) ^ (r0 ℤ).totalDegree ≤ 8 * (2 ^ (δ ^ 2)) ^ 3 :=
          Nat.mul_le_mul (le_trans r0_norm (by norm_num))
            (Nat.pow_le_pow_right Nat.one_le_two_pow r0_deg)
      _ = 2 ^ (δ ^ 2 * 3 + 3) := by rw [← pow_mul]; ring
  have hyr : aeval (yAt lam η) (r0 ℤ) = 0 := by
    obtain ⟨hd1, hn1⟩ := hbound (fun i => lam (Fin.castAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ hd1 hn1 (by rw [aeval_bind₁, hyξ]; exact hy.1)
    rwa [aeval_bind₁] at this
  have hqr : aeval (genericQ lam η) (r0 ℤ) = 0 := by
    obtain ⟨hd1, hn1⟩ := hbound (fun i => lam (Fin.natAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ hd1 hn1 (by rw [aeval_bind₁, hqξ]; exact hq.1)
    rwa [aeval_bind₁] at this
  refine ⟨hyr, hqr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : aeval η (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) = 0 := by
      rw [map_sub]; exact h0
    have h2 := hdesc _ h1
    rw [map_sub, hx, hx] at h2
    apply ht
    have e1 : xOf y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : xOf y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [← e1, ← e2]; exact h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.castAdd 5 i)) (D2 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, hyξ] at h2
    exact hy.2 h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.natAdd 5 i)) (D2 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, hqξ] at h2
    exact hq.2 h2
  · intro h0
    have h2 := hdesc _ h0
    unfold Delta at h2
    rw [map_prod] at h2
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => (hm j (Finset.mem_filter.mp hj).2).2) h2

end IsogenyEstimate.E
