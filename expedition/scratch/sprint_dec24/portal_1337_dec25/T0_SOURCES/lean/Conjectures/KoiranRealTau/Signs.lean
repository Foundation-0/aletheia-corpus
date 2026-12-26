import Conjectures.KoiranRealTau.Counting
import Conjectures.KoiranRealTau.Encode

/-!
# Signs of the finite differences at the test points
-/

namespace KoiranRealTau

open Real Finset Filter Topology

noncomputable section

lemma hstep_tendsto : Tendsto hstep atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h1 : Tendsto (fun M : ℕ => 1 + 1 / (M : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    have h2 := (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp h1
    simp only [add_zero, Real.log_one] at h2
    refine h2.congr fun M => ?_
    simp [hstep]
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have : (0 : ℝ) < M := by exact_mod_cast hM
    exact Real.log_pos (by simp; positivity)

lemma sgR_sign (n : ℕ) (t : ℝ) (hD : (iteratedDeriv n g (t : ℂ)).re ≠ 0) :
    ∀ᶠ M : ℕ in atTop, 0 < SgR n M t * (iteratedDeriv n g (t : ℂ)).re := by
  have h1 := (Sg_tendsto n t).comp hstep_tendsto
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have h3 := h2.mul_const (iteratedDeriv n g (t : ℂ)).re
  have hpos : 0 < (iteratedDeriv n g (t : ℂ)).re * (iteratedDeriv n g (t : ℂ)).re :=
    mul_self_pos.2 hD
  have h4 := h3.eventually (lt_mem_nhds hpos)
  filter_upwards [h4, hstep_tendsto.eventually self_mem_nhdsWithin] with M hM hh
  have hh' : 0 < hstep M := hh
  simp only [Function.comp_def, Sg_eq] at hM
  have e : ((((hstep M) ^ n : ℝ) : ℂ)⁻¹ * ((SgR n M t : ℝ) : ℂ)).re =
      ((hstep M) ^ n)⁻¹ * SgR n M t := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have e2 : (∑ i ∈ range (n + 1), (cw n i : ℝ) * gr (t + i * hstep M)) = SgR n M t := rfl
  rw [e2, e] at hM
  have hp : 0 < ((hstep M) ^ n) := pow_pos hh' n
  have : 0 < ((hstep M) ^ n) * (((hstep M) ^ n)⁻¹ * SgR n M t * (iteratedDeriv n g (t : ℂ)).re) :=
    mul_pos hp hM
  calc (0 : ℝ) < _ := this
    _ = _ := by field_simp

lemma pair_sign {n m j : ℕ} (hD1 : (-1 : ℝ) ^ m * (iteratedDeriv n g (((tpt n j m : ℝ)) : ℂ)).re < 0)
    (hD2 : (-1 : ℝ) ^ (m + 1) * (iteratedDeriv n g (((tpt n j (m + 1) : ℝ)) : ℂ)).re < 0)
    (S1 S2 : ℝ)
    (h1 : 0 < S1 * (iteratedDeriv n g (((tpt n j m : ℝ)) : ℂ)).re)
    (h2 : 0 < S2 * (iteratedDeriv n g (((tpt n j (m + 1) : ℝ)) : ℂ)).re) :
    S1 * S2 < 0 := by
  set d1 := (iteratedDeriv n g (((tpt n j m : ℝ)) : ℂ)).re
  set d2 := (iteratedDeriv n g (((tpt n j (m + 1) : ℝ)) : ℂ)).re
  have hs : ((-1 : ℝ) ^ m * d1) * ((-1 : ℝ) ^ (m + 1) * d2) = -(d1 * d2) := by
    have : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ (m + 1)) = -1 := by
      rw [← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
    calc _ = ((-1 : ℝ) ^ m * (-1) ^ (m + 1)) * (d1 * d2) := by ring
      _ = _ := by rw [this]; ring
  have hp : 0 < ((-1 : ℝ) ^ m * d1) * ((-1 : ℝ) ^ (m + 1) * d2) := mul_pos_of_neg_of_neg hD1 hD2
  have hd : d1 * d2 < 0 := by linarith
  have hprod : 0 < (S1 * d1) * (S2 * d2) := mul_pos h1 h2
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hcon (neg_nonneg.2 hd.le)]

lemma pairs_sign {n : ℕ} (hn : Real.exp 200 ≤ n) :
    ∀ᶠ M : ℕ in atTop, ∀ i ∈ idxSet n (1 / Real.log n) (Jn n),
      SgR n M (tpt n i.1 i.2) * SgR n M (tpt n i.1 (i.2 + 1)) < 0 := by
  have hL := log_ge hn
  have hL0 : 0 < Real.log n := by linarith
  set η : ℝ := 1 / Real.log n with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one hL0]; linarith
  have hη2 : η ≤ 1 / 2 := by
    rw [hη, div_le_div_iff₀ hL0 (by norm_num)]; linarith
  refine (Filter.eventually_all_finset _).2 fun i hi => ?_
  obtain ⟨j, m⟩ := i
  obtain ⟨a1, a2, a3, a4⟩ := mem_idxSet hi
  simp only at a1 a2 a3 a4 ⊢
  have hB1 := hB_of (n := n) (η := η) a1 hη0 hη2 (tpt_close hη1 a3 (by omega))
    (smallness hn a1 a2)
  have hB2 := hB_of (n := n) (η := η) a1 hη0 hη2 (tpt_close hη1 (j := j) (m := m + 1) (by omega) a4)
    (smallness hn a1 a2)
  have s1 := sign_tpt hη1 hη0 hη2 a1 a3 (by omega) hB1
  have s2 := sign_tpt hη1 hη0 hη2 a1 (j := j) (m := m + 1) (by omega) a4 hB2
  have hD1 : (iteratedDeriv n g (((tpt n j m : ℝ)) : ℂ)).re ≠ 0 := by
    intro h; rw [h] at s1; simp at s1
  have hD2 : (iteratedDeriv n g (((tpt n j (m + 1) : ℝ)) : ℂ)).re ≠ 0 := by
    intro h; rw [h] at s2; simp at s2
  filter_upwards [sgR_sign n _ hD1, sgR_sign n _ hD2] with M h1 h2
  exact pair_sign s1 s2 _ _ h1 h2

end

end KoiranRealTau
