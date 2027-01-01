import Ising.Shared.Criticality.MeanField.Average
import Ising.Shared.Criticality.BubbleDivergence.Phi

/-!
# Mean-field bound for the magnetization: the thermodynamic limit and the end game

* `magMF_phi_ge_one`: for `b ≥ β_c`, `φ_o(S) ≥ 1` for every finite `S ∋ o` (translate of
  `bubble_phi_ge_one` and `bubble_summable_twoPoint_of_phi_lt_one`);
* `magMF_box_limit`: the endpoint inequality `magMF_box_ineq` on the boxes `box L`, with
  `U = plusMagM β' h (cube K) 0`, in the limit `L → ∞`:
  `(β' - β_c) h ≤ U (β' (p(β', h) - p(β', 0)) - β_c (p(β_c, h) - p(β_c, 0)))`, `p` the pressure;
* `magMF_close`: the closing algebra;
* `magMF_spontaneousMagnetization_sq_ge`: `1 - β_c / β ≤ M(β)²` for `β ≥ β_c`.
-/

open Finset Filter Topology

namespace Ising3D

/-- `φ_β(S) ≥ 1` for every `β ≥ β_c` and every finite `S ∋ 0`. -/
theorem magMF_bubblePhi_ge_one {β : ℝ} (hβ : criticalCoupling ≤ β) (S : Finset Site)
    (h0 : (0 : Site) ∈ S) : 1 ≤ bubblePhi β S := by
  rcases hβ.lt_or_eq with h | h
  · by_contra hlt
    have hβ0 : 0 ≤ β := criticalCoupling_pos.le.trans h.le
    have hs := bubble_summable_twoPoint_of_phi_lt_one β hβ0 S h0 (not_le.1 hlt)
    have hle : β ≤ sSup {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)} :=
      le_csSup bddAbove_summable_twoPoint ⟨hβ0, hs⟩
    exact absurd hle (not_le.2 h)
  · rw [← h]
    exact bubble_phi_ge_one S h0

/-- Translation covariance of the zero-field two-point function of a finite region:
`⟨σ_{o+a} σ_{x+a}⟩_{S+a} = ⟨σ_o σ_x⟩_S`. -/
theorem magMF_gibbs_pair_translate (S : Finset Site) (b : ℝ) (o x a : Site) :
    gibbs (S.image (· + a)) (fun _ ↦ b) 0 (fun T ↦ spin T (o + a) * spin T (x + a)) =
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x) := by
  have hf : ∀ p q : Site, (fun T : Finset Site ↦ spin T p * spin T q) =
      fun T ↦ ∏ v ∈ symmDiff ({p} : Finset Site) {q}, spin T v := by
    intro p q
    funext T
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  have himg : (symmDiff ({o} : Finset Site) {x}).image (· + a) =
      symmDiff ({o + a} : Finset Site) {x + a} := by
    rw [Finset.image_symmDiff _ _ (add_left_injective a), Finset.image_singleton,
      Finset.image_singleton]
  rw [hf, hf, ← himg]
  exact gibbs_image_add S b _ a

/-- `φ ≥ 1` above the critical coupling, with an arbitrary origin: for `b ≥ β_c` and a finite
set `S ∋ o`, `b Σ_{x ∈ S} Σ_{y ∼ x, y ∉ S} ⟨σ_o σ_x⟩_{S,b,0} ≥ 1` (translate `S` by `-o`). -/
theorem magMF_phi_ge_one {b : ℝ} (hb : criticalCoupling ≤ b) (S : Finset Site) {o : Site}
    (ho : o ∈ S) :
    1 ≤ b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x) := by
  obtain ⟨a, ha⟩ : ∃ a : Site, a = -o := ⟨_, rfl⟩
  have hoa : o + a = 0 := by rw [ha, add_neg_cancel]
  have h0 : (0 : Site) ∈ S.image (· + a) := Finset.mem_image.2 ⟨o, ho, hoa⟩
  have hphi := magMF_bubblePhi_ge_one hb (S.image (· + a)) h0
  have hinj : Function.Injective (· + a : Site → Site) := add_left_injective a
  have hsum : bubblePhi b (S.image (· + a)) = b * ∑ x ∈ S, ∑ _y ∈ bubbleNbrs x \ S,
      gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x) := by
    unfold bubblePhi
    rw [Finset.sum_image fun x _ y _ h ↦ add_right_cancel h]
    refine congrArg (fun r : ℝ ↦ b * r) (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hcard : (bubbleNbrs (x + a) \ S.image (· + a)).card = (bubbleNbrs x \ S).card := by
      rw [← adcs_bubbleNbrs_image_add, ← Finset.image_sdiff _ _ hinj,
        Finset.card_image_of_injective _ hinj]
    have hg : gibbs (S.image (· + a)) (fun _ ↦ b) 0 (fun T ↦ spin T 0 * spin T (x + a)) =
        gibbs S (fun _ ↦ b) 0 (fun T ↦ spin T o * spin T x) := by
      have h := magMF_gibbs_pair_translate S b o x a
      rwa [hoa] at h
    rw [Finset.sum_const, Finset.sum_const, hcard, hg]
  rw [← hsum]
  exact hphi

/-- The boundary of a box is negligible: `Σ_{x ∈ box L} n_ext(x) / |box L| → 0` as all the
sides tend to infinity. -/
theorem magMF_tendsto_boundary_div :
    Tendsto (fun L : Fin 3 → ℕ ↦
      (∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_prod_sub_div_card_box 2
  have hu : Tendsto (fun L : Fin 3 → ℕ ↦ 6 * (1 - ((∏ i, (L i - 2) : ℕ) : ℝ) /
      ((L 0 * L 1 * L 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (ht.const_sub 1).const_mul 6
  refine squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun L ↦
      div_nonneg (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [plusMag_eventually_card_pos] with L hL
    rw [div_le_iff₀ hL]
    have hs := plusMag_sum_adcsNExt_box_le L
    have he : 6 * (1 - ((∏ i, (L i - 2) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) *
        ((L 0 * L 1 * L 2 : ℕ) : ℝ) =
        6 * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - ((∏ i, (L i - 2) : ℕ) : ℝ)) := by
      field_simp
    rw [he]
    exact hs

/-- **The box limit.** For `β' ≥ β_c`, `h ≥ 0` and every `K`, with
`U = plusMagM β' h (cube K) 0` and `p(b, h) = pressure (fun _ ↦ b) h`:
`(β' - β_c) h ≤ U (β' (p(β', h) - p(β', 0)) - β_c (p(β_c, h) - p(β_c, 0)))`. -/
theorem magMF_box_limit {β' h : ℝ} (hβ' : criticalCoupling ≤ β') (hh : 0 ≤ h) (K : ℕ) :
    (β' - criticalCoupling) * h ≤ plusMagM β' h (cube K) 0 *
      (β' * (pressure (fun _ ↦ β') h - pressure (fun _ ↦ β') 0) -
        criticalCoupling * (pressure (fun _ ↦ criticalCoupling) h -
          pressure (fun _ ↦ criticalCoupling) 0)) := by
  have hc0 := criticalCoupling_pos
  have hf : Tendsto (fun L : Fin 3 → ℕ ↦ (β' - criticalCoupling) * h -
      (β' ^ 2 - criticalCoupling ^ 2) / 2 *
        ((∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ))) atTop
      (𝓝 ((β' - criticalCoupling) * h)) := by
    simpa using (magMF_tendsto_boundary_div.const_mul
      ((β' ^ 2 - criticalCoupling ^ 2) / 2)).const_sub ((β' - criticalCoupling) * h)
  have hp : ∀ b h' : ℝ, Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) (fun _ ↦ b) h') / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (pressure (fun _ ↦ b) h')) := fun b h' ↦ tendsto_pressure (fun _ ↦ b) h'
  have hg := ((((hp β' h).sub (hp β' 0)).const_mul β').sub
    (((hp criticalCoupling h).sub (hp criticalCoupling 0)).const_mul criticalCoupling)).const_mul
      (plusMagM β' h (cube K) 0)
  refine le_of_tendsto_of_tendsto hf hg ?_
  filter_upwards [plusMag_eventually_card_pos] with L hL
  have hineq := magMF_box_ineq (box L) hc0 hβ' hh
    (fun b hb h' hh' y hy ↦
      magMF_gibbs_le_plusMagM (hc0.le.trans hb.1) hb.2 hh'.1 hh'.2 (box L) hy K)
    (fun b hb o _ S _ hoS ↦ magMF_phi_ge_one hb.1 S hoS)
  rw [card_box] at hineq
  have hdiv := div_le_div_of_nonneg_right hineq hL.le
  have hne := hL.ne'
  have e1 : (β' - criticalCoupling) * h - (β' ^ 2 - criticalCoupling ^ 2) / 2 *
      ((∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) =
      ((β' - criticalCoupling) * h * ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        (β' ^ 2 - criticalCoupling ^ 2) / 2 * ∑ x ∈ box L, (adcsNExt (box L) x : ℝ)) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    field_simp
  rw [e1]
  refine hdiv.trans (le_of_eq ?_)
  ring

/-- The closing algebra: from `(β - β_c) h ≤ U (β Q - β_c Q_c)`, `Q_c ≥ 0`, `β_c ≥ 0`,
`Q ≤ h U` and `U ≥ 0`, with `β, h > 0`: `1 - β_c / β ≤ U²`. -/
theorem magMF_close {βc β Qc Q h U : ℝ} (hβ : 0 < β) (hh : 0 < h) (hU : 0 ≤ U)
    (hmain : (β - βc) * h ≤ U * (β * Q - βc * Qc)) (hQc : 0 ≤ Qc) (hβc : 0 ≤ βc)
    (hQ : Q ≤ h * U) : 1 - βc / β ≤ U ^ 2 := by
  have h1 : U * (β * Q - βc * Qc) ≤ U * (β * (h * U)) := by
    refine mul_le_mul_of_nonneg_left ?_ hU
    nlinarith [mul_nonneg hβc hQc]
  have h2 : (β - βc) * h ≤ (U ^ 2 * β) * h := by nlinarith
  have h3 : β - βc ≤ U ^ 2 * β := le_of_mul_le_mul_right h2 hh
  have h4 : 1 - βc / β = (β - βc) / β := by field_simp
  rw [h4, div_le_iff₀ hβ]
  exact h3

/-- **Mean-field lower bound for the spontaneous magnetization**: for `β ≥ β_c`,
`1 - β_c / β ≤ M(β)²`. -/
theorem magMF_spontaneousMagnetization_sq_ge {β : ℝ} (hβ : criticalCoupling ≤ β) :
    1 - criticalCoupling / β ≤ spontaneousMagnetization β ^ 2 := by
  have hc0 : 0 < criticalCoupling := criticalCoupling_pos
  have hβ0 : 0 < β := hc0.trans_le hβ
  have hnn : 0 ≤ 1 - criticalCoupling / β := by
    rw [sub_nonneg, div_le_one hβ0]; exact hβ
  set c := Real.sqrt (1 - criticalCoupling / β) with hc
  have hcU : ∀ h, 0 < h → h < 1 → ∀ K, c ≤ plusMagM β h (cube K) 0 := by
    intro h hh _ K
    have hU := magMF_plusMagM_nonneg hβ0.le hh.le K
    have hmain := magMF_box_limit hβ hh.le K
    have hQc : 0 ≤ pressure (fun _ ↦ criticalCoupling) h -
        pressure (fun _ ↦ criticalCoupling) 0 :=
      sub_nonneg.2 (isoPressure_le_pressure_field criticalCoupling h hh.le)
    have hQ := pressure_sub_le_mul_plusMagM hβ0.le hh K
    have hsq := magMF_close hβ0 hh hU hmain hQc hc0.le hQ
    rw [hc]
    exact Real.sqrt_le_iff.2 ⟨hU, hsq⟩
  have hM := le_spontaneousMagnetization_of_plusMagM hβ0.le one_pos hcU
  have hc' : c ^ 2 = 1 - criticalCoupling / β := Real.sq_sqrt hnn
  rw [← hc']
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hM 2

end Ising3D
