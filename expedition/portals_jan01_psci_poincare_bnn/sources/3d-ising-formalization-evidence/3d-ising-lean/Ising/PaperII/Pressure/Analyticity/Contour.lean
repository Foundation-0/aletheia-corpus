import Ising.PaperII.Pressure.Analyticity.LowTemperature
import Ising.Shared.LowTemperature.PolymerExpansion.Main

/-!
# Paper II, stage P2M: normal convergence of the contour expansion, uniformly in the volume

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix C
(`appendices/C-series-expansions.tex`) l.84-91, audit entry C.20: "On a cube of side `L` the
zero-field pressure with plus boundary conditions is `K(3 + 3/L) + L^{-3} log Q_{LLL}(1, y)`. The
contour expansion of the second term converges normally for sufficiently small `|e^{-2K}|`, with
bounds independent of `L`."

The contours of `Λ_L = [0, L)³` are the vertex-connected components of the dual boundaries of the
sets `S ⊆ Λ_L` of minus spins (`combQL_contours L`); a contour `γ` of `|γ|` plaquettes has the
activity `e^{-2K|γ|} = y^{|γ|/2}` (`p2M_contourAct_eq`, `|γ|` is even), and two contours are
incompatible when they share a dual vertex (`combQL_touch`). The contour (cluster) expansion is
`log Q_{LLL}(1, y) = Σ_{n ≥ 1} (1/n!) Σ_{(γ_1, …, γ_n)} φ(γ_1, …, γ_n) ∏_i y^{|γ_i|/2}`
with the Ursell function `φ` of the incompatibility graph.

* `p2M_contourTerm L w n`: the `n`-th term; `p2M_contourAbs L w n`: the same with absolute values,
  that is, the sum of the moduli of all terms indexed by the `n`-tuples of contours;
* `p2M_contourAbs_le`: for `|w| ≤ e^{-26}` (`|e^{-2K}| ≤ e^{-13}`),
  `L^{-3} p2M_contourAbs L w n ≤ e^{-n}`, for every `L ≥ 1`;
* `p2M_contour_expansion` (C.20).

The convergence criterion and the cluster expansion theorem are the library's `combQL_kp_contour`
and `combQL_kp_cluster`.
-/

open Filter Topology Metric

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The `n`-th term of the contour expansion of `log Q_{LLL}(1, w)`:
`(1/n!) Σ φ(γ_1, …, γ_n) ∏_i w^{|γ_i|/2}` over the `n`-tuples of contours of `Λ_L`. -/
def p2M_contourTerm (L : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  combQL_clusterTerm combQL_touch (combQL_contourAct w w) (combQL_contours L) n

/-- The `n`-th term with absolute values:
`(1/n!) Σ |φ(γ_1, …, γ_n)| ∏_i |w|^{|γ_i|/2}`, the sum of the moduli of the terms of the expansion
which are indexed by the `n`-tuples of contours. -/
def p2M_contourAbs (L : ℕ) (w : ℂ) (n : ℕ) : ℝ :=
  combQL_clusterAbs combQL_touch (fun γ ↦ ‖combQL_contourAct w w γ‖) (combQL_contours L) n

end

/-- The activity of a contour is `w^{|γ|/2}`; at `w = e^{-4K}` it is `(e^{-2K})^{|γ|}`. The number
`|γ|` of plaquettes is even and at least `2`. -/
theorem p2M_contourAct_eq (L : ℕ) (γ : Finset (Site × Fin 3)) (hγ : γ ∈ combQL_contours L) :
    (∀ w : ℂ, combQL_contourAct w w γ = w ^ (γ.card / 2)) ∧
      (∀ K : ℂ, combQL_contourAct (Complex.exp (-4 * K)) (Complex.exp (-4 * K)) γ =
        Complex.exp (-2 * K) ^ γ.card) ∧ Even γ.card ∧ 2 ≤ γ.card := by
  obtain ⟨r, hr⟩ := combQL_dirCount_even hγ 0
  obtain ⟨s, hs⟩ := combQL_dirCount_even hγ 1
  obtain ⟨t, ht⟩ := combQL_dirCount_even hγ 2
  have hcard := combQL_card_eq_dirCount γ
  have h1 : ∀ w : ℂ, combQL_contourAct w w γ = w ^ (γ.card / 2) := by
    intro w
    rw [combQL_contourAct, ← pow_add]
    congr 1
    omega
  have heven : Even γ.card := ⟨r + s + t, by omega⟩
  have hne : γ.Nonempty := magGerm_nonempty_of_connected (combQL_mem_contours.1 hγ).1.1
  have hpos := hne.card_pos
  refine ⟨h1, fun K ↦ ?_, heven, ?_⟩
  · obtain ⟨m, hm⟩ := heven
    have h2 : Complex.exp (-4 * K) = Complex.exp (-2 * K) ^ 2 := by
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← pow_mul]
    congr 1
    omega
  · obtain ⟨m, hm⟩ := heven
    omega

/-- The terms of the expansion are at most the terms with absolute values. -/
theorem p2M_norm_contourTerm_le (L : ℕ) (w : ℂ) (n : ℕ) :
    ‖p2M_contourTerm L w n‖ ≤ p2M_contourAbs L w n := by
  rw [p2M_contourTerm, p2M_contourAbs, combQL_kpc_clusterTerm_subtype,
    combQL_kpc_clusterAbs_subtype]
  exact combQL_kpc_norm_clusterTerm_le _ _ n

/-- Monotonicity of the cluster sums: if `x γ ≤ q y γ` on `Λ` with `x ≥ 0`, `q ≥ 0`, then
`clusterAbs x n ≤ q^n clusterAbs y n`. -/
theorem p2M_clusterAbs_le {P : Type*} (inc : P → P → Prop) (x y : P → ℝ) (Λ : Finset P) (q : ℝ)
    (hx : ∀ γ ∈ Λ, 0 ≤ x γ) (hxy : ∀ γ ∈ Λ, x γ ≤ q * y γ) (n : ℕ) :
    combQL_clusterAbs inc x Λ n ≤ q ^ n * combQL_clusterAbs inc y Λ n := by
  have hn : (0 : ℝ) ≤ 1 / (n.factorial : ℝ) := by positivity
  rw [combQL_clusterAbs, combQL_clusterAbs, mul_left_comm (q ^ n)]
  refine mul_le_mul_of_nonneg_left ?_ hn
  rw [Finset.mul_sum _ _ (q ^ n)]
  refine Finset.sum_le_sum fun γ hγ ↦ ?_
  rw [Fintype.mem_piFinset] at hγ
  rw [mul_left_comm (q ^ n)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, x (γ i) ≤ ∏ i, (q * y (γ i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ hx _ (hγ i)) fun i _ ↦ hxy _ (hγ i)
    _ = q ^ n * ∏ i, y (γ i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open Classical in
/-- Under the Kotecký-Preiss criterion every term with absolute values is at most
`Σ_γ |w(γ)| e^{a(γ)}`. -/
theorem p2M_clusterAbs_le_sum {P : Type*} {inc : P → P → Prop} (w : P → ℂ) (a : P → ℝ)
    (Λ : Finset P) (hs : ∀ γ ∈ Λ, ∀ γ' ∈ Λ, inc γ γ' → inc γ' γ)
    (hkp : ∀ γ ∈ Λ, ∑ γ' ∈ Λ.filter (fun γ' ↦ inc γ γ'), ‖w γ'‖ * Real.exp (a γ') ≤ a γ) (n : ℕ) :
    combQL_clusterAbs inc (fun γ ↦ ‖w γ‖) Λ n ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) := by
  have hsum0 : 0 ≤ ∑ γ ∈ Λ, ‖w γ‖ * Real.exp (a γ) :=
    Finset.sum_nonneg fun γ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨-, h3, -⟩ := combQL_kpc_cluster_univ_abs (P := Λ) (inc := fun p q : Λ ↦ inc p q)
    (fun γ ↦ w γ) (fun γ ↦ a γ) (fun p q h ↦ hs p p.2 q q.2 h) (combQL_kpc_kp_subtype w a Λ hkp)
  rw [combQL_kpc_clusterAbs_subtype]
  rcases n with _ | m
  · rw [combQL_kpc_clusterAbs_zero]
    exact hsum0
  rw [combQL_kpc_clusterAbs_succ, ← Finset.sum_coe_sort Λ]
  have hpin : ∀ p : Λ, combQL_pinnedAbs (fun p q : Λ ↦ inc p q) (fun γ : Λ ↦ ‖w γ‖)
      Finset.univ p m ≤ Real.exp (a p) := by
    intro p
    refine le_trans ?_ (h3 p).2
    refine (h3 p).1.le_tsum m fun k _ ↦ ?_
    rw [combQL_pinnedAbs]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  have hle : ∑ p : Λ, ‖w p‖ * combQL_pinnedAbs (fun p q : Λ ↦ inc p q) (fun γ : Λ ↦ ‖w γ‖)
      Finset.univ p m ≤ ∑ p : Λ, ‖w p‖ * Real.exp (a p) :=
    Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpin p) (norm_nonneg _)
  have hnn : 0 ≤ ∑ p : Λ, ‖w p‖ * combQL_pinnedAbs (fun p q : Λ ↦ inc p q)
      (fun γ : Λ ↦ ‖w γ‖) Finset.univ p m := by
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (norm_nonneg _) ?_
    rw [combQL_pinnedAbs]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ ↦
      mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  refine le_trans ?_ hle
  have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  calc 1 / ((m : ℝ) + 1) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 hnn
    _ = _ := one_mul _

/-- **A volume bound for the contour sums**: at `ρ = e^{-24}`,
`Σ_{γ ⊆ Λ_L} ρ^{|γ|/2} e^{|γ|} ≤ L³` for `L ≥ 1`. (Every contour contains one of the `3(L³ + L²)`
bonds meeting the cube, and the sum over the contours containing a given plaquette is at most
`t/(1 - 2304 t)`, `t = e^{-11}`.) -/
theorem p2M_contour_sum_le (L : ℕ) (hL : 1 ≤ L) :
    ∑ γ ∈ combQL_contours L,
      ‖combQL_contourAct (lowTA_rho : ℂ) (lowTA_rho : ℂ) γ‖ * Real.exp γ.card ≤ (L : ℝ) ^ 3 := by
  classical
  set t : ℝ := Real.exp (-11) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 / 13122 := by
    rw [ht, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) lowTA_exp_eleven
  have hterm : ∀ γ ∈ combQL_contours L,
      ‖combQL_contourAct (lowTA_rho : ℂ) (lowTA_rho : ℂ) γ‖ * Real.exp γ.card = t ^ γ.card := by
    intro γ hγ
    obtain ⟨h1, -, ⟨m, hm⟩, -⟩ := p2M_contourAct_eq L γ hγ
    have h2 : γ.card / 2 = m := by omega
    rw [h1, norm_pow, Complex.norm_real, Real.norm_of_nonneg lowTA_rho_pos.le, h2, lowTA_rho, ht,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, hm]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  set E := quickEvalHt_plusBonds (lowT_cube L) with hE
  have hsub : ∀ γ ∈ combQL_contours L, ∃ b ∈ E, b ∈ γ := by
    intro γ hγ
    obtain ⟨⟨hconn, -⟩, T, hT, hTγ⟩ := combQL_mem_contours.1 hγ
    obtain ⟨b, hb⟩ := magGerm_nonempty_of_connected hconn
    refine ⟨b, ?_, hb⟩
    rw [← hTγ, combQL_mem_bdry] at hb
    rw [hE, quickEvalHt_plusBonds, Finset.mem_union, Finset.mem_product, Finset.mem_image]
    by_cases h1 : b.1 ∈ T
    · exact Or.inl ⟨hT h1, Finset.mem_univ _⟩
    · have h2 : b.1 + unitVec b.2 ∈ T := by tauto
      exact Or.inr ⟨(b.1 + unitVec b.2, b.2),
        Finset.mem_product.2 ⟨hT h2, Finset.mem_univ _⟩, by simp⟩
  have hcount : ∑ γ ∈ combQL_contours L, t ^ γ.card ≤
      ∑ b ∈ E, ∑ γ ∈ (combQL_contours L).filter (fun γ ↦ b ∈ γ), t ^ γ.card := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    obtain ⟨b, hb, hbγ⟩ := hsub γ hγ
    have h1 := Finset.single_le_sum (f := fun b ↦ if b ∈ γ then t ^ γ.card else 0)
      (fun b _ ↦ by split_ifs <;> positivity) hb
    simpa only [hbγ, ↓reduceIte] using h1
  refine hcount.trans ?_
  have hone : ∀ b ∈ E, ∑ γ ∈ (combQL_contours L).filter (fun γ ↦ b ∈ γ), t ^ γ.card ≤
      1 / 6 := by
    intro b _
    refine (combQL_sum_animals_le b _ (fun γ hγ ↦ ?_) ht0.le (by linarith)).trans ?_
    · rw [Finset.mem_filter] at hγ
      exact ⟨hγ.2, (combQL_mem_contours.1 hγ.1).1.1⟩
    · rw [div_le_iff₀ (by linarith)]
      linarith
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, hE, noGoJ_lowT_card_plusBonds L hL]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  push_cast
  linarith

/-- **The majorant of the contour expansion, independent of the volume**: for `|w| ≤ e^{-26}`, every
`L ≥ 1` and every `n`, the sum of the moduli of the terms indexed by the `n`-tuples of contours is
at most `e^{-n} L³`. -/
theorem p2M_contourAbs_le (L : ℕ) (hL : 1 ≤ L) (w : ℂ) (hw : ‖w‖ ≤ Real.exp (-26)) (n : ℕ) :
    p2M_contourAbs L w n ≤ Real.exp (-n) * (L : ℝ) ^ 3 := by
  classical
  have hρ : ‖(lowTA_rho : ℂ)‖ ≤ Real.exp (-24) := by
    rw [Complex.norm_real, Real.norm_of_nonneg lowTA_rho_pos.le]
    exact le_rfl
  have h1 := p2M_clusterAbs_le combQL_touch (fun γ ↦ ‖combQL_contourAct w w γ‖)
    (fun γ ↦ ‖combQL_contourAct (lowTA_rho : ℂ) (lowTA_rho : ℂ) γ‖) (combQL_contours L)
    (Real.exp (-1)) (fun γ _ ↦ norm_nonneg _) (fun γ hγ ↦ ?_) n
  · refine h1.trans ?_
    rw [← Real.exp_natCast_mul, mul_neg_one]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (p2M_clusterAbs_le_sum (combQL_contourAct (lowTA_rho : ℂ) (lowTA_rho : ℂ))
      (fun γ ↦ (γ.card : ℝ)) (combQL_contours L) (fun γ _ γ' _ h ↦ combQL_touch_symm h)
      (fun γ _ ↦ combQL_kp_contour L γ hρ hρ le_rfl) n).trans (p2M_contour_sum_le L hL)
  · obtain ⟨h2, -, ⟨m, hm⟩, h3⟩ := p2M_contourAct_eq L γ hγ
    have h4 : γ.card / 2 = m := by omega
    have h5 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    rw [h2, h2, h4, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg lowTA_rho_pos.le]
    calc ‖w‖ ^ m ≤ Real.exp (-26) ^ m := pow_le_pow_left₀ (norm_nonneg w) hw m
      _ ≤ Real.exp (-1) * lowTA_rho ^ m := by
          rw [lowTA_rho, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith

/-- The contour expansion exponentiates to `Q_{LLL}(1, w)`, for `|w| ≤ e^{-24}`. -/
theorem p2M_contour_exp (L : ℕ) (w : ℂ) (hw : ‖w‖ ≤ Real.exp (-24)) :
    Complex.exp (∑' n : ℕ, p2M_contourTerm L w n) = Polynomial.aeval w (p2M_Q1 L) := by
  have hkp := fun γ (_ : γ ∈ combQL_contours L) ↦
    combQL_kp_contour L γ hw hw (le_refl (Real.exp (-24)))
  have h2 : Complex.exp (∑' n : ℕ, p2M_contourTerm L w n) =
      combQL_gasXi combQL_touch (combQL_contourAct w w) (combQL_contours L) := by
    unfold p2M_contourTerm
    refine (combQL_kp_cluster (combQL_contourAct w w) (fun γ ↦ (γ.card : ℝ))
      (combQL_contours L) (fun γ _ γ' _ h ↦ combQL_touch_symm h)
      (fun γ hγ ↦ combQL_touch_self ?_) ?_).2.1
    · exact magGerm_nonempty_of_connected (combQL_mem_contours.1 hγ).1.1
    · exact hkp
  rw [← combQL_aeval_Xi_eq_contourGas] at h2
  have h3 := lowTA_aeval_Xi L (w, w)
  have h4 : Polynomial.aeval w (p2M_Q1 L) = MvPolynomial.aeval ![w, w] (lowT_Xi L) := by
    rw [h3, p2M_Q1_aeval]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [isoFld_half_eq, pow_add]
  rw [h4]
  exact h2

/-- At `w = 0` every term of the contour expansion vanishes. -/
theorem p2M_contourTerm_zero (L n : ℕ) : p2M_contourTerm L 0 n = 0 := by
  rcases n with _ | n
  · rw [p2M_contourTerm, combQL_clusterTerm]
    simp [combQL_ursell_empty]
  · have h2 := (p2M_norm_contourTerm_le L 0 (n + 1)).trans
      (p2M_clusterAbs_le combQL_touch (fun γ ↦ ‖combQL_contourAct (0 : ℂ) 0 γ‖)
        (fun _ ↦ 0) (combQL_contours L) 1 (fun γ _ ↦ norm_nonneg _) (fun γ hγ ↦ by
          obtain ⟨h4, -, -, h5⟩ := p2M_contourAct_eq L γ hγ
          rw [h4, zero_pow (by omega), norm_zero, mul_zero]) (n + 1))
    have h3 : combQL_clusterAbs combQL_touch (fun _ : Finset (Site × Fin 3) ↦ (0 : ℝ))
        (combQL_contours L) (n + 1) = 0 := by
      simp [combQL_clusterAbs]
    rw [h3, mul_zero] at h2
    exact norm_le_zero_iff.1 h2

/-- **Audit C.20** (appendix C, l.84-91). For the cube of side `L ≥ 1` with plus boundary conditions
at zero field:
(1) the pressure is `L^{-3} log Z_L^+(K, 0) = K(3 + 3/L) + L^{-3} log Q_{LLL}(1, y)`, `y = e^{-4K}`;
(2) (normal convergence, with bounds independent of `L`) the contour expansion of the second term,
`L^{-3} Σ_n (1/n!) Σ φ(γ_1, …, γ_n) ∏_i w^{|γ_i|/2}`, has in the disk `|w| ≤ e^{-26}`, that is
`|e^{-2K}| ≤ e^{-13}`, the summable majorant `Σ_n e^{-n}`, the same for every `L`: the moduli of the
terms indexed by the `n`-tuples of contours add up to at most `e^{-n}` after division by `L³`;
(3) for `|w| < e^{-26}` its sum is `L^{-3} log Q_{LLL}(1, w)`, the branch `p2M_gL L` of the
logarithm which vanishes at `w = 0`; at real `0 ≤ y < e^{-26}` it is the real number
`L^{-3} log Q_{LLL}(1, y)`. -/
theorem p2M_contour_expansion :
    (∀ L : ℕ, 1 ≤ L → ∀ K : ℝ, Real.log (isoFld_Z L K 0) / (L : ℝ) ^ 3 =
      K * (3 + 3 / (L : ℝ)) +
        Real.log (Polynomial.aeval (exAE_y K) (p2M_Q1 L)) / (L : ℝ) ^ 3) ∧
    ((Summable fun n : ℕ ↦ Real.exp (-n)) ∧
      ∀ L : ℕ, 1 ≤ L → ∀ w : ℂ, ‖w‖ ≤ Real.exp (-26) → ∀ n : ℕ,
        ‖p2M_contourTerm L w n / (L : ℂ) ^ 3‖ ≤ p2M_contourAbs L w n / (L : ℝ) ^ 3 ∧
          p2M_contourAbs L w n / (L : ℝ) ^ 3 ≤ Real.exp (-n)) ∧
    ∀ L : ℕ, 1 ≤ L →
      (∀ w ∈ ball (0 : ℂ) (Real.exp (-26)),
        HasSum (fun n : ℕ ↦ p2M_contourTerm L w n / (L : ℂ) ^ 3) (p2M_gL L w)) ∧
      ∀ y : ℝ, 0 ≤ y → y < Real.exp (-26) →
        HasSum (fun n : ℕ ↦ p2M_contourTerm L (y : ℂ) n / (L : ℂ) ^ 3)
          ((Real.log (Polynomial.aeval y (p2M_Q1 L)) / (L : ℝ) ^ 3 : ℝ) : ℂ) := by
  have hsumm : Summable fun n : ℕ ↦ Real.exp (-n) := Real.summable_exp_neg_nat
  have h26 : Real.exp (-26) < lowTA_rho := Real.exp_lt_exp.2 (by norm_num)
  have hbound : ∀ L : ℕ, 1 ≤ L → ∀ w : ℂ, ‖w‖ ≤ Real.exp (-26) → ∀ n : ℕ,
      ‖p2M_contourTerm L w n / (L : ℂ) ^ 3‖ ≤ p2M_contourAbs L w n / (L : ℝ) ^ 3 ∧
        p2M_contourAbs L w n / (L : ℝ) ^ 3 ≤ Real.exp (-n) := by
    intro L hL w hw n
    have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
      positivity
    refine ⟨?_, ?_⟩
    · rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (p2M_norm_contourTerm_le L w n) hL3.le
    · rw [div_le_iff₀ hL3]
      exact p2M_contourAbs_le L hL w hw n
  have hmain : ∀ L : ℕ, 1 ≤ L → ∀ w ∈ ball (0 : ℂ) (Real.exp (-26)),
      HasSum (fun n : ℕ ↦ p2M_contourTerm L w n / (L : ℂ) ^ 3) (p2M_gL L w) := by
    intro L hL w hw
    have hLC : (L : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (by omega))
    set f : ℂ → ℂ := fun w ↦ ∑' n : ℕ, p2M_contourTerm L w n / (L : ℂ) ^ 3 with hf
    have hs : ∀ w ∈ ball (0 : ℂ) (Real.exp (-26)),
        Summable fun n : ℕ ↦ p2M_contourTerm L w n / (L : ℂ) ^ 3 := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      exact Summable.of_norm_bounded hsumm fun n ↦
        (hbound L hL w hw.le n).1.trans (hbound L hL w hw.le n).2
    have hfd : DifferentiableOn ℂ f (ball 0 (Real.exp (-26))) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsumm (fun n ↦ ?_) isOpen_ball
        fun n w hw ↦ ?_
      · refine Differentiable.differentiableOn ?_
        unfold p2M_contourTerm combQL_clusterTerm combQL_contourAct
        fun_prop
      · rw [mem_ball_zero_iff] at hw
        exact (hbound L hL w hw.le n).1.trans (hbound L hL w hw.le n).2
    obtain ⟨hg1, hg2, hg3, -, -⟩ := p2M_gL_spec L hL
    have hgd : DifferentiableOn ℂ (p2M_gL L) (ball 0 (Real.exp (-26))) :=
      (hg1.mono (ball_subset_ball h26.le)).differentiableOn
    have hexp : ∀ z ∈ ball (0 : ℂ) (Real.exp (-26)),
        Complex.exp ((L : ℂ) ^ 3 * f z) = Complex.exp ((L : ℂ) ^ 3 * p2M_gL L z) := by
      intro z hz
      rw [hg3 z (ball_subset_ball h26.le hz)]
      rw [mem_ball_zero_iff] at hz
      have hz24 : ‖z‖ ≤ Real.exp (-24) := hz.le.trans h26.le
      have h1 : (L : ℂ) ^ 3 * f z = ∑' n : ℕ, p2M_contourTerm L z n := by
        rw [hf, ← tsum_mul_left]
        exact tsum_congr fun n ↦ mul_div_cancel₀ _ hLC
      rw [h1]
      exact p2M_contour_exp L z hz24
    have h0 : (L : ℂ) ^ 3 * f 0 = (L : ℂ) ^ 3 * p2M_gL L 0 := by
      rw [hg2, hf]
      simp [p2M_contourTerm_zero]
    have heq := p2M_log_unique (fun z ↦ (L : ℂ) ^ 3 * f z) (fun z ↦ (L : ℂ) ^ 3 * p2M_gL L z)
      (Real.exp (-26)) (Real.exp_pos _) (hfd.const_mul _) (hgd.const_mul _) hexp h0 w hw
    rw [← mul_left_cancel₀ hLC heq]
    exact (hs w hw).hasSum
  refine ⟨fun L hL K ↦ (p2M_plus_normalization L hL K).2, ⟨hsumm, hbound⟩,
    fun L hL ↦ ⟨hmain L hL, fun y hy0 hy ↦ ?_⟩⟩
  have hmem : (y : ℂ) ∈ ball (0 : ℂ) (Real.exp (-26)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy0]
    exact hy
  rw [← (p2M_gL_spec L hL).2.2.2.1 y hy0 (hy.trans h26)]
  exact hmain L hL _ hmem

end Ising3D
