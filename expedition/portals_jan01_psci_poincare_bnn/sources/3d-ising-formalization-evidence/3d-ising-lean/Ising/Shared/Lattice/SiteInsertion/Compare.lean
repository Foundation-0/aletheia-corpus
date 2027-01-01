import Ising.Shared.Lattice.SiteInsertion.Limits
import Ising.Shared.Lattice.SiteInsertion.Telescope

/-!
# Site insertion, stage S3: Griffiths comparisons of the site factors

For `K ≥ 0` the site factor `q(Γ, y) = 2 cosh^{|N|} K (1 + tanh² K Σ ⟨σσ⟩_Γ)` is compared with
the full factor `Q_R = 2 cosh³ K (1 + tanh² K · S_R)` of the predecessor region `P_R`:

* `q(Γ, y) ≥ 2` always (`siteIns_two_le_q`);
* `q(Γ, y) ≤ Q_R` when `Γ - y ⊆ P_R` (`siteIns_q_le_Q`): the present pairs have smaller
  correlations than in `P_R`, the absent pairs are dropped from a sum of nonnegative terms, and
  `cosh^{|N|} K ≤ cosh³ K`;
* `q(Γ, y) ≥ Q_R` when `P_R ⊆ Γ - y` (`siteIns_Q_le_q`): all three predecessor neighbours are
  present and their correlations dominate those of `P_R`.

The logarithmic form of the telescope and `log Q_R = φ_R` are recorded as well.
-/

open Filter Topology

namespace Ising3D

/-- The marks with directions in a two-element subset `p` of the present directions lie in
the translated region `Γ - y`. -/
theorem siteIns_image_mark_subset_image (Γ : Finset Site) (y : Site) {p : Finset (Fin 3)}
    (hp : p ⊆ siteIns_nbrs Γ y) : p.image siteIns_mark ⊆ Γ.image (· - y) := by
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_image.2 ⟨y - unitVec d, (Finset.mem_filter.1 (hp hd)).2, ?_⟩
  rw [siteIns_mark, sub_sub_cancel_left]

/-- **Lower bound for every site factor.** For `K ≥ 0`, `q(Γ, y) ≥ 2`. -/
theorem siteIns_two_le_q {K : ℝ} (hK : 0 ≤ K) (Γ : Finset Site) (y : Site) :
    2 ≤ siteIns_q Γ y K := by
  rw [siteIns_q_eq]
  have hpow : 1 ≤ Real.cosh K ^ (siteIns_nbrs Γ y).card := one_le_pow₀ (Real.one_le_cosh K)
  have hnn : 0 ≤ ∑ p ∈ (siteIns_nbrs Γ y).powersetCard 2, siteIns_corr (Γ.image (· - y)) K p :=
    Finset.sum_nonneg fun p hp ↦ siteIns_corr_nonneg hK
      (siteIns_image_mark_subset_image Γ y (Finset.mem_powersetCard.1 hp).1)
  have h1 : 1 ≤ 1 + Real.tanh K ^ 2 *
      ∑ p ∈ (siteIns_nbrs Γ y).powersetCard 2, siteIns_corr (Γ.image (· - y)) K p :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnn)
  nlinarith [mul_le_mul hpow h1 zero_le_one (zero_le_one.trans hpow)]

/-- Every site factor is positive (`K ≥ 0`). -/
theorem siteIns_q_pos {K : ℝ} (hK : 0 ≤ K) (Γ : Finset Site) (y : Site) :
    0 < siteIns_q Γ y K :=
  zero_lt_two.trans_le (siteIns_two_le_q hK Γ y)

/-- **Upper comparison.** For `K ≥ 0` and `R ≥ 1`, if the translated region `Γ - y` lies in
the predecessor region `P_R`, then `q(Γ, y) ≤ Q_R = 2 cosh³ K (1 + tanh² K · S_R)`. -/
theorem siteIns_q_le_Q {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) {Γ : Finset Site} {y : Site}
    (h : ∀ x ∈ Γ, x - y ∈ siteIns_pred R) :
    siteIns_q Γ y K ≤ siteIns_Q K (siteIns_S R K) := by
  rw [siteIns_q_eq, siteIns_Q, siteIns_S_eq_sum]
  set N := siteIns_nbrs Γ y with hN
  have hc1 : 1 ≤ Real.cosh K := Real.one_le_cosh K
  have hcard : N.card ≤ 3 := (Finset.card_le_univ N).trans (by simp)
  have hpow : Real.cosh K ^ N.card ≤ Real.cosh K ^ 3 := pow_le_pow_right₀ hc1 hcard
  have hsub : Γ.image (· - y) ⊆ siteIns_pred R := Finset.image_subset_iff.2 h
  have hmem : ∀ p ∈ N.powersetCard 2, p.image siteIns_mark ⊆ Γ.image (· - y) := fun p hp ↦
    siteIns_image_mark_subset_image Γ y (Finset.mem_powersetCard.1 hp).1
  have hnn : 0 ≤ ∑ p ∈ N.powersetCard 2, siteIns_corr (Γ.image (· - y)) K p :=
    Finset.sum_nonneg fun p hp ↦ siteIns_corr_nonneg hK (hmem p hp)
  have hsum : ∑ p ∈ N.powersetCard 2, siteIns_corr (Γ.image (· - y)) K p ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2, siteIns_corr (siteIns_pred R) K p :=
    (Finset.sum_le_sum fun p hp ↦ siteIns_corr_mono hK hsub (hmem p hp)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.subset_univ N)) fun p _ _ ↦
        siteIns_corr_nonneg hK (siteIns_image_mark_subset_pred hR p))
  have hfac : 1 + Real.tanh K ^ 2 * ∑ p ∈ N.powersetCard 2,
      siteIns_corr (Γ.image (· - y)) K p ≤
      1 + Real.tanh K ^ 2 * ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        siteIns_corr (siteIns_pred R) K p := by
    linarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (Real.tanh K))]
  have hfac0 : 0 ≤ 1 + Real.tanh K ^ 2 * ∑ p ∈ N.powersetCard 2,
      siteIns_corr (Γ.image (· - y)) K p := by
    linarith [mul_nonneg (sq_nonneg (Real.tanh K)) hnn]
  have hpow0 : 0 ≤ 2 * Real.cosh K ^ 3 := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow zero_le_two) hfac hfac0 hpow0

/-- **Lower comparison.** For `K ≥ 0` and `R ≥ 1`, if the translated region `Γ - y` contains
the predecessor region `P_R`, then `q(Γ, y) ≥ Q_R = 2 cosh³ K (1 + tanh² K · S_R)`. -/
theorem siteIns_Q_le_q {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) {Γ : Finset Site} {y : Site}
    (h : ∀ x ∈ siteIns_pred R, x + y ∈ Γ) :
    siteIns_Q K (siteIns_S R K) ≤ siteIns_q Γ y K := by
  have hN : siteIns_nbrs Γ y = Finset.univ := by
    refine Finset.filter_true_of_mem fun d _ ↦ ?_
    rw [← siteIns_mark_add]
    exact h _ (siteIns_mark_mem_pred hR d)
  have hsub : siteIns_pred R ⊆ Γ.image (· - y) := fun x hx ↦
    Finset.mem_image.2 ⟨x + y, h x hx, add_sub_cancel_right x y⟩
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        siteIns_corr (siteIns_pred R) K p ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
        siteIns_corr (Γ.image (· - y)) K p :=
    Finset.sum_le_sum fun p _ ↦
      siteIns_corr_mono hK hsub (siteIns_image_mark_subset_pred hR p)
  rw [siteIns_q_eq, hN, Finset.card_univ, Fintype.card_fin, siteIns_Q, siteIns_S_eq_sum]
  have hpow0 : 0 ≤ 2 * Real.cosh K ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpow0
  linarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (Real.tanh K))]

/-- `Q(s)` is nondecreasing in `s`. -/
theorem siteIns_Q_mono (K : ℝ) {s s' : ℝ} (h : s ≤ s') : siteIns_Q K s ≤ siteIns_Q K s' := by
  unfold siteIns_Q
  have hpow0 : 0 ≤ 2 * Real.cosh K ^ 3 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpow0
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (Real.tanh K))]

/-- `Q(s) > 0` for `s ≥ 0`. -/
theorem siteIns_Q_pos (K : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < siteIns_Q K s := by
  unfold siteIns_Q
  have h1 : (0 : ℝ) < 1 + Real.tanh K ^ 2 * s :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs))
  have h2 : (0 : ℝ) < 2 * Real.cosh K ^ 3 := by
    have := Real.cosh_pos K
    positivity
  exact mul_pos h2 h1

/-- `log Q(s) = log 2 + 3 log cosh K + log(1 + tanh² K · s)` for `s ≥ 0`. -/
theorem siteIns_log_Q (K : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Real.log (siteIns_Q K s) =
      Real.log 2 + 3 * Real.log (Real.cosh K) + Real.log (1 + Real.tanh K ^ 2 * s) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have h1 : (1 : ℝ) + Real.tanh K ^ 2 * s ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hs))).ne'
  rw [siteIns_Q, Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 3 hc)) h1,
    Real.log_mul two_ne_zero (pow_ne_zero 3 hc), Real.log_pow]
  norm_num

/-- `log Q(S_R) = φ_R` for `K ≥ 0` and `R ≥ 1`. -/
theorem siteIns_log_Q_S {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    Real.log (siteIns_Q K (siteIns_S R K)) = siteIns_phi R K :=
  siteIns_log_Q K (siteIns_S_mono hK hR le_rfl).1

/-- **The site telescope, logarithmic form.** For `K ≥ 0` and every finite region `Λ`,
`log Z_Λ = Σ_{y ∈ Λ} log q(Λ_{<y}, y)`. -/
theorem siteIns_log_partitionFn_eq_sum {K : ℝ} (hK : 0 ≤ K) (Λ : Finset Site) :
    Real.log (partitionFn Λ (fun _ ↦ K) 0) =
      ∑ y ∈ Λ, Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) := by
  rw [siteIns_telescope, Real.log_prod fun y _ ↦ (siteIns_q_pos hK _ y).ne']

end Ising3D
