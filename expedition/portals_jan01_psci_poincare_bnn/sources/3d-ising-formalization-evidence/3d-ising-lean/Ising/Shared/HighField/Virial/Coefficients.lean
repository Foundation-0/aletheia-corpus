import Ising.Shared.HighField.Virial.Inverse
import Ising.Shared.HighField.Virial.Series

/-!
# The scalar block equation: convergence of the block series (stage K6, part 1)

Let `ζ` be the analytic inverse of the density `ρ(z) = z F_K'(z)` on `|s| < R_K`
(`blockEq_zeta`), and put `W(s) = F_K'(ζ(s))/a` (`blockEq_an_W`): `W` is holomorphic on the
disc, `|W - 1| ≤ 1/7`, and `s = a ζ(s) W(s)`.

Assume the Mayer bridge `n! b_n = aⁿ c_n` (Stage 2) and the formal block-tree identity
`ρ = λ exp(B'(ρ))` (Stage 3) as HYPOTHESES `h2`, `h3`.  Then the Taylor series `Λ̂` of
`Λ = a ζ` is a formal right inverse of the rooted connected series (substitution of convergent
series, `blockEq_series_subst`), so substituting it into the block-tree identity gives
`X = Λ̂ · exp(B̂')`; comparing with `s = Λ(s) W(s)` shows that `exp(B̂')` is the Taylor series of
`W`, hence `B̂' = log(Ŵ)` is the Taylor series of `log W` near `0` and therefore on the whole
disc:

* `blockEq_an_bder_hasSum`: for `|s| < R_K`, `Σ_m S_{m+1,ℤ³} s^m / m! = log W(s)`.

The graph series `B_K'`, defined beforehand by finite graph sums, thus converges on the disc
`|ρ| < a²/32`; no absolute convergence of individual diagrams is asserted.
-/

open Filter Topology Metric
open scoped PowerSeries
open PowerSeries

namespace Ising3D

noncomputable section

/-! ### The function `W = F_K' ∘ ζ / a` -/

/-- `W(s) = F_K'(ζ(s))/a`, the function with `s = a ζ(s) W(s)`. -/
def blockEq_an_W (K : ℝ) (s : ℂ) : ℂ :=
  deriv (hfScalar K) (blockEq_zeta K s) / (blockRed_act K : ℂ)

/-- `|W(s) - 1| ≤ 1/7` on the disc `|s| < R_K`. -/
theorem blockEq_an_W_sub_one_le {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    ‖blockEq_an_W K s - 1‖ ≤ 1 / 7 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have h := blockEq_deriv_hfScalar_sub_le hK (blockEq_zeta_spec hK hs).1.le
  have e : blockEq_an_W K s - 1 =
      (deriv (hfScalar K) (blockEq_zeta K s) - (blockRed_act K : ℂ)) / (blockRed_act K : ℂ) := by
    unfold blockEq_an_W
    field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_le_iff₀ ha0]
  linarith

/-- `W(s)` has positive real part on the disc `|s| < R_K`. -/
theorem blockEq_an_W_re_pos {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    0 < (blockEq_an_W K s).re := by
  have h := blockEq_an_W_sub_one_le hK hs
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  simp only [Complex.sub_re, Complex.one_re] at h1
  linarith [h1.1]

/-- `W(s)` lies in the slit plane on the disc `|s| < R_K`. -/
theorem blockEq_an_W_mem_slitPlane {K : ℝ} (hK : 0 ≤ K) {s : ℂ}
    (hs : ‖s‖ < blockRed_radius K) : blockEq_an_W K s ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (blockEq_an_W_re_pos hK hs))

/-- `W(s) ≠ 0` on the disc `|s| < R_K`. -/
theorem blockEq_an_W_ne_zero {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    blockEq_an_W K s ≠ 0 :=
  Complex.slitPlane_ne_zero (blockEq_an_W_mem_slitPlane hK hs)

/-- `W(0) = 1`. -/
theorem blockEq_an_W_zero {K : ℝ} (hK : 0 ≤ K) : blockEq_an_W K 0 = 1 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  unfold blockEq_an_W
  rw [blockEq_zeta_zero hK, blockEq_deriv_hfScalar_zero hK]
  exact div_self (Complex.ofReal_ne_zero.2 ha0.ne')

/-- `a ζ(s) W(s) = s` on the disc `|s| < R_K`. -/
theorem blockEq_an_mul_W {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    (blockRed_act K : ℂ) * blockEq_zeta K s * blockEq_an_W K s = s := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have h := (blockEq_zeta_spec hK hs).2
  unfold blockEq_density at h
  unfold blockEq_an_W
  calc (blockRed_act K : ℂ) * blockEq_zeta K s *
        (deriv (hfScalar K) (blockEq_zeta K s) / (blockRed_act K : ℂ))
      = blockEq_zeta K s * deriv (hfScalar K) (blockEq_zeta K s) := by field_simp
    _ = s := h

/-- `W` is holomorphic on the disc `|s| < R_K`. -/
theorem blockEq_an_W_differentiableOn {K : ℝ} (hK : 0 ≤ K) :
    DifferentiableOn ℂ (blockEq_an_W K) (ball 0 (blockRed_radius K)) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  intro s hs
  have hs' := mem_ball_zero_iff.1 hs
  have hζ : ‖blockEq_zeta K s‖ < 1 := by linarith [(blockEq_zeta_spec hK hs').1]
  have h1 : DifferentiableAt ℂ (deriv (hfScalar K)) (blockEq_zeta K s) :=
    (hfScalar_analyticOnNhd hK _ (mem_ball_zero_iff.2 hζ)).deriv.differentiableAt
  have h2 : DifferentiableWithinAt ℂ (blockEq_zeta K) (ball 0 (blockRed_radius K)) s :=
    blockEq_zeta_differentiableOn hK s hs
  exact (h1.comp_differentiableWithinAt s h2).div_const _

/-- For `|z| < a/64` the density lies in the disc `|s| < R_K`, and `W(ρ(z)) = F_K'(z)/a`. -/
theorem blockEq_an_W_density {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < blockRed_act K / 64) :
    ‖blockEq_density K z‖ < blockRed_radius K ∧
      blockEq_zeta K (blockEq_density K z) = z ∧
      blockEq_an_W K (blockEq_density K z) =
        deriv (hfScalar K) z / (blockRed_act K : ℂ) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hz' : ‖z‖ ≤ blockRed_act K / 16 := by linarith
  have h1 := blockEq_inv_norm_sub_le hK hz'
  have h2 : ‖blockEq_density K z‖ ≤ ‖blockEq_density K z - (blockRed_act K : ℂ) * z‖ +
      ‖(blockRed_act K : ℂ) * z‖ := by
    have := norm_add_le (blockEq_density K z - (blockRed_act K : ℂ) * z)
      ((blockRed_act K : ℂ) * z)
    rwa [sub_add_cancel] at this
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h2
  have h3 : ‖blockEq_density K z‖ < blockRed_radius K := by
    unfold blockRed_radius
    nlinarith [norm_nonneg z]
  have h4 := blockEq_zeta_density hK hz' h3
  refine ⟨h3, h4, ?_⟩
  unfold blockEq_an_W
  rw [h4]

/-! ### Formal identities -/

/-- `log (exp c) = c` for a complex power series `c` without constant term. -/
theorem blockEq_an_log_subst_exp_subst {c : ℂ⟦X⟧} (hc : constantCoeff c = 0) :
    (PowerSeries.log ℂ).subst ((PowerSeries.exp ℂ).subst c - 1) = c := by
  have h1 : HasSubst c := HasSubst.of_constantCoeff_zero' hc
  have h2 : (PowerSeries.exp ℂ).subst c - 1 = (PowerSeries.exp ℂ - 1).subst c := by
    rw [← coe_substAlgHom h1, map_sub, map_one]
  rw [h2, ← subst_comp_subst_apply HasSubst.exp_sub_one h1, subst_log_exp_sub_one, subst_X h1]

/-- Under the Mayer bridge, the rooted connected series of `ℤ³` has the coefficients
`n b_n / aⁿ`. -/
theorem blockEq_an_coeff_rhoSer {K : ℝ}
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m)
    (k : ℕ) :
    coeff k (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K)) =
      (k : ℝ) * mayerCoeff k K / blockRed_act K ^ k := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [blockRed_rhoSer]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [blockEq_coeff_rhoSer_succ]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have h := h2 m
    rw [Nat.factorial_succ, Nat.cast_mul] at h
    rw [div_eq_div_iff hm (by positivity)]
    push_cast at h ⊢
    linear_combination -h

/-! ### The Taylor series of `Λ = a ζ` and of `W` -/

/-- The Taylor series `Λ̂` of `Λ(s) = a ζ(s)`. -/
def blockEq_an_LamSer (K : ℝ) : ℂ⟦X⟧ :=
  blockEq_series_taylor fun s ↦ (blockRed_act K : ℂ) * blockEq_zeta K s

/-- The Taylor series `Ŵ` of `W`. -/
def blockEq_an_WSer (K : ℝ) : ℂ⟦X⟧ := blockEq_series_taylor (blockEq_an_W K)

/-- `Λ = a ζ` is holomorphic on the disc `|s| < R_K`. -/
theorem blockEq_an_Lam_differentiableOn {K : ℝ} (hK : 0 ≤ K) :
    DifferentiableOn ℂ (fun s ↦ (blockRed_act K : ℂ) * blockEq_zeta K s)
      (ball 0 (blockRed_radius K)) :=
  (blockEq_zeta_differentiableOn hK).const_mul _

/-- `Λ̂` has no constant term. -/
theorem blockEq_an_constantCoeff_LamSer {K : ℝ} (hK : 0 ≤ K) :
    constantCoeff (blockEq_an_LamSer K) = 0 := by
  unfold blockEq_an_LamSer
  rw [blockEq_series_taylor_constantCoeff, blockEq_zeta_zero hK, mul_zero]

/-- `Λ̂` converges absolutely on the disc, with sum `a ζ(s)`. -/
theorem blockEq_an_LamSer_hasSum {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    Summable (fun n ↦ ‖coeff n (blockEq_an_LamSer K)‖ * ‖s‖ ^ n) ∧
      HasSum (fun n ↦ coeff n (blockEq_an_LamSer K) * s ^ n)
        ((blockRed_act K : ℂ) * blockEq_zeta K s) :=
  ⟨blockEq_series_taylor_summable (blockEq_an_Lam_differentiableOn hK) hs,
    blockEq_series_taylor_hasSum (blockEq_an_Lam_differentiableOn hK) hs⟩

/-- `Ŵ` converges absolutely on the disc, with sum `W(s)`. -/
theorem blockEq_an_WSer_hasSum {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    Summable (fun n ↦ ‖coeff n (blockEq_an_WSer K)‖ * ‖s‖ ^ n) ∧
      HasSum (fun n ↦ coeff n (blockEq_an_WSer K) * s ^ n) (blockEq_an_W K s) :=
  ⟨blockEq_series_taylor_summable (blockEq_an_W_differentiableOn hK) hs,
    blockEq_series_taylor_hasSum (blockEq_an_W_differentiableOn hK) hs⟩

/-- `Λ̂ · Ŵ = X`: the formal form of `s = a ζ(s) W(s)`. -/
theorem blockEq_an_LamSer_mul_WSer {K : ℝ} (hK : 0 ≤ K) :
    blockEq_an_LamSer K * blockEq_an_WSer K = X := by
  refine blockEq_series_eq_of_eventually (F := fun s ↦ s) ?_
    (Eventually.of_forall fun s ↦ blockEq_series_hasSum_X s)
  filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with s hs
  have hs' := mem_ball_zero_iff.1 hs
  obtain ⟨hL1, hL2⟩ := blockEq_an_LamSer_hasSum hK hs'
  obtain ⟨hW1, hW2⟩ := blockEq_an_WSer_hasSum hK hs'
  obtain ⟨h1, -, h3⟩ := blockEq_series_mul hL1 hW1
  have h := (blockEq_series_summable_of_norm h1).hasSum
  rw [h3, hL2.tsum_eq, hW2.tsum_eq, blockEq_an_mul_W hK hs'] at h
  exact h

/-! ### Complexified formal series -/

/-- The rooted connected series of `ℤ³` at coupling `K`, with complex coefficients. -/
def blockEq_an_rhoC (K : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.map Complex.ofRealHom (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K))

/-- The block series of `ℤ³` at coupling `K`, with complex coefficients. -/
def blockEq_an_bderC (K : ℝ) : ℂ⟦X⟧ :=
  PowerSeries.map Complex.ofRealHom (blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K))

/-- The coefficients of the complexified block series are the numbers `S_{m+1,ℤ³}/m!`. -/
theorem blockEq_an_coeff_bderC (K : ℝ) (m : ℕ) :
    coeff m (blockEq_an_bderC K) = (blockRed_bderCoeff K m : ℂ) := by
  unfold blockEq_an_bderC
  rw [coeff_map, blockEq_coeff_bderSer_cubic]
  rfl

/-- The complexified block series has no constant term. -/
theorem blockEq_an_constantCoeff_bderC (K : ℝ) : constantCoeff (blockEq_an_bderC K) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, blockEq_an_coeff_bderC, blockEq_bderCoeff_zero,
    Complex.ofReal_zero]

/-- Under the Mayer bridge, the complexified rooted connected series has the coefficients
`n b_n / aⁿ`. -/
theorem blockEq_an_coeff_rhoC {K : ℝ}
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m)
    (k : ℕ) :
    coeff k (blockEq_an_rhoC K) =
      (k : ℂ) * (mayerCoeff k K : ℂ) / (blockRed_act K : ℂ) ^ k := by
  unfold blockEq_an_rhoC
  rw [coeff_map, blockEq_an_coeff_rhoSer h2]
  simp

/-- The complexified rooted connected series has no constant term. -/
theorem blockEq_an_constantCoeff_rhoC (K : ℝ) : constantCoeff (blockEq_an_rhoC K) = 0 := by
  unfold blockEq_an_rhoC
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    blockEq_constantCoeff_rhoSer, map_zero]

/-- Complexification commutes with substitution. -/
theorem blockEq_an_map_subst {f g : ℝ⟦X⟧} (hg : constantCoeff g = 0) :
    PowerSeries.map Complex.ofRealHom (f.subst g) =
      (PowerSeries.map Complex.ofRealHom f).subst (PowerSeries.map Complex.ofRealHom g) :=
  PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hg) f

/-- **`Λ̂` is a formal right inverse of the rooted connected series**: `ρ̂(Λ̂) = X`, the formal
form of `ρ(ζ(s)) = s`. -/
theorem blockEq_an_rhoC_subst_LamSer {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m) :
    (blockEq_an_rhoC K).subst (blockEq_an_LamSer K) = X := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hR := blockEq_radius_pos K
  refine blockEq_series_eq_of_eventually (F := fun s ↦ s) ?_
    (Eventually.of_forall fun s ↦ blockEq_series_hasSum_X s)
  have hsmall := blockEq_series_maj_small (blockEq_an_constantCoeff_LamSer hK)
    (r := blockRed_radius K / 2) (by positivity)
    (blockEq_series_taylor_summable_real (blockEq_an_Lam_differentiableOn hK)
      (by positivity) (by linarith)) (ε := blockRed_act K / 2) (by positivity)
  filter_upwards [hsmall, ball_mem_nhds 0 hR] with s hsm hs
  obtain ⟨hsum, hlt⟩ := hsm
  have hs' := mem_ball_zero_iff.1 hs
  set G : ℝ := ∑' n, ‖coeff n (blockEq_an_LamSer K)‖ * ‖s‖ ^ n with hG
  have hG0 : 0 ≤ G := tsum_nonneg fun n ↦ by positivity
  have hf : Summable fun k ↦ ‖coeff k (blockEq_an_rhoC K)‖ * G ^ k := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
    rw [blockEq_an_coeff_rhoC h2, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha0.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc ‖(k : ℂ) * (mayerCoeff k K : ℂ)‖ * G ^ k ≤ 1 * (blockRed_act K / 2) ^ k :=
          mul_le_mul (blockEq_inv_norm_coeff_le hK k) (pow_le_pow_left₀ hG0 hlt.le k)
            (by positivity) zero_le_one
      _ = (1 / 2) ^ k * blockRed_act K ^ k := by
          rw [one_mul, div_pow, div_pow, one_pow]
          ring
  obtain ⟨-, h⟩ := blockEq_series_subst (f := blockEq_an_rhoC K)
    (blockEq_an_constantCoeff_LamSer hK) hsum hf
  rw [(blockEq_an_LamSer_hasSum hK hs').2.tsum_eq] at h
  have hζ := blockEq_zeta_spec hK hs'
  have hζ1 : ‖blockEq_zeta K s‖ < 1 := by linarith [hζ.1]
  have e : ∑' k, coeff k (blockEq_an_rhoC K) * ((blockRed_act K : ℂ) * blockEq_zeta K s) ^ k =
      s := by
    have h1 := hζ.2
    unfold blockEq_density at h1
    rw [hfScalar_mul_deriv hK hζ1] at h1
    refine Eq.trans (tsum_congr fun k ↦ ?_) h1
    rw [blockEq_an_coeff_rhoC h2, mul_pow]
    field_simp
  rwa [e] at h

/-- **The formal series of `W` is `exp(B̂')`**, under the Mayer bridge and the block-tree
identity: substituting `Λ̂` into `ρ̂ = X exp(B̂'(ρ̂))` gives `X = Λ̂ exp(B̂')`, and `X = Λ̂ Ŵ`. -/
theorem blockEq_an_WSer_eq_exp {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m)
    (h3 : blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K) =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K)).subst
          (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K)))) :
    blockEq_an_WSer K = (PowerSeries.exp ℂ).subst (blockEq_an_bderC K) := by
  have hR0 := blockEq_an_constantCoeff_rhoC K
  have hB0 := blockEq_an_constantCoeff_bderC K
  have hL0 := blockEq_an_constantCoeff_LamSer hK
  have hsR : HasSubst (blockEq_an_rhoC K) := HasSubst.of_constantCoeff_zero' hR0
  have hsL : HasSubst (blockEq_an_LamSer K) := HasSubst.of_constantCoeff_zero' hL0
  have hBR0 : constantCoeff ((blockEq_an_bderC K).subst (blockEq_an_rhoC K)) = 0 :=
    constantCoeff_subst_eq_zero hR0 _ hB0
  have hsBR : HasSubst ((blockEq_an_bderC K).subst (blockEq_an_rhoC K)) :=
    HasSubst.of_constantCoeff_zero' hBR0
  have h3c : blockEq_an_rhoC K =
      X * (PowerSeries.exp ℂ).subst ((blockEq_an_bderC K).subst (blockEq_an_rhoC K)) := by
    have h := congrArg (PowerSeries.map Complex.ofRealHom) h3
    rw [map_mul, PowerSeries.map_X,
      blockEq_an_map_subst (constantCoeff_subst_eq_zero
        (blockEq_constantCoeff_rhoSer _ _ _) _ (blockEq_constantCoeff_bderSer _ _ _)),
      blockEq_an_map_subst (blockEq_constantCoeff_rhoSer _ _ _), map_exp] at h
    exact h
  have key : (X : ℂ⟦X⟧) = blockEq_an_LamSer K * (PowerSeries.exp ℂ).subst (blockEq_an_bderC K) := by
    have h := congrArg (fun p : ℂ⟦X⟧ ↦ p.subst (blockEq_an_LamSer K)) h3c
    rw [blockEq_an_rhoC_subst_LamSer hK h2, subst_mul hsL, subst_X hsL,
      subst_comp_subst_apply hsBR hsL, subst_comp_subst_apply hsR hsL,
      blockEq_an_rhoC_subst_LamSer hK h2, X_subst] at h
    exact h
  have hne : blockEq_an_LamSer K ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact X_ne_zero key
  exact mul_left_cancel₀ hne ((blockEq_an_LamSer_mul_WSer hK).trans key)

/-! ### The block series is the Taylor series of `log W` -/

/-- `Ŵ - 1` is the Taylor series of `W - 1`. -/
theorem blockEq_an_WSer_sub_one {K : ℝ} (hK : 0 ≤ K) :
    blockEq_an_WSer K - 1 = blockEq_series_taylor fun s ↦ blockEq_an_W K s - 1 := by
  have hd : DifferentiableOn ℂ (fun s ↦ blockEq_an_W K s - 1) (ball 0 (blockRed_radius K)) :=
    (blockEq_an_W_differentiableOn hK).sub_const 1
  refine blockEq_series_eq_of_eventually (F := fun s ↦ blockEq_an_W K s - 1) ?_ ?_
  · filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with s hs
    have h := ((blockEq_an_WSer_hasSum hK (mem_ball_zero_iff.1 hs)).2).sub
      (blockEq_series_hasSum_one s)
    refine h.congr_fun fun n ↦ ?_
    rw [map_sub, sub_mul]
  · filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with s hs
    exact blockEq_series_taylor_hasSum hd (mem_ball_zero_iff.1 hs)

/-- The coefficients of the formal logarithm are bounded by `1`. -/
theorem blockEq_an_norm_coeff_log_le (k : ℕ) : ‖coeff k (PowerSeries.log ℂ)‖ ≤ 1 := by
  rw [coeff_log]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hk.ne', ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    rw [div_le_one (by linarith)]
    exact hk'

/-- `Σ_k [X^k] log · u^k = log(1 + u)` for `|u| < 1`. -/
theorem blockEq_an_tsum_log {u : ℂ} (hu : ‖u‖ < 1) :
    ∑' k, coeff k (PowerSeries.log ℂ) * u ^ k = Complex.log (1 + u) := by
  rw [← (Complex.hasSum_taylorSeries_log hu).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [coeff_log]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [hk.ne', ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast]
    ring

/-- Near `0`, the block series sums to `log W`. -/
theorem blockEq_an_bder_hasSum_near {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m)
    (h3 : blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K) =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K)).subst
          (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K)))) :
    ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n ↦ coeff n (blockEq_an_bderC K) * s ^ n)
      (Complex.log (blockEq_an_W K s)) := by
  have hR := blockEq_radius_pos K
  have hd : DifferentiableOn ℂ (fun s ↦ blockEq_an_W K s - 1) (ball 0 (blockRed_radius K)) :=
    (blockEq_an_W_differentiableOn hK).sub_const 1
  have hB : blockEq_an_bderC K =
      (PowerSeries.log ℂ).subst (blockEq_series_taylor fun s ↦ blockEq_an_W K s - 1) := by
    rw [← blockEq_an_WSer_sub_one hK, blockEq_an_WSer_eq_exp hK h2 h3,
      blockEq_an_log_subst_exp_subst (blockEq_an_constantCoeff_bderC K)]
  have h0 : constantCoeff (blockEq_series_taylor fun s ↦ blockEq_an_W K s - 1) = 0 := by
    rw [blockEq_series_taylor_constantCoeff, blockEq_an_W_zero hK, sub_self]
  have hsmall := blockEq_series_maj_small h0 (r := blockRed_radius K / 2) (by positivity)
    (blockEq_series_taylor_summable_real hd (by positivity) (by linarith))
    (ε := 1 / 2) (by norm_num)
  filter_upwards [hsmall, ball_mem_nhds 0 hR] with s hsm hs
  obtain ⟨hsum, hlt⟩ := hsm
  have hs' := mem_ball_zero_iff.1 hs
  set G : ℝ := ∑' n, ‖coeff n (blockEq_series_taylor fun s ↦ blockEq_an_W K s - 1)‖ * ‖s‖ ^ n
    with hG
  have hG0 : 0 ≤ G := tsum_nonneg fun n ↦ by positivity
  have hf : Summable fun k ↦ ‖coeff k (PowerSeries.log ℂ)‖ * G ^ k := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
    calc ‖coeff k (PowerSeries.log ℂ)‖ * G ^ k ≤ 1 * (1 / 2) ^ k :=
          mul_le_mul (blockEq_an_norm_coeff_log_le k) (pow_le_pow_left₀ hG0 hlt.le k)
            (by positivity) zero_le_one
      _ = (1 / 2) ^ k := one_mul _
  obtain ⟨-, h⟩ := blockEq_series_subst (f := PowerSeries.log ℂ) h0 hsum hf
  rw [(blockEq_series_taylor_hasSum hd hs').tsum_eq] at h
  have hu : ‖blockEq_an_W K s - 1‖ < 1 := by
    linarith [blockEq_an_W_sub_one_le hK hs']
  rw [blockEq_an_tsum_log hu, add_sub_cancel] at h
  rw [hB]
  exact h

/-- **Convergence of the block series.** Under the Mayer bridge (`h2`) and the block-tree
identity (`h3`), for every `|s| < R_K = a²/32`:
`Σ_m (S_{m+1,ℤ³}/m!) s^m = log W(s)`, `W(s) = F_K'(ζ(s))/a`. -/
theorem blockEq_an_bder_hasSum {K : ℝ} (hK : 0 ≤ K)
    (h2 : ∀ m : ℕ, ((m + 1).factorial : ℝ) * mayerCoeff (m + 1) K =
      blockRed_act K ^ (m + 1) * blockRed_connSum blockRed_cubicGraph 0 (blockRed_beta K) m)
    (h3 : blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K) =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_cubicGraph 0 (blockRed_beta K)).subst
          (blockRed_rhoSer blockRed_cubicGraph 0 (blockRed_beta K))))
    {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    HasSum (fun m : ℕ ↦ (blockRed_bderCoeff K m : ℂ) * s ^ m)
      (Complex.log (blockEq_an_W K s)) := by
  have hd : DifferentiableOn ℂ (fun s ↦ Complex.log (blockEq_an_W K s))
      (ball 0 (blockRed_radius K)) :=
    (blockEq_an_W_differentiableOn hK).clog fun s hs ↦
      blockEq_an_W_mem_slitPlane hK (mem_ball_zero_iff.1 hs)
  have heq : blockEq_an_bderC K =
      blockEq_series_taylor fun s ↦ Complex.log (blockEq_an_W K s) := by
    refine blockEq_series_eq_of_eventually (blockEq_an_bder_hasSum_near hK h2 h3) ?_
    filter_upwards [ball_mem_nhds 0 (blockEq_radius_pos K)] with s hs
    exact blockEq_series_taylor_hasSum hd (mem_ball_zero_iff.1 hs)
  have h := blockEq_series_taylor_hasSum hd hs
  rw [← heq] at h
  simpa only [blockEq_an_coeff_bderC] using h

end

end Ising3D
