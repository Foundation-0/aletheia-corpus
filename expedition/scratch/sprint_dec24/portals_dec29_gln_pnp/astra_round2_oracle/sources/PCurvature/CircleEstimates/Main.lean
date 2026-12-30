import PCurvature.CircleEstimates.SuperexponentialDecay
import PCurvature.DifferentialEquations.Main
import PCurvature.Basic.FundamentalMatrix
import PCurvature.TameSystems.Irreducibility
import PCurvature.Germs.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Filter Topology
open scoped PowerSeries
variable {ι : Type} [Fintype ι] {S : Sys ℂ ι}

namespace Circles

def comb (h : Matrix ι ι ℂ[X]) (G : ℂ → Matrix ι ι ℂ) (x : ℂ) : ℂ := ∑ p : ι × ι, (h p.1 p.2).eval x * G x p.1 p.2

theorem comb_le {h : Matrix ι ι ℂ[X]} {N : ℕ} (hN : 1 ≤ N) (d : ∀ a b, (h a b).natDegree ≤ N) (l : ∀ a b n, ‖(h a b).coeff n‖ ≤ 1) (G x) :
    ‖comb h G x‖ ≤ |2 * far x * (1 + ∑ p : ι × ι, ‖G x p.1 p.2‖)| ^ N := by
  have f := far_pos x
  have e (a b) : ‖(h a b).eval x‖ ≤ (2 * far x) ^ N := by
    rw [eval_eq_sum_range' ((d a b).trans_lt N.lt_succ_self)]
    refine (norm_sum_le_of_le _ (n := fun _ => far x ^ N) fun n hn => ?_).trans ?_
    · grw [norm_mul, l, one_mul, norm_pow, norm_le_far, pow_le_pow_right₀ (one_le_far x) (Finset.mem_range_succ_iff.1 hn)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
    gcongr; exact mod_cast N.lt_two_pow_self
  rw [abs_of_pos (by positivity), mul_pow]
  grw [← le_self_pow₀ (a := 1 + ∑ p : ι × ι, ‖G x p.1 p.2‖) (le_add_of_nonneg_right (by positivity)) (by omega : N ≠ 0),
    ← le_add_of_nonneg_left zero_le_one, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun p _ => by grw [norm_mul, e]

variable [DecidableEq ι]

theorem tinyJet_eval (hS : S.Tame) (hI : S.Irred) {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k) {h : ℕ → Matrix ι ι ℂ[X]}
    (d : ∀ k a b, (h k a b).natDegree ≤ N k) (l : ∀ k a b n, ‖(h k a b).coeff n‖ ≤ 1)
    (small : ∀ w : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ n < w * N k, ‖PowerSeries.coeff n (∑ a, ∑ b, (h k a b : ℂ⟦X⟧) * S.fund a b)‖ ≤ δ ^ N k)
    (a b) : TinyJet N (fun k x => (h k a b).eval x) 0 := by
  obtain ⟨P, hP⟩ : ∃ P : Finset ℂ, ∀ z, z ∉ P ↔ S.q.eval z ≠ 0 := ⟨S.q.roots.toFinset, by simp [S.q_ne_zero]⟩
  have h₀ : 0 ∉ P := (hP 0).2 (coeff_zero_eq_eval_zero S.q ▸ S.unit.ne_zero)
  have m₀ := Chart.mem_at h₀
  obtain ⟨M, Y, hY, Y₀⟩ := S.exists_frames h₀ fun z hz => ((hP z).1 hz).isUnit
  have holo (i : Chart P) (g : Matrix ι ι ℂ) (k) : DifferentiableOn ℂ (comb (h k) (Y i · * gᵀ)) i.set :=
    .fun_sum fun p _ => (h k _ _).differentiableOn.mul fun z hz => ((hY.sol hz).mul_const gᵀ _ _).differentiableAt.differentiableWithinAt
  let W (i : Chart P) : Submodule ℂ (Matrix ι ι ℂ) :=
    { carrier := {g | ∀ z ∈ i.set, Tiny N (fun k => comb (h k) (Y i · * gᵀ)) z}
      zero_mem' z _ := Tiny.zero.congr (by simp [comb])
      add_mem' u v z hz := ((u z hz).add hN (v z hz)).congr (by simp [comb, mul_add, Finset.sum_add_distrib])
      smul_mem' c _ u z hz := ((u z hz).mul hN (continuousAt_const (y := c))).congr (by simp [comb, Finset.mul_sum, mul_left_comm]) }
  have mem {i : Chart P} {g z} (hz : z ∈ i.set) (t : TinyJet N (fun k => comb (h k) (Y i · * gᵀ)) z) : g ∈ W i := fun _ =>
    t.spread hN i.isOpen i.convex.isPreconnected (holo i g) ((continuous_const.mul continuous_far).continuousOn.mul (continuousOn_const.add
      (continuousOn_finsetSum _ fun p _ z hz => ((hY.sol hz).mul_const gᵀ _ _).continuousAt.norm.continuousWithinAt)))
      (B := fun x => 2 * far x * (1 + ∑ p : ι × ι, ‖(Y i x * gᵀ) p.1 p.2‖)) (fun k => comb_le (hN k) (d k) (l k) _) hz
  have top : W (.at P 0) = ⊤ := by
    refine Sys.HasMonodromy.eq_top ⟨Y, hY⟩ hS hI h₀ W
      (fun i j ⟨z, hi, hj⟩ g u => mem hj (((u z hi).congr ?_).jet (Chart.mem_nhds hj) (holo j _))) (mem m₀ ?_)
    · filter_upwards [Chart.mem_nhds hi, Chart.mem_nhds hj] with x hi hj k
      simp only [comb, hY.transition hi hj, transpose_mul, mul_assoc]
    have A (a b) : AnalyticAt ℂ (Y (.at P 0) · a b) 0 :=
      DifferentiableOn.analyticAt (fun z hz => (hY.sol hz a b).differentiableAt.differentiableWithinAt) (Chart.mem_nhds m₀)
    have B (p : ℂ[X]) := p.differentiable.analyticAt 0
    have e (k) : ∑ a, ∑ b, (h k a b : ℂ⟦X⟧) * S.fund a b = series (comb (h k) (Y (.at P 0))) := by
      unfold comb
      rw [Germ.series_sum fun p _ => (B _).fun_mul (A _ _)]
      simp [Fintype.sum_prod_type, Germ.series_mul (B _) (A _ _), Germ.series_eval, hY.series_eq h₀, Y₀, one_apply]
    simpa only [TinyJet, jet, e, Germ.coeff_series, transpose_one, mul_one] using small
  have det {z} (hz : z ∈ (Chart.at P 0).set) := (isUnit_iff_isUnit_det _).1 (hY.unit _ z hz)
  have inv : ContinuousAt (fun x => (Y (.at P 0) x)⁻¹) 0 :=
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (det m₀).unit)).comp
      (continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => (hY.sol m₀ a b).continuousAt)
  have t (c) := ((Submodule.eq_top_iff'.1 top (single b c 1)) 0 m₀).mul hN (continuousAt_pi.1 (continuousAt_pi.1 inv c) a)
  refine ((Tiny.sum hN t .univ).congr ?_).jet univ_mem fun k => (h k a b).differentiableOn
  filter_upwards [Chart.mem_nhds m₀] with x hx k
  have e : ((fun a => (h k a b).eval x) ᵥ* Y (.at P 0) x ᵥ* (Y (.at P 0) x)⁻¹) a = (h k a b).eval x := by
    rw [vecMul_vecMul, mul_nonsing_inv _ (det hx), vecMul_one]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans e
  rw [mul_comm]
  simp [comb, Fintype.sum_prod_type, mul_apply, single_apply, ite_and, vecMul, dotProduct]

end Circles

theorem Sys.Tame.three_circles [DecidableEq ι] (hS : S.Tame) (hI : S.Irred) : ∃ w C : ℕ, ∀ N ≥ 1, ∀ (h : Matrix ι ι ℂ[X]) (ε : ℝ), (∀ i j, (h i j).natDegree ≤ N) →
    (∀ n < w * N, ‖PowerSeries.coeff n (∑ i, ∑ j, (h i j : ℂ⟦X⟧) * S.fund i j)‖ ≤ ε) → ∀ i j n, ‖(h i j).coeff n‖ ≤ C ^ N * ε := by
  by_contra! bad
  have (k : ℕ) : ∃ N ≥ 1, ∃ h : Matrix ι ι ℂ[X], (∀ a b, (h a b).natDegree ≤ N) ∧ (∀ a b n, ‖(h a b).coeff n‖ ≤ 1) ∧
      (∀ n < (k + 1) * N, ‖PowerSeries.coeff n (∑ a, ∑ b, (h a b : ℂ⟦X⟧) * S.fund a b)‖ ≤ (1 / (k + 1)) ^ N) ∧
      ∃ a b, ∃ n ≤ N, (h a b).coeff n = 1 := by
    obtain ⟨N, hN, h, ε, d, small, i, j, m, big⟩ := bad (k + 1) (k + 1)
    have : Nonempty ι := ⟨i⟩
    obtain ⟨⟨a, b, n⟩, max⟩ := Finite.exists_max fun p : ι × ι × Fin (N + 1) => ‖(h p.1 p.2.1).coeff p.2.2‖
    set c := (h a b).coeff n
    have l (i j m) : ‖(h i j).coeff m‖ ≤ ‖c‖ := by
      rcases lt_or_ge m (N + 1) with l | l
      exacts [max (i, j, ⟨m, l⟩), by simp [coeff_eq_zero_of_natDegree_lt ((d i j).trans_lt l)]]
    have ε₀ := (norm_nonneg _).trans (small 0 (by positivity))
    replace big := big.trans_le (l i j m)
    have c₀ : 0 < ‖c‖ := big.trans_le' (by positivity)
    refine ⟨N, hN, fun i j => C c⁻¹ * h i j, fun i j => (natDegree_C_mul_le _ _).trans (d i j), fun i j m => ?_, fun m hm => ?_,
      a, b, n, n.is_le, (coeff_C_mul _).trans (inv_mul_cancel₀ (norm_pos_iff.1 c₀))⟩
    · simpa [inv_mul_le_one₀ c₀] using l i j m
    simp only [Polynomial.coe_mul, coe_C, mul_assoc, ← Finset.mul_sum, PowerSeries.coeff_C_mul]
    grw [norm_mul, small m hm, norm_inv, inv_mul_le_iff₀ c₀, ← big, div_pow, one_pow, Nat.cast_succ]
    exact le_of_eq (by field_simp)
  choose N hN h d l small one using this
  have t := Circles.tinyJet_eval hS hI hN d l fun w δ δ₀ => by
    filter_upwards [eventually_ge_atTop w, tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds δ₀)] with k hk le n hn
    grw [small k n (hn.trans_le (by gcongr; omega)), le]
  obtain ⟨k, hk⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => t a b 2 _ one_half_pos).exists
  obtain ⟨a, b, n, hn, e⟩ := one k
  have := hN k
  refine (hk a b n (by omega)).not_gt ?_
  rw [Circles.jet, ← Germ.coeff_series, Germ.series_eval, coeff_coe, e, norm_one]
  exact pow_lt_one₀ (by norm_num) one_half_lt_one (by omega)

end PCurvatureTheory
