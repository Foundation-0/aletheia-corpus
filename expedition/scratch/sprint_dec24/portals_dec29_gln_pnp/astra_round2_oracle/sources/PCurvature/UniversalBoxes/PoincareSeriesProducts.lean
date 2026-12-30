import PCurvature.UniversalBoxes.Defs
import PCurvature.GaussianExtension.Main
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace PCurvatureTheory.Body
open Filter Real Finset
open Fintype (card)

theorem norm_prod_sub_le {α : Type*} (s : Finset α) {a b : α → ℂ} {B η : ℝ} (hB : 1 ≤ B) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hb : ∀ i, ‖b i‖ ≤ B)
    (h : ∀ i, ‖a i - b i‖ ≤ η) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ η * (3 * B) ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s hi ih =>
    have ha : ‖a i‖ ≤ 2 * B := by linarith [norm_sub_norm_le (a i) (b i), h i, hb i]
    have hp : ‖∏ i ∈ s, b i‖ ≤ (3 * B) ^ #s := by rw [norm_prod, ← prod_const]; gcongr with j; linarith [hb j]
    rw [prod_cons, prod_cons, card_cons, ← sub_add_sub_cancel _ (a i * ∏ i ∈ s, b i), ← mul_sub, ← sub_mul]
    exact (norm_add_le_of_le (norm_mul_le_of_le ha ih) (norm_mul_le_of_le (h i) (hp.trans (le_mul_of_one_le_right (by positivity) hB)))).trans
      (le_of_eq (by ring))

theorem exists_eval_le_mul (τ : Type) [Fintype τ] (D : ℕ) : ∃ C : ℕ, ∀ (p : MvPolynomial τ ℂ) (t : τ → ℂ) (c r : ℝ), 1 ≤ r → p.totalDegree ≤ D →
    (∀ m, ‖p.coeff m‖ ≤ c) → ‖t‖ ≤ r → ‖p.eval t‖ ≤ C * (c * r ^ D) := by
  let s := (Finsupp.finite_of_degree_le (σ := τ) D).toFinset
  refine ⟨#s, fun p t c r hr hD hp ht => ?_⟩
  have deg {m} (hm : m ∈ p.support) : m.degree ≤ D := (MvPolynomial.le_totalDegree hm).trans hD
  have := (norm_nonneg _).trans (hp 0)
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le_of_le _ (n := fun _ => c * r ^ D) fun m hm => norm_mul_le_of_le (hp m) (le_trans ?_ (pow_le_pow_right₀ hr (deg hm)))).trans ?_
  · rw [norm_prod, Finsupp.degree_apply, ← prod_pow_eq_pow_sum]
    gcongr with i
    rw [norm_pow]
    gcongr
    exact (norm_le_pi_norm t i).trans ht
  · rw [sum_const, nsmul_eq_mul]
    gcongr
    exact fun m hm => by simpa [s] using deg hm

theorem exists_eval_le (τ : Type) [Fintype τ] (D : ℕ) : ∃ D' > 0, ∀ (p : MvPolynomial τ ℂ) (t : τ → ℂ) (k : ℕ), 0 < k → p.totalDegree ≤ D →
    (∀ m, ‖p.coeff m‖ ≤ 2 ^ k) → ‖t‖ ≤ 2 ^ k → ‖p.eval t‖ ≤ 2 ^ (D' * k) := by
  obtain ⟨C, h⟩ := exists_eval_le_mul τ D
  refine ⟨C + (1 + 1 * D), by omega, fun p t k hk hD hp ht => ?_⟩
  have B := Gain.BoundedByPow.self (Gain.BoundedByPow.two_pow le_rfl hk)
  rw [pow_mul']
  exact (h p t _ _ B.one_le hD hp ht).trans ((Gain.BoundedByPow.nat B.two C).mul (B.mul (B.pow D))).le

theorem const_le_exp (c : ℝ) {δ : ℝ} (h : 0 < δ) : ∀ᶠ N : ℕ in atTop, c ≤ exp (δ * N) :=
  (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)).eventually_ge_atTop c

theorem gain {P : Finset ℂ} {e : ℕ} (h₀ : 0 ∉ P) (he : 0 < e) (ν D : ℕ) (ι σ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty σ]
    [Fintype τ] (h : card τ ≤ 2 * card σ) (G : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ L : ℝ in atTop, ∀ (U : Universal P) (C), U.Good e ν w L C →
      ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ M : Cochain P (Matrix ι ι (MvPolynomial τ ℂ)), IsRep e M →
      (∀ i j a c, (M i j a c).totalDegree ≤ D ∧ ∀ m, ‖(M i j a c).coeff m‖ ≤ exp (δ * N)) →
      ∃ E : Submodule ℂ ((σ → Fin (w * N)) → ℂ), Module.finrank ℂ E ≤ ε * (w * N) ^ card σ ∧
        ∀ t : τ → ℂ, ‖t‖ ≤ 1 → ∀ b : σ → _, (∀ s, b s ∈ U.jets (w * N) N) → ∀ a c : σ → ι, ∃ z ∈ E, ∀ k,
          ‖∏ s, U.value (b s) (fun i j => (M i j).map (MvPolynomial.eval t)) (k s) (a s) (c s) - z k‖ ≤ exp (-G * (w * N)) := by
  classical
  obtain ⟨D', hD, small⟩ := exists_eval_le τ D
  obtain ⟨C, hC, ladder⟩ := Gain.exists_ladder (τ := τ) ι h₀ he (ν + 10) hD
  filter_upwards [Gain.Ladder.gain C σ τ h (G + 1) hε, eventually_ge_atTop 1] with w H hw
  filter_upwards [eventually_ge_atTop (card σ * (3 + C * (C + w)) + (G + 1) * w : ℝ), eventually_ge_atTop 0] with L hL L₀ U _ good
  obtain ⟨δ, hδ, upper⟩ := good.upper
  obtain ⟨C', small'⟩ := exists_eval_le_mul τ D
  refine ⟨min (δ / 2) (log 2), lt_min (half_pos hδ) (log_pos one_lt_two), ?_⟩
  filter_upwards [H, upper ι, eventually_ge_atTop 1, const_le_exp C' (half_pos hδ)] with N H upper hN hC' M hM le
  have rep (t) : IsRep e fun i j => (M i j).map (MvPolynomial.eval t) := hM.map (MvPolynomial.eval t).mapMatrix
  have lad := ladder _ N hN rep (fun i j a b t => (AnalyticOnNhd.eval_mvPolynomial (M i j a b) t trivial).differentiableAt) fun t k hk ht i j a b =>
    small _ t k (by omega) (le i j a b).1 (fun m => ((le i j a b).2 m).trans (by
      rw [← rpow_natCast, rpow_def_of_pos two_pos]; gcongr; exact min_le_right _ _)) ht
  obtain ⟨E, dim, near⟩ := H _ lad
  refine ⟨E, dim, fun t ht b hb a c => ?_⟩
  choose y hy close using fun s => upper _ (rep t) (fun i j a c => (small' _ t _ 1 le_rfl (le i j a c).1 (le i j a c).2 ht).trans (by
    rw [one_pow, mul_one, show δ * N = δ / 2 * N + δ / 2 * N by ring, exp_add]; gcongr; exact min_le_left _ _)) (b s) (hb s) (c s)
  have mem (s) : y s (a s) ∈ {y a | (y ∈ germs (fun i j => (M i j).map (MvPolynomial.eval t)) (pole P · ^ (C * N))) (a)} :=
    ⟨_, Germ.mono (hy s) fun z _ => pow_le_pow_right₀ (one_le_pole P z) (by gcongr), _, rfl⟩
  obtain ⟨z, hz, near⟩ := near t ht _ mem
  refine ⟨z, hz, fun k => ?_⟩
  have N₁ : (1 : ℝ) ≤ N := mod_cast hN
  have w₁ : (1 : ℝ) ≤ w := mod_cast hw
  have := norm_prod_sub_le univ (B := exp (C * (C + w) * N)) (one_le_exp (by positivity)) (exp_nonneg _) (exp_le_one_iff.2 (by nlinarith))
    (fun s => (lad.coeff_le t _ _ (mem s) (k s)).trans <| calc
      _ ≤ exp C ^ (C * N + w * N) := (pow_le_pow_left₀ C.cast_nonneg (by linarith [add_one_le_exp (C : ℝ)]) _).trans
        (pow_le_pow_right₀ (one_le_exp C.cast_nonneg) (by omega))
      _ = _ := by rw [← exp_nat_mul]; push_cast; ring_nf) fun s => close s (a s) (k s)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (this.trans (c := exp (-(G + 1) * (w * N))) ?_) (near k)).trans ?_)
  · calc _ ≤ exp (-L * N) * (exp (3 * N) * exp (C * (C + w) * N)) ^ card σ := by rw [card_univ]; gcongr; linarith [add_one_le_exp (3 * N)]
      _ ≤ _ := by rw [← exp_add, ← exp_nat_mul, ← exp_add, exp_le_exp]; nlinarith
  · rw [show -G * (w * N) = -(G + 1) * (w * N) + w * N by ring, exp_add, ← mul_two]
    gcongr
    nlinarith [add_one_le_exp (w * N : ℝ)]

end PCurvatureTheory.Body
