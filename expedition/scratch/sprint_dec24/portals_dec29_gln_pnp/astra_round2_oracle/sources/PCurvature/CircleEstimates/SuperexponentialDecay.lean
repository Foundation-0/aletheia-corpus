import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section
namespace PCurvatureTheory.Circles
open Metric Topology Filter

def jet (f : ℂ → ℂ) (z : ℂ) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ • iteratedDeriv n f z

def Tiny (N : ℕ → ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) : Prop := ∃ V ∈ 𝓝 z, ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ V, ‖f k x‖ ≤ δ ^ N k

def TinyJet (N : ℕ → ℕ) (f : ℕ → ℂ → ℂ) (z : ℂ) : Prop := ∀ w : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ n < w * N k, ‖jet (f k) z n‖ ≤ δ ^ N k

variable {N : ℕ → ℕ} {f g : ℕ → ℂ → ℂ} {a b z : ℂ} {U : Set ℂ} {r C : ℝ}

theorem jet_le {f : ℂ → ℂ} (r₀ : 0 < r) (d : DifferentiableOn ℂ f (closedBall z r)) (h : ∀ x ∈ closedBall z r, ‖f x‖ ≤ C) (n) :
    ‖jet f z n‖ ≤ C / r ^ n := by
  grw [jet, norm_smul, Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n r₀ (d.diffContOnCl_ball subset_rfl)
    fun x hx => h x (sphere_subset_closedBall hx), norm_inv, Complex.norm_natCast]
  exact le_of_eq (by field_simp)

theorem exists_radius (h : U ∈ 𝓝 z) : ∃ r > 0, r ≤ 1 ∧ closedBall z r ⊆ U := by
  obtain ⟨r, r₀, h⟩ := nhds_basis_closedBall.mem_iff.1 h
  exact ⟨min r 1, by positivity, min_le_right _ _, (closedBall_subset_closedBall (min_le_left _ _)).trans h⟩

theorem Tiny.jet (h : Tiny N f z) (hU : U ∈ 𝓝 z) (d : ∀ k, DifferentiableOn ℂ (f k) U) : TinyJet N f z := fun w δ δ₀ => by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨r, r₀, r₁, s⟩ := exists_radius (inter_mem hU hV)
  filter_upwards [h (δ * r ^ w) (by positivity)] with k h n hn
  grw [jet_le r₀ ((d k).mono fun x hx => (s hx).1) fun x hx => h x (s hx).2, div_le_iff₀ (by positivity), mul_pow, ← pow_mul,
    pow_le_pow_of_le_one r₀.le r₁ hn.le]

theorem Tiny.zero : Tiny N (fun _ _ => 0) z := ⟨_, univ_mem, fun δ δ₀ => .of_forall fun k _ _ => by rw [norm_zero]; positivity⟩

theorem Tiny.congr (h : Tiny N f z) (e : ∀ᶠ x in 𝓝 z, ∀ k, f k x = g k x) : Tiny N g z :=
  let ⟨_, hV, h⟩ := h
  ⟨_, inter_mem hV e, fun δ δ₀ => (h δ δ₀).mono fun k h x hx => hx.2 k ▸ h x hx.1⟩

variable (hN : ∀ k, 1 ≤ N k)
include hN

theorem Tiny.of_const (hU : U ∈ 𝓝 z) (C₁ : 1 ≤ C) (h : ∀ δ > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ U, ‖f k x‖ ≤ δ ^ N k * C) : Tiny N f z :=
  ⟨U, hU, fun δ δ₀ => (h (δ / C) (by positivity)).mono fun k h x hx => (h x hx).trans <| by
    calc _ ≤ (δ / C) ^ N k * C ^ N k := by gcongr; exact le_self_pow₀ C₁ (Nat.one_le_iff_ne_zero.1 (hN k))
      _ = _ := by rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]⟩

theorem Tiny.add (hf : Tiny N f z) (hg : Tiny N g z) : Tiny N (fun k x => f k x + g k x) z := by
  obtain ⟨U, hU, hf⟩ := hf
  obtain ⟨V, hV, hg⟩ := hg
  refine .of_const hN (inter_mem hU hV) one_le_two fun δ δ₀ => ?_
  filter_upwards [hf δ δ₀, hg δ δ₀] with k hf hg x hx
  grw [norm_add_le, hf x hx.1, hg x hx.2, mul_two]

theorem Tiny.mul (hf : Tiny N f z) {u : ℂ → ℂ} (hu : ContinuousAt u z) : Tiny N (fun k x => u x * f k x) z := by
  obtain ⟨U, hU, hf⟩ := hf
  refine .of_const hN (C := ‖u z‖ + 1) (inter_mem hU (hu.norm.eventually (ge_mem_nhds (lt_add_one _)))) (by simp) fun δ δ₀ => ?_
  filter_upwards [hf δ δ₀] with k hf x ⟨hx, (l : ‖u x‖ ≤ ‖u z‖ + 1)⟩
  grw [mul_comm, norm_mul, hf x hx, l]

theorem Tiny.sum {ι : Type*} {f : ι → ℕ → ℂ → ℂ} (h : ∀ i, Tiny N (f i) z) (s : Finset ι) : Tiny N (fun k x => ∑ i ∈ s, f i k x) z := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add hN ih

theorem TinyJet.near (h : TinyJet N f a) (r₀ : 0 < r) (r₁ : r ≤ 1) (C₀ : 0 < C) (d : ∀ k, DifferentiableOn ℂ (f k) (closedBall a r))
    (big : ∀ k, ∀ x ∈ closedBall a r, ‖f k x‖ ≤ C ^ N k) (hb : b ∈ ball a (r / 4)) : Tiny N f b := by
  refine .of_const hN (isOpen_ball.mem_nhds hb) one_le_two fun δ δ₀ => ?_
  obtain ⟨w, hw⟩ := exists_pow_lt_of_lt_one (div_pos δ₀ C₀) one_half_lt_one
  filter_upwards [h w δ δ₀] with k h x hx
  refine (Complex.hasSum_taylorSeries_on_ball ((d k).mono ball_subset_closedBall) (ball_subset_ball (by linarith) hx)).norm_le_of_bounded
    (hasSum_geometric_two.mul_left _) fun n => ?_
  rw [smul_comm, ← jet, norm_smul, norm_pow, mul_comm]
  rw [mem_ball_iff_norm] at hx
  rcases lt_or_ge n (w * N k) with l | l
  · grw [h n l, show ‖x - a‖ ≤ 1 / 2 by linarith]
  grw [jet_le r₀ (d k) (big k), show ‖x - a‖ ≤ r * (1 / 2) * (1 / 2) by linarith]
  calc _ = C ^ N k * (1 / 2) ^ n * (1 / 2) ^ n := by rw [mul_pow, mul_pow]; field_simp
    _ ≤ _ := by
      gcongr
      grw [pow_le_pow_of_le_one (by norm_num) one_half_lt_one.le l, pow_mul, hw, ← mul_pow, mul_div_cancel₀ _ C₀.ne']

theorem TinyJet.spread (h : TinyJet N f a) (hU : IsOpen U) (hc : IsPreconnected U) (d : ∀ k, DifferentiableOn ℂ (f k) U) {B : ℂ → ℝ}
    (hB : ContinuousOn B U) (big : ∀ k x, ‖f k x‖ ≤ |B x| ^ N k) (ha : a ∈ U) (hb : b ∈ U) : Tiny N f b := by
  refine hc.induction₂' (fun a b => TinyJet N f a → Tiny N f b) (fun z hz => ?_) (fun _ _ _ _ m _ u v h => v ((u h).jet (hU.mem_nhds m) d)) ha hb h
  obtain ⟨r, r₀, r₁, s⟩ := exists_radius (inter_mem (hU.mem_nhds hz) ((hB.continuousAt (hU.mem_nhds hz)).abs.eventually (ge_mem_nhds (lt_add_one _))))
  have {a b} (ha : a ∈ ball z (r / 16)) (hb : b ∈ ball z (r / 16)) (h : TinyJet N f a) : Tiny N f b := by
    rw [mem_ball] at ha hb
    have s := (closedBall_subset_closedBall' (x := a) (ε₁ := r / 2) (by linarith)).trans s
    exact h.near hN (half_pos r₀) (by linarith) (C := |B z| + 1) (by positivity) (fun k => (d k).mono fun x hx => (s hx).1)
      (fun k x hx => (big k x).trans (pow_le_pow_left₀ (abs_nonneg _) (s hx).2 _)) (mem_ball.2 (by linarith [dist_triangle_right b a z]))
  have p : 0 < r / 16 := by positivity
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z p)] with x hx using ⟨this (mem_ball_self p) hx, this hx (mem_ball_self p)⟩

end PCurvatureTheory.Circles
