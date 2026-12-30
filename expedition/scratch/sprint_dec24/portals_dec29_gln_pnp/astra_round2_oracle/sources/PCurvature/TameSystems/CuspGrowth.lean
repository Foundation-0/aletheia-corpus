import PCurvature.TameSystems.LocalFundamentalMatrix
import PCurvature.Cusps.LogarithmicCover
import PCurvature.Basic.FundamentalMatrix
import Mathlib.Data.Set.Finite.List

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PCurvatureTheory
open Matrix Polynomial Filter Topology Complex Cusp
open scoped Matrix.Norms.Operator Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ℂ} {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)}
  {Y : Chart P → ℂ → Matrix ι ι ℂ} {i j : Chart P} {z : ℂ}

namespace TamePoint

theorem exists_const {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    {a Φ Ψ : ℂ → 𝔸} (hΦ : ∀ z ∈ U, IsUnit (Φ z) ∧ HasDerivAt Φ (a z * Φ z) z) (hΨ : ∀ z ∈ U, HasDerivAt Ψ (a z * Ψ z) z) :
    ∃ K, ∀ z ∈ U, Ψ z = Φ z * K := by
  have d (z : ℂ) (hz : z ∈ U) : HasDerivAt (fun z => Ring.inverse (Φ z) * Ψ z) 0 z := by
    obtain ⟨⟨x, e⟩, d⟩ := hΦ z hz
    exact (((hasFDerivAt_ringInverse x).comp_hasDerivAt_of_eq z d e).fun_mul (hΨ z hz)).congr_deriv (by simp [← e, mul_assoc])
  obtain ⟨K, hK⟩ := hU.exists_is_const_of_deriv_eq_zero hc.isPreconnected (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
    fun z hz => (d z hz).deriv
  exact ⟨K, fun z hz => by rw [← hK z hz, Ring.mul_inverse_cancel_left _ _ (hΦ z hz).1]⟩

theorem exists_cusp (hS : S.Tame) (c : Option P) : ∃ u B, u ≠ 0 ∧ Puiseux u B ∧ ∀ τ, ∃ x, HasDerivAt (cover c) x τ ∧
    (u.eval (exp τ))⁻¹ • B.map (eval (exp τ)) = x • (S.q.eval (cover c τ))⁻¹ • S.A.map (eval (cover c τ)) := by
  rcases c with _ | s
  · refine ⟨_, _, reflect_eq_zero_iff.not.2 S.q_ne_zero, hS.2.2, fun τ => ⟨_, (hasDerivAt_exp τ).fun_inv (exp_ne_zero τ), ?_⟩⟩
    have r {f : ℂ[X]} (h : f.natDegree ≤ S.deg) : (reflect S.deg f).eval (exp τ) = exp τ ^ S.deg * f.eval (exp τ)⁻¹ := by
      have := invertibleOfNonzero (inv_ne_zero (exp_ne_zero τ))
      rw [← eval₂_id (p := f), ← eval₂_reflect_mul_pow _ _ _ f h]
      rw [mul_left_comm]; simp
    ext a b
    have : (X * S.A a b).natDegree ≤ S.deg := natDegree_mul_le.trans (by have := S.natDegree_A_lt a b; rw [natDegree_X]; omega)
    simp only [Matrix.smul_apply, Matrix.map_apply, eval_neg, r this, r S.natDegree_q_lt.le, smul_eq_mul, eval_mul, eval_X, cover, point]
    field_simp
  · refine ⟨_, _, (taylor_eq_zero ..).not.2 S.q_ne_zero, hS.2.1 s, fun τ => ⟨_, (hasDerivAt_exp τ).const_add _, ?_⟩⟩
    ext a b
    simp [taylor_eval, cover_some, add_comm, mul_left_comm]

theorem natCast_le_pole_pow (n : ℕ) : n ≤ pole P z ^ n :=
  (natCast_le_far_pow n z).trans (pow_le_pow_left₀ (far_pos z).le (far_le_pole P z) n)

variable (h : S.Frames M Y)
include h

theorem frames_eq (hi : z ∈ i.set) (hj : z ∈ j.set) : Y i z = Y j z * (M i j)ᵀ :=
  funext fun a => (h.glued a hi hj).trans (vecMul_transpose ..).symm

theorem glued_transpose : Glued M fun i z => (Y i z)ᵀ := fun i j z hi hj => by simp [frames_eq h hi hj]

theorem hasDerivAt_frames (hi : z ∈ i.set) : HasDerivAt (Y i) ((S.q.eval z)⁻¹ • S.A.map (eval z) * Y i z) z :=
  hasDerivAt_iff.2 fun a b => by simpa using h.deriv i z hi a b

theorem differentiableAt_inv (hi : z ∈ i.set) : DifferentiableAt ℂ (fun z => (Y i z)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (hasDerivAt_frames h hi).differentiableAt.inverse (h.unit i z hi)

variable (hS : S.Tame)
include hS

theorem exists_unroll (c : Option P) : ∃ (e k : ℕ) (Φ : ℂ → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) (r : ℝ), 0 < e ∧ Φ.Periodic (e * (2 * π * I)) ∧
    ∀ τ : ℂ, τ.re < r → τ ∈ half P ∧ size (Φ τ) ≤ ‖exp τ‖⁻¹ ^ k ∧ (unroll M c (fun i z => (Y i z)ᵀ) τ)ᵀ = Φ τ * K := by
  obtain ⟨u, B, hu, p, hx⟩ := exists_cusp hS c
  obtain ⟨e, k, Φ, he, per, hΦ⟩ := exists_periodic p hu
  obtain ⟨r, -, hr⟩ := (atBot_basis_Iio.comap re).eventually_iff.1 (hΦ.and (tendsto_comap.eventually_lt_atBot (radius P).log))
  obtain ⟨K, hK⟩ := exists_const (Ψ := fun τ => (unroll M c (fun i z => (Y i z)ᵀ) τ)ᵀ) (isOpen_Iio.preimage continuous_re)
    (convex_halfSpace_re_lt r) (fun τ m => ⟨(hr m).1.1, (hr m).1.2.2⟩) fun τ m => by
      have hτ : τ ∈ half P := (hr m).2
      have hi := Chart.mem_at (cover_notMem c hτ)
      obtain ⟨x, d, e⟩ := hx τ
      have near := (eventually_unroll h.toIsCocycle hτ hi (glued_transpose h)).fun_comp transpose
      simp only [Function.comp_def, smul_eq_mul, transpose_mul, transpose_transpose] at near
      refine ((((hasDerivAt_frames h hi).scomp τ d).mul_const _).congr_of_eventuallyEq near).congr_deriv ?_
      rw [e, near.eq_of_nhds]
      simp only [smul_mul_assoc, mul_assoc]
  exact ⟨e, k, Φ, K, r, he, per, fun τ m => ⟨(hr m).2, (hr m).1.2.1, hK τ m⟩⟩

theorem exists_turn (c : Option P) : ∃ e > 0, holonomy M (Chart.turn c) ^ (e : ℕ) = 1 := by
  obtain ⟨e, k, Φ, K, r, he, per, hr⟩ := exists_unroll h hS c
  set U := unroll M c fun i z => (Y i z)ᵀ
  obtain ⟨τ, m⟩ : ∃ τ : ℂ, τ.re < r := ⟨r - 1, by simp⟩
  have turn (n : ℕ) : mono M c ^ n * U (τ + n * (2 * π * I)) = U τ := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, pow_succ, mul_assoc, Nat.cast_succ, add_one_mul, ← add_assoc]; exact congr(_ * $(unroll_add h.toIsCocycle (by simpa [half] using (hr τ m).1) c _))
  have hi := Chart.mem_at (cover_notMem c (hr τ m).1)
  have unit : IsUnit (U τ) := (isUnit_coframe h.toIsCocycle (hr τ m).1 hi).mul ((isUnit_transpose _).2 (h.unit _ _ hi))
  have : U (τ + e * (2 * π * I)) = U τ := transpose_injective (by rw [(hr τ m).2.2, (hr _ (by simpa)).2.2, per])
  exact ⟨e, he, (mono_pow_eq_one h.toIsCocycle).1 (unit.mul_eq_right.1 (by simpa only [this] using turn e))⟩

theorem size_cusp (c : Option P) : ∀ᶠ n : ℕ in atTop, ∀ᶠ z in Cusp.filter c, ∀ i : Chart P, z ∈ i.set → size (Y i z) ≤ pole P z ^ n := by
  obtain ⟨e, k, Φ, K, r, -, -, hr⟩ := exists_unroll h hS c
  obtain ⟨m, hm⟩ := ((List.finite_length_le (Chart P × Chart P) 5).eventually_all.2 fun γ _ =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (size (K * (holonomy M γ)ᵀ))).exists
  filter_upwards [eventually_ge_atTop (k + m)] with n hn
  filter_upwards [disc_mem c (Real.exp_pos r)] with z ⟨ne, lt⟩ i hi
  obtain ⟨hτ, le, eq⟩ := hr (log (coord c z)) (by rwa [log_re, Real.log_lt_iff_lt_exp (norm_pos_iff.2 ne)])
  have := congr($(frame_smul_unroll (c := c) (i := i) h.toIsCocycle hτ (by rwa [cover_log ne]) (glued_transpose h))ᵀ)
  rw [smul_eq_mul, transpose_mul, eq, transpose_transpose, cover_log ne, mul_assoc] at this
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_pole P z) hn)
  rw [← this, pow_add]
  refine (size_mul ..).trans (mul_le_mul (le.trans ?_) ?_ (size_nonneg _) (pow_pos (pole_pos P z) _).le)
  · rw [exp_log ne]; gcongr; exact inv_coord_le_pole c z
  · exact (hm _ (length_word (n := 4) (by rw [log_im]; exact (abs_arg_le_pi _).trans Real.pi_le_four))).trans (natCast_le_pole_pow m)

theorem exists_size_le : ∃ n : ℕ, ∀ i : Chart P, ∀ z ∈ i.set, size (Y i z) ≤ pole P z ^ n := by
  obtain ⟨m, hm⟩ := (eventually_all.2 (size_cusp h hS)).exists
  obtain ⟨K, c, dis, hK⟩ := exists_compact hm
  have : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ∀ i : Chart P, z ∈ i.set → size (Y i z) ≤ n := by
    refine c.induction_on (by simp) (fun _ _ l a => a.mono fun _ a z m => a z (l m))
      (fun _ _ a b => (a.and b).mono fun _ a z m => m.elim (a.1 z) (a.2 z)) fun x hx => ?_
    have hj := Chart.mem_at (P := P) (dis.notMem_of_mem_left hx)
    have : ContinuousAt (fun z => size (Y (.at P x) z)) x :=
      (hasDerivAt_frames h hj).continuousAt.norm.max (differentiableAt_inv h hj).continuousAt.norm
    refine ⟨_, nhdsWithin_le_nhds (inter_mem (Chart.mem_nhds hj) (this.eventually_le_const (lt_add_one _))), ?_⟩
    filter_upwards [eventually_all.2 fun i =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((size (Y (.at P x) x) + 1) * size (M i (.at P x))ᵀ)] with n hn z hz i hi
    rw [frames_eq h hi hz.1]
    exact (size_mul ..).trans ((mul_le_mul_of_nonneg_right hz.2 (size_nonneg _)).trans (hn i))
  obtain ⟨n, hn, le⟩ := (this.and (eventually_ge_atTop m)).exists
  refine ⟨n, fun i z hi => ?_⟩
  by_cases hz : z ∈ K
  · exact (hn z hz i hi).trans (natCast_le_pole_pow n)
  · exact (hK z (Chart.notMem hi) hz i hi).trans (pow_le_pow_right₀ (one_le_pole P z) le)

end TamePoint
end PCurvatureTheory
