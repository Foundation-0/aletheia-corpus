import OAI.MathematicalPhysics.NavierStokes.WholeSpace.ViscosityPreparation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open OAI.Analysis.Fourier
open OAI.MathematicalPhysics.NavierStokes.WholeSpace
open Set Filter
open scoped ContDiff ENNReal Topology
noncomputable section

namespace CubePreparation

/-!
# Discharging the unused partition parameter in preparation

A smooth annulus cut out of two unit bumps gives an actual partition of
unity. This ensures that the quantified Littlewood–Paley parameter cannot
make the result about prescribing a velocity profile vacuous.
-/

theorem diff_sum (u : ℕ → ℂ) (w : ℂ) (h : ∀ᶠ n in atTop, u n = w) :
    HasSum (fun n => u (n+1) - u n) (w - u 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have sub : ∀ n ∉ Finset.range N, u (n+1) - u n = 0 := by
    intro n hn
    have hn' : N ≤ n := le_of_not_gt (mt Finset.mem_range.mpr hn)
    rw [hN _ (by omega), hN _ hn', sub_self]
  rw [← hN N le_rfl, ← Finset.sum_range_sub u N]
  exact hasSum_sum_of_ne_finset_zero sub

theorem telescope (u : ℤ → ℂ) (a : ∀ᶠ n : ℕ in atTop, u (1 - n) = 1)
    (b : ∀ᶠ n : ℕ in atTop, u (1 + n) = 0) :
    HasSum (fun j : ℤ => u (-j) - u (1 - j)) 1 := by
  have p := diff_sum (fun n : ℕ => u (1-n)) 1 a
  have q := (diff_sum (fun n : ℕ => u (1+n)) 0 b).neg
  have h1 : HasSum (fun n : ℕ => u (-n) - u (1 - n)) (1-u 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, show ∀ i : ℤ,
      1-(i+1) = -i from fun _ => by ring] using p
  have h2 : HasSum (fun n : ℕ => u (- -(n+1:ℤ)) - u (1 - -(n+1:ℤ))) (u 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, neg_sub, sub_zero,
      Pi.neg_apply, neg_neg, sub_neg_eq_add, show ∀ i : ℤ, 1+i=i+1 from fun _ => by ring]
      using q
  have hi := HasSum.of_nat_of_neg_add_one (f := fun j : ℤ => u (-j) - u (1-j)) h1 h2
  rwa [sub_add_cancel] at hi


set_option maxHeartbeats 750000 in
theorem actual_partition (d : ℕ) : Nonempty (DyadicPartition d) := by
  let V := EuclideanSpace ℝ (Fin d)
  let b : ContDiffBump (0:V) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : V → ℂ := fun x => ↑(b x)
  have smooth : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have small (x : V) (h : ‖x‖ ≤ 1) : φ x = 1 := by
    have hx : x ∈ Metric.closedBall (0:V) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h
    simp only [φ, b.one_of_mem_closedBall hx, Complex.ofReal_one]
  have large (x : V) (h : 2 ≤ ‖x‖) : φ x = 0 := by
    have hx : b.rOut ≤ dist x 0 := by rw [dist_zero_right]; exact h
    simp only [φ, b.zero_of_le_dist hx, Complex.ofReal_zero]
  refine ⟨⟨fun x => φ x - φ ((2:ℝ) • x),
    smooth.sub (smooth.comp (contDiff_id.const_smul (2:ℝ))), ?_, ?_⟩⟩
  · refine ⟨1/2, 2, by norm_num, ?_⟩
    intro x hx
    have he : ‖(2 : ℝ) • x‖ = 2*‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    constructor
    · by_contra! h
      apply hx
      rw [small x (by linarith), small _ (by linarith), sub_self]
    · by_contra! h
      apply hx
      rw [large x (by linarith), large _ (by linarith), sub_self]
  intro x hx
  let u : ℤ → ℂ := fun j => φ ((2^j : ℝ) • x)
  have left : ∀ᶠ n : ℕ in atTop, u (1-n) = 1 := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).const_mul 2).mul_const ‖x‖
    rw [mul_zero,zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
    apply small
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sub_eq_add_neg,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast, ← inv_pow]
    exact le_of_lt hn
  have right : ∀ᶠ n : ℕ in atTop, u (1+n) = 0 := by
    have h := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<2)).const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_mul_const
        (norm_pos_iff.mpr hx)
    filter_upwards [h.eventually (eventually_ge_atTop 2)] with n hn
    apply large
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, zpow_natCast]
    exact hn
  apply (telescope u left right).congr_fun
  intro j
  dsimp only [u]
  rw [sub_eq_add_neg (1:ℤ), zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_one, mul_smul]

open _root_.MeasureTheory

/-- The actual common-time statement for fourth-order Sobolev targets.
The viscosity is the reciprocal of the first target parameter. -/
theorem prepare (K : Set ℝ) (hc : IsCompact K) (hp : K ⊆ Ici 0)
    (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (target : C(K × Q, SobolevVelocity 4))
    (hd : ∀ x, DivergenceFree (target x).1)
    (hz : ∀ x : K × Q, x.1.val = 0 → (target x).1 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ (a : Q → Space → Space) (a₄ : C(Q, SobolevVelocity 4)),
        (∃ S : Set Space, IsCompact S ∧ ∀ q, Function.support (a q) ⊆ S) ∧
        (∀ l, ∃ v : C(Q, SobolevVelocity l), ∀ q, (v q).1 =ᵐ[volume] a q) ∧
        (∀ q, ContDiff ℝ ∞ (a q) ∧ DivergenceFree (a q) ∧
          (a₄ q).1 =ᵐ[volume] a q) ∧
        ∃ η < ε, ∀ (x : K × Q), 0 < x.1.val → ∃ y,
          Reaches x.1.val⁻¹ δ (a₄ x.2) y ∧ dist y (target x) ≤ η := by
  obtain ⟨χ⟩ := actual_partition 3
  filter_upwards [prepare_at_common_time K hc hp (by decide : 3 ≤ 4) Q target hd hz ε hε]
    with δ hδ
  obtain ⟨a,u,s,h,v,z⟩ := hδ 0 χ 3 (by norm_num) 1 one_pos
  exact ⟨a,u,s,h,fun q => ⟨(v q).1,(v q).2.1,(v q).2.2.2.1⟩,z⟩

#print axioms diff_sum
#print axioms telescope
#print axioms actual_partition
#print axioms prepare
end CubePreparation
