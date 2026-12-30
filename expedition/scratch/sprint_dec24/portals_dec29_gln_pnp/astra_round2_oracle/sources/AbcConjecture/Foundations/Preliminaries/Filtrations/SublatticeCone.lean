module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations

structure StepClass {L : Type*} [RkLat L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, ValLat.d1 a b < ε) → a ∈ 𝒟

namespace Fil
open HCone ValLat
variable {L : Type*} [RkLat L]

theorem jointLaw_Ici_prod_Iio (x y : Fil L) (a b : ℝ) :
    (law2 x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := law2 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointLaw_Ici_prod_univ, jointLaw_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right]

theorem rel_step_le (x y : Fil L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (law2 x y) :=
    ((memLp_fst x y).sub (memLp_snd x y)).integrable_sq
  rw [← jointLaw_Ici_prod_Iio, dist_sq]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem exists_val_step_lt (x : Fil L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have glb := RkLat.isGLB_val_iInf dir
  rw [iInf_subtype'', ← x.left a] at glb
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := glb.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end Fil

namespace StepClass
open HCone ValLat Fil
variable {L : Type*} [RkLat L] {𝒟 : Set L} (h : StepClass 𝒟)
include h

theorem iSup_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := RkLat.exists_finset_sup a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [d1_comm, d1_of_le (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem iInf_mem {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := RkLat.exists_finset_inf a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [d1_of_le (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem zero_step (t : ℝ) : (0 : Fil L).step t ∈ 𝒟 := by
  rw [Fil.zero_step]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_step (c : ℝ≥0) {x : Fil L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [HCone.zero_smul]; exact h.zero_step t
  · rw [Fil.smul_step hc]; exact hx _

theorem box_step {x y : Fil L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [Fil.box_step, ← iInf_subtype'']
  exact h.iInf_mem fun c => h.iSup_mem fun a => h.inf _ (hx _) _ (hy _)

theorem isClosed : IsClosed {y : Fil L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, hv⟩ := exists_val_step_lt y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((rel_step_le y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((rel_step_le z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [d1_eq]
  linarith [rel_triangle (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end StepClass

end AbcFoundations
