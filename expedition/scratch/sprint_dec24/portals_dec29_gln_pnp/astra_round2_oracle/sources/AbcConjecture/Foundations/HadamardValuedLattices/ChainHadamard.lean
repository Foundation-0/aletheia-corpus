module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainMetric
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Geodesic
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGeodesics.Completeness

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Chain
variable {L : Type*} [Lattice L] [ShiftLat L]
theorem hadamard : Hadamard (Chain L) where
  toCompleteSpace := ChainGeodesics.completeSpace
  exists_mid F G := by
    obtain ⟨M, -, cn⟩ := ChainGeodesics.exists_chain_cn_inequality F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : Hadamard (Chain L) := hadamard
theorem isLUB_geo (F G : Chain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftLat.shift (τ * s) F.pt ⊓ ShiftLat.shift (-(1 - τ) * s) G.pt)
    (Hadamard.geo F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := ChainGeodesics.exists_chain_cn_inequality F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← Hadamard.geo_unique h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem vol_geo (F G : Chain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (Hadamard.geo F G τ).vol = (1 - τ) * F.vol + τ * G.vol := by
  by_contra ne
  set M := Hadamard.geo F G τ
  set e := (1 - τ) * F.vol + τ * G.vol - M.vol with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := Hadamard.dist_geodesic_sq_le F G (F.shift s) h
    rw [dist_shift_sq, dist_shift_sq, dist_shift_sq, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem cconv_vol {c : ℝ} (ne : ∃ F : Chain L, F.vol = c) : Hadamard.IsClosedConvexNonempty {F : Chain L | F.vol = c} where
  closed := isClosed_eq continuous_vol continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [vol_geo F G h, hF, hG]; ring
  ne := ne
end Chain

end AbcFoundations
