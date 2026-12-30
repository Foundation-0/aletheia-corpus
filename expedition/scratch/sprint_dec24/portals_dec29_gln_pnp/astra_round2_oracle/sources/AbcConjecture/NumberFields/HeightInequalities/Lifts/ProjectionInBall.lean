import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone Hadamard

namespace ProjectionInBall

variable {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n : ℕ} {lam η : ℝ}

theorem cconv_preimage_closedBall (S : Site Wb n lam η) (r : Wb.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.inc y) ≤ e) : IsClosedConvexNonempty {v : S.W.M.F | dist r (S.inc v) ≤ e} := by
  have iso : Isometry S.inc := FiniteLengthSystem.isometry_mapFiltration₂ S.φ S.lg
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [isometry_geo iso a b ht]
  have cn := dist_geodesic_sq_le (S.inc a) (S.inc b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (geo (S.inc a) (S.inc b) t) ^ 2 ≤ e ^ 2 := by
    have sa := pow_le_pow_left₀ dist_nonneg ha 2
    have sb := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.inc a) (S.inc b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end ProjectionInBall

theorem projectionInBall : ProjectionInBall := by
  intro p _ _ Wb n lam η e Γ Δ S Z T y r hZ hT hy h
  obtain ⟨I, hI⟩ := hZ
  obtain ⟨J, hJ⟩ := hT
  have one : dist r (S.inc y) ≤ e := by simpa using h 1 rfl
  exact ShiftOrder.proj_mem_of_orbit (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.livesOn hJ).mono Finset.subset_union_right)
    (ProjectionInBall.cconv_preimage_closedBall S r one) fun g _ hg _ _ => h g hg

end AbcNumberFields.E.LiftsP
