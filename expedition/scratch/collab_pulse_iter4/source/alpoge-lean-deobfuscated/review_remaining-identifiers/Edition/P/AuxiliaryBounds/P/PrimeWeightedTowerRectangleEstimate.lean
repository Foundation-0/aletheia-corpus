/- Reading edition
Derives an estimate involving prime-weighted sums of interval and tower rectangle
contributions for towers whose depths equal one on prescribed intervals and vanish
afterwards.
-/

module
public import P.AuxiliaryBounds.E.ExponentialShellRepresentations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MeasureTheory

theorem prime_weighted_tower_rect_estimate {σ : Type} [Fintype σ] {g : ExtendedGridPoint} {L : ℕ} (hConstants2 : σ → TowerConstants2 g L) (iA tA : σ → ℕ)
    (hK : g.K ≤ 2 * L) (hL : ∀ α, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K)
    (h1 : ∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1) (h0 : ∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0)
    {r : σ → ℝ} {F : σ → ℝ → ℝ} {m c M j₀ vr w a kappa B top ϑ : ℝ}
    (hD : ∀ α, DepthProfileBounds (r α) (hConstants2 α).n (F α) (hConstants2 α).depthProfile m c M j₀ vr a top)
    (hVrPos : vr = Real.exp (L * g.η)) (hGridLowerBound : j₀ = g.β * vr) (hH : ∀ α, r α * a = g.β * Real.exp (tA α * g.η))
    (hw : 0 < w) (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaNonneg6 : 0 ≤ kappa) (hKappaJDivLeOne : kappa * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * kappa * quarticKernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * (hConstants2 α).depthProfile (r α * μ) ≤
      (∑ α, r α) * kappa * quarticKernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * ((hConstants2 α).n : ℝ) ≤ 4 * (∑ α, r α) * kappa + Fintype.card σ * B)
    (Ps : Finset Nat.Primes) (hP : ∀ P ∈ Ps, ∀ α, 4 * (r α * a) / (P : ℕ) ≤ g.β * Real.exp (iA α * g.η))
    (hTheta13 : 0 ≤ ϑ) (s : σ → Nat.Primes → ℝ)
    (hs : ∀ α, ∀ P ∈ Ps, s α P = depth (F α) (hConstants2 α).depthProfile j₀ vr (r α * a / (P : ℕ)) ∨
      (s α P = 0 ∧ depth (F α) (hConstants2 α).depthProfile j₀ vr (r α * a / (P : ℕ)) ≤ ϑ)) :
    (∑ α, r α) * kappa * a * ∑ P ∈ Ps, Real.log (P : ℕ) *
        (quarticKernelIntegral (m ^ 2 / (P : ℕ)) / m ^ 2 -
          quarticKernelIntegral (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ∑ P ∈ Ps, Real.log (P : ℕ) * (∑ α, (4 * (hConstants2 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
    ∑ P ∈ Ps, Real.log (P : ℕ) * ∑ α, ((g.intervalRect (iA α) (tA α)).cappedRectangleSumAboveCutoff (r α * a) (s α P) (P : ℕ) +
      ((hConstants2 α).towerRect (iA α)).cappedRectangleSumAboveCutoff (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
      s α P * Real.log (P : ℕ)) := by
  have hper : ∀ P ∈ Ps, (∑ α, r α) * kappa * a *
        (quarticKernelIntegral (m ^ 2 / (P : ℕ)) / m ^ 2 -
          quarticKernelIntegral (vr * m ^ 2 / (P : ℕ)) / (vr * m ^ 2)) -
      ((∑ α, (4 * (hConstants2 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η))) +
        Fintype.card σ * (2 * B + 100) * a / (P : ℕ)) ≤
      ∑ α, ((g.intervalRect (iA α) (tA α)).cappedRectangleSumAboveCutoff (r α * a) (s α P) (P : ℕ) +
        ((hConstants2 α).towerRect (iA α)).cappedRectangleSumAboveCutoff (g.β * Real.exp (iA α * g.η)) (s α P) (P : ℕ) -
        s α P * Real.log (P : ℕ)) := by
    intro P hPs
    have hP2 : 2 ≤ (P : ℕ) := P.2.two_le
    have hPRealPos : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (show 0 < (P : ℕ) by omega)
    have hI := sum_depth_integral_lower_bound (n := fun α => ((hConstants2 α).n : ℝ)) (t := fun α => (hConstants2 α).depthProfile)
      hD hw hm ha hKappaNonneg6 hKappaJDivLeOne hB hF ht hn hPRealPos
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => rect_tower_entropy_bound (hConstants2 α) hK (hL α).1 (hL α).2.1
      (hL α).2.2 (h1 α) (h0 α) (hD α) hVrPos hGridLowerBound (hH α) hP2 (hP P hPs α) hTheta13 (hs α P hPs))
    have hsplit : ∀ (f x : σ → ℝ), ∑ α, (f α - x α) = ∑ α, f α - ∑ α, x α :=
      fun f x => Finset.sum_sub_distrib _ _
    have key : ∑ α, ((∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (hConstants2 α).depthProfile j₀ vr μ / μ) -
          4 * (hConstants2 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) - ϑ * Real.log (r α * a / g.β) -
          4 * g.η * s α P * (g.K * g.η)) =
        ∑ α, (∫ μ in Set.Ioc 0 (r α * a / (P : ℕ)), depth (F α) (hConstants2 α).depthProfile j₀ vr μ / μ) -
          ∑ α, (4 * (hConstants2 α).n * (g.β * Real.exp (iA α * g.η)) / (P : ℕ) +
          ϑ * Real.log (r α * a / g.β) + 4 * g.η * s α P * (g.K * g.η)) := by
      rw [← hsplit]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    linarith
  have hSumLe := Finset.sum_le_sum (fun P hPs => mul_le_mul_of_nonneg_left (hper P hPs)
    (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le : (1 : ℝ) ≤ ((P : ℕ) : ℝ))))
  refine le_trans (le_of_eq ?_) hSumLe
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

end ZeroEstimates
