/- Reading edition
Bounds complex sums with exponentially bounded coefficients and applies the estimate to
the expansion data of a scaled embedding.
-/

import P.Arithmetic.T.TraceCoordinateDescentBoundsPart2
import P.Vojta.S.ScaledEmbeddingDifferentialLinearAlgebraPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

namespace ArchimedeanExpansionBound

theorem norm_sum_mul_le_exp_pow {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end ArchimedeanExpansionBound

open ArchimedeanExpansionBound in
theorem archimedean_expansion_bound : ArchimedeanExpansionBound := by
  intro hHeightBound hExpandEq truncatedSupportFiber supportFiberLimit F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ theta D ω hW hN hy hq hD hDAux hω
    hRegular35 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have hTraceEq : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have hRegMap := ScaledEmbeddingDifferentials.regular_map2 𝒮 (algebraMap F E) hreg
  have hStdForm : 𝒮.isScaledTangentDirection ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) hRegMap b).1
  refine ⟨hTraceEq ▸ (hHeightBound F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) hStdForm, fun I v hI hV l => ?_⟩
  rw [hTraceEq] at hV ⊢
  have hIE : 𝒮.logDerivMinor (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [ScaledEmbeddingDifferentials.minor_map2]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := ScaledEmbeddingDifferentials.exists_jacobian_solution 𝒮 hIE (z b)
  have hExpansionEq : ∀ l', 𝒮.logDeriv4 c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.logDeriv4 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(hHeightBound F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := ScaledEmbeddingDifferentials.tangent_solution_unique_of_minor_ne_zero 𝒮 hI (π ∘ z b)
    (fun j => by rw [hExpansionEq, hu j, map_zero]) hV
  rw [← hvu, hExpansionEq, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.logDeriv4 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := hExpandEq F γ σ E s r n N 𝒮 ρ c B y z q t₀ theta D hW hN hy hq hD hDAux t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => truncatedSupportFiber F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine supportFiberLimit F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, hRegular35 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine norm_sum_mul_le_exp_pow hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
