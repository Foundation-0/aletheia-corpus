/- Reading edition
Combines fiber and product descent hypotheses with auxiliary bounds and proves a numerical
estimate cubic in the dimension parameter.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ProductDescentBounds.C
open IntermediateField Set Submodule UniformPoints2.C
open UniformBounds2 (Box)
open Fintype (card)

theorem le_32_mul_cube_mul {n d m B t : ℕ} (hBPos13 : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem one2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (sum_option_split : UniformBounds2.BoxStabilityProperties) (hMulProps : UniformPoints2.C.GradedSpanGrowth) (box_section_containment : UniformPoints2.C.BoxSectionContainment) (fib : UniformPoints2.C.RelativeScaledBasisBound) (gauss_norm_mul : UniformPoints2.C.ScaledBasisOfAlgebraicSectionSpan) (box_of_scaled_span_powers : UniformPoints2.C.BoxOfScaledSpanPowers) : UniformPoints2.C.BasisDegreeBoundOfBox := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E hPartition ty hFrame _ μ l F _ _ _ _ hRatQuot hAckGrowth m0 hBoundsPull lw d B t w N qMonomial hTotalDegLe hDown hBPos13 hp hwPos wt hBox
  have mul := fun c c' => ((hMulProps k K M σ z D y E hPartition ty hFrame μ l hBoundsPull lw).1 c c').2
  replace box_section_containment := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => box_section_containment k K M σ z D y E hPartition ty hFrame μ l F hRatQuot hAckGrowth m0 hBoundsPull lw
  have mono : ∀ c c', c ≤ c' → gradedSectionSpan D μ y c ≤ gradedSectionSpan D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have hPowSpanLe : ∀ c j, gradedSectionSpan D μ y c ^ (j + 1) ≤ gradedSectionSpan D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((sum_option_split k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (gradedSectionSpan D μ y c : Set M) N →
      Box k F (gradedSectionSpan D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j hjLe h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjLe.ne'
    exact up F _ _ N' ((hPowSpanLe c j).trans (mono _ _ h')) (((sum_option_split k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := box_section_containment F (2 * t) w hwPos (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl hBox)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (hTotalDegLe.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := gauss_norm_mul k K M σ z D y E hPartition ty hFrame μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (qMonomial a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (le_32_mul_cube_mul (d := 0) (m := 0) hBPos13 t0 hDown (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, hfTransBasis, hFibRest⟩ := fib k K M σ z D y E hPartition ty hFrame μ l F hRatQuot hAckGrowth m0 hBoundsPull lw d B (hp d rfl) hDown hTotalDegLe
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 hFibRest
  obtain ⟨θ, hTheta, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : UniformBounds2.FinitelyGeneratedExtension F M := hFrame.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', hDPrimeSpec, -⟩ := (hDualDerivations F M fg _ f hfTransBasis).1
  have hScaledLe := box_of_scaled_span_powers F M fg _ f D' hDPrimeSpec (w * (w' + 1)) _ θ hTheta (by rwa [Fintype.card_fin, mul_left_comm])
  have hBoxCount := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl hBox
  have hUp := up M _ _ _ (mul _ _) (((sum_option_split k F M _ _).2 hBoxCount).2.2 M _ hScaledLe)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ hwPos)
  obtain ⟨m', a, c⟩ := gauss_norm_mul k K M σ z D y E hPartition ty hFrame μ _ m0 ((box_section_containment M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) hUp)).1 Function.surjective_id)
  exact ⟨m', a.trans (le_32_mul_cube_mul hBPos13 t0 hDown p1), c⟩
end UniformPoints2.ProductDescentBounds.C
