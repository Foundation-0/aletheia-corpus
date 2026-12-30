module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Places.FiltrationHeights.Local
public import AbcConjecture.Foundations.Places.FiltrationHeights.TailEntropy
public import AbcConjecture.Foundations.Preliminaries.Primes.LogProductFormula
public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Excess

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
open Arith
variable {A : Arith} (d : Degree A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.AbcNumberFields.E.Numerals.partyHeightBound_of_le {C : ℝ} (hC : (3 + 4 * √normalM4) * Real.pi ≤ C) : d.PartyHeightBound C := by
  intro x δ θ hδ a hx
  have fin : A.Fin' (((A.F x).round δ θ hδ).clip a) := by
    refine ⟨Fil.finite_range_step_clip_round₂ _ θ hδ a, fun b => ?_⟩
    rw [Fil.step_clip_eq_ite]
    split_ifs
    exacts [word_top, word_step ⟨x, _, hx, rfl⟩, word_bot]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).round δ θ hδ).clip a).step b) ≤
      (3 + 4 * √normalM4) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Fil.step_clip_eq_ite]
    split_ifs
    · rw [d.deg_top, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toLeveledPartitionPartyModel.length_step_of_plus hx]
      refine binEntropy_normalTail_le x.norm_nonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_deg fin).neg ((integrable_inv_one_add_div_sq hs).const_mul _) bound
  rw [integral_const_mul, integral_inv_one_add_div_sq hs] at le
  rw [D, ← integral_neg, (A.toLeveledPartitionPartyModel.mean_F hx).2]
  exact le.trans (by nlinarith)
theorem _root_.AbcNumberFields.E.Numerals.boxLaw_ge {C : ℝ} (hC : 96 ≤ C) : d.BoxLaw C := by
  intro y z δ R hδ hR fy fz hy hz
  have h := d.merge_integral hδ hR fy fz hy hz d.deg d.deg_bot d.deg_top (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.sup_le hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [colInf, D]
  linarith

end Degree
namespace Degree
open Arith
variable {A : Arith} (d : Degree A)

private theorem margin_mono {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.AbcNumberFields.E.Numerals.gamLaw_ge {C : ℝ} (hC : 90 ≤ C) : d.GamLaw C := by
  intro k E ν e he
  linarith [SectionHeight.gam_large E d ν he, margin_mono hC E.H e]

private theorem sum_tau_le {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : IntegerNodeData A k) (hR : 1 ≤ E.RR) {e : ℕ}
    (he : e ≤ 2 * E.RR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.tauAt P (SectionHeight.gt E e) (SectionHeight.src E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.RR ^ 2 * Real.log (2 * E.H * E.RR) := by
  have law := SectionHeight.gam_small E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (word_Gam E.toData E.fin e), margin_mono hC E.H E.RR]

theorem _root_.AbcNumberFields.E.Numerals.gamRedLaw_ge {C : ℝ} (hC : 90 ≤ C) : d.GamRedLaw C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.tauAt P (SectionHeight.gt E e) (SectionHeight.src E e), fun _ => ENNReal.toReal_nonneg,
    d.sum_tau_le hC E hR he, fun P E' h => SectionHeight.length_Gamma_sub_le_tauAt E d h e⟩
  have law := SectionHeight.gam_small E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [margin_mono hC E.H E.RR]

theorem _root_.AbcNumberFields.E.Numerals.goodReductionLaw_ge {C : ℝ} (hC : 90 ≤ C) : d.GoodReductionLaw C := by
  intro k E
  refine ⟨SectionHeight.exc E, SectionHeight.excess_nonneg₂ E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => SectionHeight.nrm_sq_red E h hp hp', fun p hp => SectionHeight.dist_sq_red E h hp⟩⟩
  have each := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (SectionHeight.excess_le_sum_tauAt E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at each
  rw [Finset.sum_comm] at each
  refine each.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.sum_tau_le hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end Degree
end AbcFoundations
