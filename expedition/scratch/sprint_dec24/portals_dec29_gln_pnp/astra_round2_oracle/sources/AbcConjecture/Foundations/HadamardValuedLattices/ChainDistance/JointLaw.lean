module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainDistance.TriangleInequality
import AbcConjecture.Foundations.Preliminaries.Probability.IntegratedTail

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace Chain
open ValLat ShiftLat
variable {L : Type*} [Lattice L] [ShiftLat L]

structure IsLaw (F G : Chain L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.vol - G.vol
  ell_eq : ∀ r, ell F G r = ∫ a, max (a - r) 0 ∂μ

theorem exists_isLaw (F G : Chain L) : ∃ μ, IsLaw F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    StopLoss.exists_measure (convexOn_ell F G) (tendsto_ell_atTop F G) (tendsto_ell_atBot F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace IsLaw
variable {F G : Chain L} {μ : Measure ℝ} (h : IsLaw F G μ)
include h

theorem isFiniteMeasure : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem real_univ : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal rank_nonneg]

theorem ell_eq' (r : ℝ) : ell G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.isFiniteMeasure
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (StopLoss.integrable_cut h.integrable _) lin, ← h.ell_eq,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.real_univ, ell_neg, smul_eq_mul]
  ring

theorem sq_shift (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ cdist (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.isFiniteMeasure
  have e₁ : ∀ r, ell (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : ell (F.shift s) G r = ell F G (r - s) := by
      rw [ell, ell, ← rel_shift s F.pt, ← shift_add, add_sub_cancel, shift_pt]
    simp only [this, h.ell_eq, sub_sub_eq_add_sub]
  have e₂ : ∀ r, ell G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : ell G (F.shift s) r = ell G F (s + r) := by rw [ell, ell, shift_pt, ← shift_add, add_comm]
    simp only [this, h.ell_eq', neg_add', sub_sub]
  have key := StopLoss.integral_sq (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [chainDist_sq]
  exact (key ((integrableOn_ell_Ioi _ _).add (integrableOn_ell_Ioi _ _))).imp_right .symm

theorem integrable_sq : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.sq_shift 0).1

theorem chainDist_sq : cdist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := Chain.ext (shift_zero _)
  simpa only [add_zero, zero] using (h.sq_shift 0).2

end IsLaw

theorem shift_sq (s : ℝ) (F G : Chain L) :
    cdist (F.shift s) G ^ 2 = cdist F G ^ 2 + 2 * s * (F.vol - G.vol) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := exists_isLaw F G
  have := h.isFiniteMeasure
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have quad : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_sq.add lin
  rw [(h.sq_shift s).2, e, integral_add quad (integrable_const _), integral_add h.integrable_sq lin,
    integral_const_mul, integral_const, h.mean, h.real_univ, h.chainDist_sq, smul_eq_mul, mul_comm (rank L)]

theorem d1_le_chainDist (F G : Chain L) : d1 F.pt G.pt ≤ √(rank L) * cdist F G := by
  obtain ⟨μ, h⟩ := exists_isLaw F G
  have := h.isFiniteMeasure
  have e : d1 F.pt G.pt = ∫ a, |a| ∂μ := by
    have : d1 F.pt G.pt = ell F G 0 + ell G F 0 := by simp only [ell, shift_zero, d1_eq]
    rw [this, h.ell_eq, h.ell_eq', ← integral_add (StopLoss.integrable_cut h.integrable 0)
      (StopLoss.integrable_cut (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := StopLoss.integral_abs_le h.integrable h.integrable_sq
  rwa [← e, h.real_univ, ← h.chainDist_sq, Real.sqrt_sq (chainDist_nonneg F G)] at cs

theorem le_of_ell_eq_zero {F G : Chain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ell F G δ = 0) (h₂ : ell G F δ = 0) :
    cdist F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := exists_isLaw F G
  have := h.isFiniteMeasure
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (StopLoss.integrable_cut h.integrable δ)).1 ((h.ell_eq δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (StopLoss.integrable_cut (X := fun a => -a) h.integrable.neg δ)).1 ((h.ell_eq' δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_sq (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.real_univ, ← h.chainDist_sq, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt rank_nonneg, mul_comm]

end Chain
end AbcFoundations
