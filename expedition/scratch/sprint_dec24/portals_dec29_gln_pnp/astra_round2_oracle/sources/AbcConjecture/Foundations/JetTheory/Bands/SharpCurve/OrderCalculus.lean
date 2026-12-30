module

public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.Degrees

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {A B C A' B' G L Y : Member a}

theorem compatible_smul_left (h : Compat A B) (s : ℝ≥0) : Compat (s • A) B := by
  simpa only [Member.one_smul] using h.smul s 1

theorem compatible_smul_right (h : Compat A B) (s : ℝ≥0) : Compat A (s • B) := by
  simpa only [Member.one_smul] using h.smul 1 s

theorem inv_smul_smul {s : ℝ≥0} (hs : s ≠ 0) (A : Member a) : s⁻¹ • s • A = A := by
  rw [Member.smul_smul, inv_mul_cancel₀ hs, Member.one_smul]

theorem smul_inv_smul {s : ℝ≥0} (hs : s ≠ 0) (A : Member a) : s • s⁻¹ • A = A := by
  rw [Member.smul_smul, mul_inv_cancel₀ hs, Member.one_smul]

theorem compatible_of_smul {s : ℝ≥0} (hs : s ≠ 0) (h : Compat (s • A) B) : Compat A B := by
  simpa only [inv_smul_smul hs] using compatible_smul_left h s⁻¹

theorem isSum_compatible_left (h : IsSum A B C) : Compat C A := h.compat A.compatible_self h.1.symm

theorem isSum_compatible_right (h : IsSum A B C) : Compat C B := h.compat h.1 B.compatible_self

theorem le_of_isSum (h : IsSum A B C) : MemberLe A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem compatible_of_le_smul {c : ℝ≥0} (h : MemberLe G (c • L)) : Compat G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : ipL G G ≤ 0 := by
      simpa [memberInner_smul_fst] using h.memberInner_le_of_le G.compatible_self h.compat.symm
    have h₂ : nrm (G.f 0) = 0 := by
      rw [memberInner_self_eq_norm_sq] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : nrm (G.h 0) = 0 := by rw [G.nrm_H (finForm_eStar 0), h₂]
    refine (L.compatible_self.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [nrm_eq_zero.1 h₂]; simp
    · rw [nrm_eq_zero.1 h₃]; simp
  · exact (compatible_of_smul hc h.compat.symm).symm

theorem NW_eq_half_sub_of_le (h : MemberLe A B) (hA : Compat A Y) (hB : Compat B Y) : MemberDifferenceFunctional B A Y = (ipL B Y - ipL A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hDY : Compat D Y := hD.compat_of_isSum_right hA hB
  rw [NW_eq_half_ipL_of_isSum hD hDY, hD.ipL hA hDY]
  ring

theorem NW_smul_self_eq_abs_mul (h : Compat L Y) (s t : ℝ≥0) : MemberDifferenceFunctional (s • L) (t • L) Y = |(s : ℝ) - t| * ipL L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [NW_swap, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [NW_eq_half_sub_of_le (le_smul L hst) (compatible_smul_left h t) (compatible_smul_left h s), memberInner_smul_fst, memberInner_smul_fst,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem NW_smul_left_eq_mul (s : ℝ≥0) (A B Y : Member a) : MemberDifferenceFunctional (s • A) (s • B) Y = s * MemberDifferenceFunctional A B Y := by
  simpa only [Member.one_smul, NNReal.coe_one, mul_one] using NW_smul_smul s 1 A B Y

theorem NW_smul_right_eq_mul (t : ℝ≥0) (A B Y : Member a) : MemberDifferenceFunctional A B (t • Y) = t * MemberDifferenceFunctional A B Y := by
  simpa only [Member.one_smul, NNReal.coe_one, one_mul] using NW_smul_smul 1 t A B Y

theorem NW_triangle_le (hAB : Compat A B) (hBC : Compat B C) (hAC : Compat A C) (Y : Member a) :
    MemberDifferenceFunctional A C Y ≤ MemberDifferenceFunctional A B Y + MemberDifferenceFunctional B C Y := by
  rw [← NW_eq_of_isSum (isSum_box hAB) (isSum_box hBC.symm) hAC]
  exact NW_subadditive_left (isSum_box hAB) (isSum_box hBC.symm).symm hAB hAC B.compatible_self hBC Y

theorem le_add (hA : IsSum A C A') (hB : IsSum B C B') (h : MemberLe A B) : MemberLe A' B' := by
  have hAB := h.compat
  have hA' : Compat A A' := (isSum_compatible_left hA).symm
  have hB' : Compat B A' := (hA.compat hAB hB.1.symm).symm
  have hC' : Compat C A' := (isSum_compatible_right hA).symm
  refine le_of_memberDifferenceFunctional_le (hB.compat hB' hC').symm ?_
  rw [NW_eq_of_isSum hB hA hAB.symm, NW_eq_half_sub_of_le h hA' hB', hB.ipL hB' hC', hA.ipL hA' hC']
  linarith

theorem le_of_add (hA : IsSum A C A') (hB : IsSum B C B') (hAB : Compat A B) (h : MemberLe A' B') : MemberLe A B := by
  have hC : Compat C A := hA.1.symm
  refine le_of_memberDifferenceFunctional_le hAB ?_
  rw [← NW_eq_of_isSum hB hA hAB.symm, NW_eq_half_sub_of_le h (isSum_compatible_left hA) (hB.compat hAB.symm hC), hB.ipL hAB.symm hC,
    hA.ipL A.compatible_self hC]
  linarith

theorem criterion (hAL : MemberLe A L) (hAB : Compat A B) (hB : Compat B L)
    (h : MemberDifferenceFunctional B A L ≤ (ipL B L - ipL A L) / 2) : MemberLe A B := by
  have hA := hAL.compat
  obtain ⟨D, hD⟩ := hAL
  have hBD : Compat B D := (hD.compat_of_isSum_right hAB hB.symm).symm
  have hDL : Compat D L := (isSum_compatible_right hD).symm
  refine le_of_add hD (isSum_box hBD) hAB (le_of_memberDifferenceFunctional_le ((isSum_box hBD).compat hB hDL).symm ?_)
  rw [NW_eq_of_isSum (isSum_box hBD) hD hAB.symm, (isSum_box hBD).ipL hB hDL]
  linarith [hD.ipL hA hDL]

end AbcFoundations.JetTheory.Sharp
