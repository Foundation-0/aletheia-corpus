module

public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.Curve
public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.OrderCalculus

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X G L P R T T' W : Member a} {η : StrongCurve₂ p M}

structure Through (L G : Member a) (η : StrongCurve₂ p M) : Prop where
  fin : η.HasFiniteCurveDegree
  nrm_sq : nrm η ^ 2 = ipL G G / 2
  fib : ∀ s, η.fib (rat p s) = G.leg s
  deg : ∀ Z, Compat Z L → deg Z η = (p - 1) * ipL L G / 2 - (p + 1) * MemberDifferenceFunctional Z L G

theorem IsSharp.through (h : IsSharp L G η) : Through L G η := ⟨h.fin, h.nrm_sq, h.fib, fun _ => h.deg_eq⟩

theorem Through.smul (h : Through L G η) (t : ℝ≥0) : Through L (t • G) (t • η) where
  fin := h.fin.smul t
  nrm_sq := by rw [nrm_smul, mul_pow, h.nrm_sq, memberInner_smul_smul]; ring
  fib s := by rw [CurveFiltration.fib_smul, h.fib, leg_smul]
  deg Z hZ := by
    have h₁ : Sharp.deg Z (t • η) = t * Sharp.deg Z η := CurveFiltration.Deg_smul _ _ _ _
    rw [h₁, h.deg Z hZ, memberInner_smul_snd, NW_smul_right_eq_mul]
    ring

theorem exists_through (hL : L.Unstable) {c : ℝ≥0} (hG : MemberLe G (c • L)) : ∃ η : StrongCurve₂ p M, Through L G η := by
  have hc : c + 1 ≠ 0 := by positivity
  have h₁ : MemberLe G ((c + 1) • L) :=
    hG.trans (le_smul L le_self_add) (compatible_smul_right (compatible_of_le_smul hG) _)
  have h₂ := h₁.smul (c + 1)⁻¹
  rw [inv_smul_smul hc] at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨w, hw, -⟩ := exists_w hL
  exact ⟨_, by simpa only [smul_inv_smul hc] using (isSharp_w_box hw hB OnePoint.infty).through.smul (c + 1)⟩

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM

theorem memberInner_le_differenceFunctional (hR : R.Unstable) (hP : P.Unstable) (hPR : Compat P R) {c : ℝ≥0} (hG : MemberLe G (c • R)) :
    (p - 1) * ipL R G / 2 ≤ MemberDifferenceFunctional ((2 : ℝ≥0) • P) (((p : ℝ≥0) + 1) • R) G := by
  obtain ⟨η, hη⟩ := exists_through hR hG
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  have h₁ := deg_le ((2 / ((p : ℝ≥0) + 1)) • P) hη.fin
  rw [nrm_eq_zero.1 ((nrm_curve _).trans (hP.S_foot hM)), coneInner_zero_right, hη.deg _ (compatible_smul_left hPR _)] at h₁
  have h₂ := NW_smul_left_eq_mul ((p : ℝ≥0) + 1) ((2 / ((p : ℝ≥0) + 1)) • P) R G
  rw [Member.smul_smul, mul_div_cancel₀ _ hk] at h₂
  rw [h₂]
  push_cast
  linarith

omit [IsAlgClosed K] hM in
theorem S_sq_le_differenceFunctional (hR : R.Unstable) (h : Compat X R) : X.S ^ 2 ≤ R.S ^ 2 - 2 * (p + 1) * (p - 1) * MemberDifferenceFunctional X R R +
    2 * ((p + 1) * dist (X.leg OnePoint.infty) (R.leg OnePoint.infty)) ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_w hR
  have hp : (1 : ℝ≥0) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hdeg : ∀ Z : Member a, deg Z (curve R) = (p - 1) * deg Z w := fun Z => by
    have h₁ : deg Z (((p : ℝ≥0) - 1) • w) = ((p : ℝ≥0) - 1 : ℝ≥0) * deg Z w := CurveFiltration.Deg_smul _ _ _ _
    rw [← hw', h₁, NNReal.coe_sub hp]
    simp
  have h₁ := env h
  rw [hdeg, hdeg, hw.deg_eq h, hw.deg_eq R.compatible_self, NW_eq_half_sub_of_le (MemberLe.refl R) R.compatible_self R.compatible_self] at h₁
  linarith

section Parts
variable (hc : Compat T T') (hW : IsSum (((p : ℝ≥0) + 1) • G) T' W) (hW' : IsSum ((2 : ℝ≥0) • L) T W)
include hc hW hW'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM

theorem compat_and_compat_of_sum_eq : Compat G T ∧ Compat G T' := by
  have hk : (p : ℝ≥0) + 1 ≠ 0 := by positivity
  exact ⟨compatible_of_smul hk (hW.symm.compat_of_isSum_right hc.symm (isSum_compatible_right hW')), compatible_of_smul hk hW.1⟩

omit hc in
theorem memberInner_add_eq_of_compat {Z : Member a} (hG : Compat G Z) (hL : Compat L Z) (hT : Compat T Z) (hT' : Compat T' Z) :
    (p + 1) * ipL G Z + ipL T' Z = 2 * ipL L Z + ipL T Z := by
  have h₁ := hW.ipL (compatible_smul_left hG _) hT'
  have h₂ := hW'.ipL (compatible_smul_left hL _) hT
  rw [memberInner_smul_fst] at h₁ h₂
  push_cast at h₁ h₂
  linarith
end Parts

theorem star_of_parts (hL : L.Unstable) (h₁ : MemberLe G L) (h₂ : MemberLe L ((p : ℝ≥0) • G)) {c : ℝ≥0} (hT : MemberLe T (c • L))
    (hT' : MemberLe T' (c • L)) (hc : Compat T T') (h0 : ipL T T' = 0) (hW : IsSum (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsSum ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (rat p s) = T.leg s ⊞₂ T'.leg s := by
  have hp : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨hGT, hGT'⟩ := compat_and_compat_of_sum_eq hc hW hW'
  have hGL := h₁.compat
  have hLT := (compatible_of_le_smul hT).symm
  have hLT' := (compatible_of_le_smul hT').symm
  have eG := memberInner_add_eq_of_compat hW hW' G.compatible_self hGL.symm hGT.symm hGT'.symm
  have eL := memberInner_add_eq_of_compat hW hW' hGL L.compatible_self hLT.symm hLT'.symm
  have eT := memberInner_add_eq_of_compat hW hW' hGT hLT T.compatible_self hc.symm
  have eT' := memberInner_add_eq_of_compat hW hW' hGT' hLT' hc T'.compatible_self
  rw [memberInner_symm T' T, h0] at eT
  rw [h0] at eT'
  obtain ⟨ξ, hξ⟩ := exists_through hL hT
  have dξ : deg G ξ = ipL T T / 2 := by
    rw [hξ.deg G hGL, NW_swap, NW_eq_half_sub_of_le h₁ hGT hLT]
    linarith
  have hL' : ((p : ℝ≥0)⁻¹ • L).Unstable := by simpa only [zpow_neg_one] using hL.zpow_smul hM (-1)
  have h₂' : MemberLe ((p : ℝ≥0)⁻¹ • L) G := by simpa only [inv_smul_smul hp] using h₂.smul (p : ℝ≥0)⁻¹
  obtain ⟨ξ', hξ'⟩ := exists_through (G := T') (c := c * p) hL' (by rwa [← Member.smul_smul, smul_inv_smul hp])
  have dξ' : deg G ξ' = ipL T' T' / 2 := by
    rw [hξ'.deg G h₂'.compat.symm, NW_eq_half_sub_of_le h₂' (compatible_smul_left hLT' _) hGT', memberInner_smul_fst]
    have : ipL T' T' = 2 * ipL L T' - (p + 1) * ipL G T' := by linarith
    rw [this]
    push_cast
    field_simp
    ring
  have hdeg : deg G ξ + deg G ξ' ≤ deg G (ξ ⊞₂ ξ') := CurveFiltration.Deg_box _ _ hξ.fin hξ'.fin
  have hip : ip ξ ξ' ≤ 0 := by
    simpa only [hξ.fib, hξ'.fib, inner_leg_leg_same hc, h0, zero_div] using CurveFiltration.inner_le_inner_fiber ξ ξ' (rat p s)
  have hnrm := nrm_box_sq ξ ξ'
  rw [hξ.nrm_sq, hξ'.nrm_sq] at hnrm
  have hS : G.S ^ 2 ≤ ipL T T / 2 + ipL T' T' / 2 := by
    have h₃ : G.S ^ 2 ≤ gap G L ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) (S_le_gap hM G hL) 2
    rw [gap_sq hGL, ← memberInner_self_eq_norm_sq, ← memberInner_self_eq_norm_sq] at h₃
    rw [memberInner_symm T' G, memberInner_symm L G, memberInner_symm T G] at eG
    rw [memberInner_symm T' L, memberInner_symm T L] at eL
    nlinarith
  have hh : ξ ⊞₂ ξ' = curve G := (isHarderNarasimhan_memberCurve G).eq_of_le (hξ.fin.box hξ'.fin) (by
    change _ ≤ 2 * deg G (ξ ⊞₂ ξ') - _
    rw [nrm_curve]
    linarith)
  have hcoh : 0 ≤ ip ξ ξ' := by
    rw [hh, deg_curve] at hdeg
    rw [hh, nrm_curve] at hnrm
    linarith
  rw [← curve_fib, ← hh, CurveFiltration.fib_box, hξ.fib, hξ'.fib]
  rwa [hξ.fib, hξ'.fib, inner_leg_leg_same hc, h0, zero_div]

end AbcFoundations.JetTheory.Sharp
