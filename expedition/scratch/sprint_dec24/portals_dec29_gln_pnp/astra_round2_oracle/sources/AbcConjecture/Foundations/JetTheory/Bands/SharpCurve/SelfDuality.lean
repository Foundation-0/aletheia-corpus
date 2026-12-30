module

public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.Applications

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {G P Q R Y : Member a}

theorem exists_nnrat_btwn {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have h₀ : 0 ≤ r := by exact_mod_cast x.2.trans h₁.le
  lift r to ℚ≥0 using h₀
  exact ⟨r, by exact_mod_cast h₁, by exact_mod_cast h₂⟩

def DualPos (P R : Member a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : Member a) (c : ℝ≥0), MemberLe G (c • R) → Compat P G → θ * ipL P G ≤ σ * ipL R G

theorem DualPos.mono {θ σ θ' σ' : ℝ≥0} (h : DualPos P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') : DualPos P R θ' σ' :=
  fun G c hG hP => calc
    (θ' : ℝ) * ipL P G ≤ θ * ipL P G := mul_le_mul_of_nonneg_right hθ hP.memberInner_nonneg
    _ ≤ σ * ipL R G := h G c hG hP
    _ ≤ σ' * ipL R G := mul_le_mul_of_nonneg_right hσ (compatible_of_le_smul hG).symm.memberInner_nonneg

def Sat (P R : Member a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : Member a, IsSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ IsUnstablePart Y Q ∧ Compat P Q ∧ Compat R Q

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM

theorem dualPos_of_le (hR : R.Unstable) (hP : P.Unstable) (h : Compat P R) {θ σ : ℝ≥0}
    (hle : MemberLe (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : DualPos P R θ σ := fun G c hG hPG => by
  have hRG := (compatible_of_le_smul hG).symm
  have hr := hRG.memberInner_nonneg
  have hfoot := memberInner_le_differenceFunctional hM hR hP h hG
  have htri := NW_triangle_le (h.smul (θ * 2) 2) (R.compatible_self.smul 2 (θ * ((p : ℝ≥0) + 1)))
    (h.smul (θ * 2) (θ * ((p : ℝ≥0) + 1))) G
  rw [NW_smul_self_eq_abs_mul hRG, ← Member.smul_smul, ← Member.smul_smul, NW_smul_left_eq_mul, Member.smul_smul, mul_comm θ 2,
    ← Member.smul_smul, NW_smul_left_eq_mul, NW_swap (θ • P), NW_eq_half_sub_of_le hle (compatible_smul_left hPG _) hRG,
    memberInner_smul_fst] at htri
  push_cast at htri
  have habs : |(2 : ℝ) - θ * (p + 1)| ≤ 2 * σ - 2 + θ * (p - 1) := by
    have h₁' : (θ : ℝ) ≤ σ := h₁
    have h₂' : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h₃ := mul_le_mul_of_nonneg_right habs hr
  have h₄ := mul_le_mul_of_nonneg_left hfoot θ.2
  change (θ : ℝ) * _ ≤ (θ : ℝ) * _ at h₄
  linarith

theorem memberInner_sub_le_of_isP {ε θ σ t : ℝ≥0} (h : Compat P R) (hle : MemberLe (θ • P) R) (hd : DualPos P R θ σ)
    (hY : IsSum ((ε * θ) • P) (t • R) Y) (hQ : IsUnstablePart Y Q) (hPQ : Compat P Q) (hRQ : Compat R Q) :
    θ * (ipL Q P - ipL Y P) ≤ σ * (ipL Q R - ipL Y R) := by
  have hYP : Compat Y P := hY.compat (compatible_smul_left P.compatible_self _) (compatible_smul_left h.symm _)
  have hYR : Compat Y R := hY.compat (compatible_smul_left h _) (compatible_smul_left R.compatible_self _)
  obtain ⟨⟨G, hG⟩, hQY⟩ := hQ.le hM
  have hGP : Compat G P := hG.compat_of_isSum_right hYP hPQ.symm
  have hGR : Compat G R := hG.compat_of_isSum_right hYR hRQ.symm
  have h₁ : MemberLe Y ((ε + t) • R) := le_add hY (isSum_smul R ε t) (by simpa only [Member.smul_smul] using hle.smul ε)
  have h₂ : MemberLe G ((p : ℝ≥0) • Y) := (le_of_isSum hG.symm).trans hQY (compatible_smul_right hG.1.symm _)
  have h₃ : MemberLe G (((p : ℝ≥0) * (ε + t)) • R) :=
    h₂.trans (by simpa only [Member.smul_smul] using h₁.smul p) (compatible_smul_right hGR _)
  have h₄ := hd G _ h₃ hGP.symm
  rw [hG.ipL hYP hGP, hG.ipL hYR hGR, memberInner_symm G, memberInner_symm G]
  simpa only [add_sub_cancel_left] using h₄

theorem NW_le_add_quadratic {ε θ σ t : ℝ≥0} (hR : R.Unstable) (h : Compat P R) (hle : MemberLe (θ • P) R) (hd : DualPos P R θ σ)
    (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : IsSum ((ε * θ) • P) (t • R) Y) (hQ : IsUnstablePart Y Q) (hPQ : Compat P Q)
    (hRQ : Compat R Q) : 2 * (p - 1) * MemberDifferenceFunctional (θ • P) (σ • R) R ≤ (p - 1) * (σ * ipL R R - θ * ipL P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * ipL R R - 2 * σ * θ * ipL P R + θ ^ 2 * ipL P P)) := by
  have hYP : Compat Y P := hY.compat (compatible_smul_left P.compatible_self _) (compatible_smul_left h.symm _)
  have hYR : Compat Y R := hY.compat (compatible_smul_left h _) (compatible_smul_left R.compatible_self _)
  have ht' : (t : ℝ) = 1 - ε * σ := by
    have : (ε : ℝ) * σ + t = 1 := by exact_mod_cast ht
    linarith
  have e : ∀ Z, Compat P Z → Compat R Z → ipL Y Z = ε * θ * ipL P Z + (1 - ε * σ) * ipL R Z := fun Z hP hR => by
    rw [hY.ipL (compatible_smul_left hP _) (compatible_smul_left hR _), memberInner_smul_fst, memberInner_smul_fst, ht', NNReal.coe_mul]
  have hN : MemberDifferenceFunctional Y R R = ε * MemberDifferenceFunctional (θ • P) (σ • R) R := by
    have hsum := isSum_smul R (ε * σ) t
    rw [ht, Member.one_smul] at hsum
    rw [NW_eq_of_isSum hY hsum (h.smul _ _), ← Member.smul_smul, ← Member.smul_smul, NW_smul_left_eq_mul]
  have h₁ := memberInner_sub_le_of_isP hM h hle hd hY hQ hPQ hRQ
  have h₂ := S_sq_le_differenceFunctional hR hYR
  have h₃ : R.S ^ 2 ≤ gap R Q ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) (S_le_gap hM R hQ.unstable₂) 2
  rw [hQ.eq, gap_sq hQ.compat, mul_pow, dist_leg_sq hYR, hN, ← memberInner_self_eq_norm_sq] at h₂
  rw [gap_sq hRQ, ← memberInner_self_eq_norm_sq] at h₃
  rw [e Y hYP.symm hYR.symm, memberInner_symm P Y, memberInner_symm R Y, e Q hPQ hRQ] at h₂
  rw [memberInner_symm Q, memberInner_symm Q] at h₁
  rw [e P P.compatible_self h.symm, e R h R.compatible_self, memberInner_symm R P] at h₁ h₂
  have hk : (0 : ℝ) < (p + 1) * ε := by positivity
  refine le_of_mul_le_mul_left ?_ hk
  have h₄ := mul_le_mul_of_nonneg_left h₁ hk.le
  linarith

theorem le_of_dualPos {θ σ : ℚ≥0} (hR : R.Unstable) (h : Compat P R) (sat : Sat P R) (hle : MemberLe ((θ : ℝ≥0) • P) R)
    (hd : DualPos P R θ σ) : MemberLe ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  refine criterion hle (h.smul _ _) (compatible_smul_left R.compatible_self _) ?_
  have hp : (0 : ℝ) < p - 1 := by linarith [two_le_p (p := p)]
  rw [NW_swap, memberInner_smul_fst, memberInner_smul_fst, le_div_iff₀ two_pos]
  refine le_of_mul_le_mul_left ?_ hp
  set D : ℝ := (2 + (p + 1) / 2) * (((σ : ℝ≥0) : ℝ) ^ 2 * ipL R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * ipL P R +
    ((θ : ℝ≥0) : ℝ) ^ 2 * ipL P P) with hD
  have hlim : Tendsto (fun n : ℕ => (p - 1) * ((σ : ℝ≥0) * ipL R R - (θ : ℝ≥0) * ipL P R) + 1 / ((n : ℝ) + 1) * D)
      atTop (𝓝 ((p - 1) * ((σ : ℝ≥0) * ipL R R - (θ : ℝ≥0) * ipL P R))) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const D).const_add _
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop ⌈σ⌉₊] with n hn
  have hε : 1 / ((n : ℚ≥0) + 1) * σ ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (Nat.ceil_le.1 hn).trans le_self_add
  obtain ⟨Y, Q, hY, hQ, hPQ, hRQ⟩ := sat (1 / ((n : ℚ≥0) + 1) * θ) (1 - 1 / ((n : ℚ≥0) + 1) * σ)
  rw [NNRat.cast_mul] at hY
  have h₁ := NW_le_add_quadratic hM hR h hle hd (by positivity) (by exact_mod_cast add_tsub_cancel_of_le hε) hY hQ hPQ hRQ
  rw [← hD] at h₁
  have h₂ : (((1 / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 1) := by simp
  rw [h₂] at h₁
  linarith

theorem exists_larger (hR : R.Unstable) (hP : P.Unstable) (h : Compat P R) (sat : Sat P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hθ' : θ < 1) (hle : MemberLe (θ • P) R) : ∃ θ' > θ, MemberLe (θ' • P) R := by
  have h0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have h2 : 2 - p * θ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub_def, max_lt_iff]
    have : (1 : ℝ) < p * θ := by exact_mod_cast hθ
    exact ⟨by push_cast; linarith, by simp⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_nnrat_btwn (max_lt hθ' h2)
  rw [max_lt_iff] at hσ
  have hσ0 : (σ : ℝ≥0) ≠ 0 := (pos_of_gt hσ.1).ne'
  obtain ⟨τ, hτ, hτ'⟩ := exists_nnrat_btwn (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hσ')
  have hd : DualPos P R τ σ :=
    (dualPos_of_le hM hR hP h hle hσ.1.le (tsub_le_iff_right.1 hσ.2.le)).mono hτ'.le le_rfl
  have h₁ := (le_of_dualPos hM hR h sat ((le_smul P hτ'.le).trans hle (compatible_smul_left h _)) hd).smul (σ : ℝ≥0)⁻¹
  rw [inv_smul_smul hσ0, Member.smul_smul] at h₁
  exact ⟨_, (lt_inv_mul_iff₀ (pos_iff_ne_zero.2 hσ0)).2 hτ, h₁⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem le_of_tendsto_smul (h : Compat P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, MemberLe (u n • P) R) : MemberLe (θ • P) R := by
  have hc : ∀ z : M.F, Tendsto (fun n => u n • z) atTop (𝓝 (θ • z)) := fun z =>
    (HCone.continuous_smul.tendsto (θ, z)).comp (hu.prodMk_nhds tendsto_const_nhds)
  exact MemberLe.of_tendsto (Y := fun _ => R) hle (fun _ _ => P.compatible_self.smul _ _) (fun _ _ => compatible_smul_left h _)
    (fun _ _ => R.compatible_self) ⟨hc _, hc _⟩ ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem le_of_sat (hR : R.Unstable) (hP : P.Unstable) (h : Compat P R) (sat : Sat P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : MemberLe (θ • P) R) : MemberLe P R := by
  have down : ∀ {s t : ℝ≥0}, s ≤ t → MemberLe (t • P) R → MemberLe (s • P) R := fun hst ht =>
    (le_smul P hst).trans ht (compatible_smul_left h _)
  set A : Set ℝ≥0 := {t | t ≤ 1 ∧ MemberLe (t • P) R}
  have hbd : BddAbove A := ⟨1, fun t ht => ht.1⟩
  have hmem : ∀ {t : ℝ≥0}, MemberLe (t • P) R → min t 1 ∈ A := fun ht => ⟨min_le_right _ _, down (min_le_left _ _) ht⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup ⟨_, hmem hle⟩ hbd
  have hsup : MemberLe (sSup A • P) R := le_of_tendsto_smul h hu fun n => (huA n).2
  by_cases h1 : 1 ≤ sSup A
  · simpa only [Member.one_smul] using down h1 hsup
  rw [not_le] at h1
  have hθA : θ ≤ sSup A := (min_le_iff.1 (le_csSup hbd (hmem hle))).resolve_right h1.not_ge
  obtain ⟨θ', hθ', hle'⟩ := exists_larger hM hR hP h sat (hθ.trans_le (by gcongr)) h1 hsup
  exact absurd (le_csSup hbd (hmem hle')) (lt_min hθ' h1).not_ge

end AbcFoundations.JetTheory.Sharp
