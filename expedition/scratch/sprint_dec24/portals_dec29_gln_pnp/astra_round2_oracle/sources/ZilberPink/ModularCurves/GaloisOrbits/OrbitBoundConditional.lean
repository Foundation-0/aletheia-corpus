import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

noncomputable section

theorem norm_quad (τ : ℂ) (a0 b0 c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (b0 : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, b1, c1, k, hk, rfl, rfl, rfl, hp⟩ := ZilberPinkModularCurves.J.MatrixRelationBasics.prim_reduce (b := b0) (c := c0) ha0
  have hq1 : (a1 : ℂ) * τ ^ 2 + (b1 : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (b1 : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have ha1 : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne ha1 with h | h
  · refine ⟨-a1, -b1, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -hq1
  · exact ⟨a1, b1, c1, h, hp, hq1⟩

theorem Kc_mono_degree {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    IsogenyEstimate.IsogenyBoundConstant A B m ≤ IsogenyEstimate.IsogenyBoundConstant A B n := by
  unfold IsogenyEstimate.IsogenyBoundConstant
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have h1024 : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp h1024

theorem bound_mono {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d') : ℝ) ^ IsogenyEstimate.k1 + C) ^ 4 ≤ X2 A B d C := by
  unfold X2
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (IsogenyEstimate.IsogenyBoundConstant A B (6 * d') : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) := by
    exact_mod_cast Kc_mono_degree hA B (by omega)
  have h3 : (IsogenyEstimate.IsogenyBoundConstant A B (6 * d') : ℝ) ^ IsogenyEstimate.k1 ≤ (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ IsogenyEstimate.k1 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d') : ℝ) ^ IsogenyEstimate.k1 ≤
      72 * (d : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ IsogenyEstimate.k1 :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (6 * d') : ℝ) ^ IsogenyEstimate.k1 + C ≤
      8 * (72 * (d : ℝ)) * (IsogenyEstimate.IsogenyBoundConstant A B (72 * d) : ℝ) ^ IsogenyEstimate.k1 + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem cmOrbitBound_of_rationality_of_heightBound (hr : QuadraticPointRationality) (hh : QuadraticPointHeightBound) : G4 := by
  obtain ⟨C, hC0, hC⟩ := hh
  refine ⟨C, hC0, ?_⟩
  intro A B hA hU F hF x hx hcm
  obtain ⟨τ, a0, b0, c0, ha0, hq0, rfl⟩ := hcm
  obtain ⟨a, b, c, ha, hp, hq⟩ := norm_quad (τ : ℂ) a0 b0 c0 ha0 hq0
  have hτ : (τ : ℂ) ∈ UpperHalfPlaneSet₅ := τ.im_pos
  have hjF : modularJComplex₂ (τ : ℂ) ∈ F := by rw [jC_coe_eq_jF]; exact hx
  obtain ⟨F', hFF', hF'fd, hdeg, hj, r, hrF, hr2⟩ := hr F hF τ a b c hτ ha hp hq hjF
  have haτ : (a : ℂ) * τ ∈ UpperHalfPlaneSet₅ := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, hrF, by rw [hr2, hD]⟩
  have hbd := hC A B hA hU F' hF'fd ((a : ℂ) * τ) b (a * c) haτ hq' hj hsq
  rw [hD] at hbd
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := ZilberPinkModularCurves.J.J5_holds.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := ZilberPinkModularCurves.J.J5_holds.2.1.1 (ZilberPinkModularCurves.J.cmMat a b c κ) τ τ hτ hM
  rw [ZilberPinkModularCurves.J.MatrixRelationBasics.cont_prim hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [jC_coe_eq_jF] at hrel
  set g := (ZilberPinkModularCurves.J.cmMat a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have hgN : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [hgN]
  have hhi' : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans hhi' (le_trans hbd (bound_mono (by linarith) B hdeg hC0))

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

namespace ZilberPinkModularCurves.G

theorem G4_of_G4rat_quadraticPointHeightBound (hr : QuadraticPointRationality) (hh : QuadraticPointHeightBound) : G4 := PolynomialNormAndLatticeGenerators.cmOrbitBound_of_rationality_of_heightBound hr hh

end ZilberPinkModularCurves.G
